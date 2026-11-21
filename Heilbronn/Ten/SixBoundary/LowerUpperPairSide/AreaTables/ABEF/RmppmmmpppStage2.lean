module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmppp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(179769/250000)), ((212863/1000000),(380877/500000)), ((223461/1000000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(148311/250000))]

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
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,5,9),false,(53042923/62500000)⟩, ⟨areaIndex (2,4,9),false,(39299192171/50000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(42092173/62500000)⟩, ⟨areaIndex (0,2,8),false,(408960161/500000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(35374841479/50000000000)⟩,
   ⟨areaIndex (0,1,4),false,(10002339/12500000)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (0,1,2),false,(279705461/500000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53042923/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (39299192171/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (42092173/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (35374841479/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (279705461/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 3 4 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 2 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 1 4 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 2 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 8 0 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 8 0 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,1,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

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

def relation53 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 7 0 4 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,1,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 66, 58],⟨areaIndex (3,7,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 59, 27],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 41, 27],⟨areaIndex (2,8,9),false,(37499/62500)⟩⟩, .regular ⟨.polynomial 3,[80, 66, 79, 71, 21],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 62, 70, 67, 18],⟨areaIndex (0,4,7),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 36, 56, 38, 7],⟨areaIndex (1,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 37, 49, 39, 8],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 7,[79, 32, 70, 46, 11],⟨areaIndex (0,4,8),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 8,[74, 34, 66, 42, 6],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 47, 72, 62, 16],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 10,[45, 68, 38, 76, 42, 72, 8],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 85, 74, 66, 1, 60, 29],⟨areaIndex (1,7,9),true,(22727/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(22727/200000)⟩, ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (0,4,8),true,(14391/125000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,8),true,(13833/125000)⟩, ⟨areaIndex (0,4,7),true,(114959/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (2,8,9),false,(37499/62500)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (3,7,9),false,(601137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 58, 47, 67, 55, 61, 17],⟨areaIndex (1,3,7),true,(51373/500000)⟩⟩, .regular ⟨.polynomial 13,[61, 2, 38, 64, 60, 44, 15],⟨areaIndex (1,8,9),true,(32409/250000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 3, 39, 57, 52, 45, 16],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩, .regular ⟨.polynomial 15,[79, 45, 75, 48, 78, 46, 15],⟨areaIndex (0,3,8),true,(117313/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 77, 79, 47, 81, 45, 31],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 17,[87, 12, 57],⟨areaIndex (0,2,4),true,(300959/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 10, 51],⟨areaIndex (0,3,4),true,(325441/1000000)⟩⟩, .regular ⟨.polynomial 19,[85, 77, 10],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 68, 53],⟨areaIndex (1,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 21,[69, 7, 46],⟨areaIndex (1,4,9),true,(78909/250000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 10, 46],⟨areaIndex (1,5,9),true,(59927/200000)⟩⟩, .regular ⟨.polynomial 23,[16, 62, 56],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,5,9),true,(59927/200000)⟩, ⟨areaIndex (1,4,9),true,(78909/250000)⟩,
   ⟨areaIndex (1,3,4),true,(37083/125000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(325441/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(300959/1000000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩, ⟨areaIndex (0,3,8),true,(117313/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(32409/250000)⟩, ⟨areaIndex (1,8,9),true,(32409/250000)⟩, ⟨areaIndex (1,3,7),true,(51373/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[63, 9, 49],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩, .regular ⟨.polynomial 25,[54, 50, 8],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩,
   .regular ⟨.polynomial 26,[61],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 27,[69],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[51, 16, 95, 103, 90, 74, 60],⟨areaIndex (5,7,8),true,(113823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[51, 79, 25, 104, 99, 84, 69],⟨areaIndex (2,7,8),true,(114617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 0, 90, 101, 11, 73, 61],⟨areaIndex (3,7,9),true,(120343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[46, 0, 90, 98, 13, 95],⟨areaIndex (0,4,7),true,(60223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[47, 1, 91, 99, 97, 68, 7],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[48, 2, 92, 100, 47, 66],⟨areaIndex (4,7,9),false,(330587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[47, 59, 93, 97, 19, 66, 65],⟨areaIndex (3,7,8),true,(95569/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(95569/1000000)⟩, ⟨areaIndex (4,7,9),false,(330587/500000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩,
   ⟨areaIndex (0,4,7),true,(60223/500000)⟩, ⟨areaIndex (3,7,9),true,(120343/1000000)⟩, ⟨areaIndex (2,7,8),true,(114617/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(113823/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(37849/125000)⟩, ⟨areaIndex (2,4,9),true,(78909/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[44, 2, 82, 85, 93, 12, 79],⟨areaIndex (2,3,7),true,(29711/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[45, 3, 83, 86, 90, 12, 73],⟨areaIndex (2,7,9),true,(34027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[9, 71, 77, 31, 11, 10],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[43, 64, 24, 78, 57, 55],⟨areaIndex (0,2,8),false,(752643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[44, 65, 25, 79, 22, 103],⟨areaIndex (0,4,8),true,(58863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[45, 66, 26, 80, 96, 90, 29],⟨areaIndex (1,7,8),true,(95441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 12, 11, 79, 119, 117, 115],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[45, 72, 74, 76, 109, 10, 105],⟨areaIndex (0,7,8),true,(9737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[46, 73, 75, 77, 23, 95],⟨areaIndex (1,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[47, 74, 76, 78, 95, 23, 22],⟨areaIndex (1,8,9),true,(32271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[48, 75, 77, 79, 19, 18],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[49, 76, 78, 80, 89, 22, 83],⟨areaIndex (2,8,9),true,(158069/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(158069/1000000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (1,8,9),true,(32271/200000)⟩,
   ⟨areaIndex (1,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,7,8),true,(9737/100000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩,
   ⟨areaIndex (1,7,8),true,(95441/1000000)⟩, ⟨areaIndex (0,4,8),true,(58863/500000)⟩, ⟨areaIndex (0,2,8),false,(752643/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(625289/1000000)⟩, ⟨areaIndex (2,7,9),true,(34027/250000)⟩, ⟨areaIndex (2,3,7),true,(29711/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[50, 77, 79, 81, 16, 74, 72],⟨areaIndex (7,8,9),true,(31743/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[14, 0, 74, 76, 113, 111, 109],⟨areaIndex (0,5,8),true,(59581/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 77],⟨areaIndex (0,4,9),true,(34861/50000)⟩⟩, .regular ⟨.polynomial 29,[8, 18, 100],⟨areaIndex (0,1,4),true,(33411/100000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 8, 10],⟨areaIndex (0,1,8),true,(12539/40000)⟩⟩, .regular ⟨.polynomial 31,[123, 119, 16],⟨areaIndex (0,2,3),true,(66911/200000)⟩⟩,
   .regular ⟨.polynomial 32,[124, 21, 94],⟨areaIndex (0,2,4),true,(153223/500000)⟩⟩, .regular ⟨.polynomial 33,[125, 11, 24],⟨areaIndex (0,2,8),true,(304987/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 15, 89],⟨areaIndex (0,3,4),true,(328039/1000000)⟩⟩, .regular ⟨.polynomial 0,[123, 115, 25],⟨areaIndex (0,3,9),true,(306343/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 106, 91],⟨areaIndex (1,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 36,[108, 105, 25],⟨areaIndex (1,4,5),true,(162881/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(162881/500000)⟩, ⟨areaIndex (1,3,4),true,(74869/250000)⟩, ⟨areaIndex (0,3,9),true,(306343/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(328039/1000000)⟩, ⟨areaIndex (0,2,8),true,(304987/1000000)⟩, ⟨areaIndex (0,2,4),true,(153223/500000)⟩,
   ⟨areaIndex (0,2,3),true,(66911/200000)⟩, ⟨areaIndex (0,1,8),true,(12539/40000)⟩, ⟨areaIndex (0,1,4),true,(33411/100000)⟩,
   ⟨areaIndex (0,4,9),true,(34861/50000)⟩, ⟨areaIndex (0,5,8),true,(59581/500000)⟩, ⟨areaIndex (7,8,9),true,(31743/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[108, 14, 85],⟨areaIndex (1,4,9),true,(69471/200000)⟩⟩, .regular ⟨.polynomial 38,[107, 19, 31],⟨areaIndex (1,5,8),true,(37783/125000)⟩⟩,
   .regular ⟨.polynomial 39,[102, 99, 28],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 2,[102, 15, 88],⟨areaIndex (2,4,9),true,(344069/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[101, 33, 34],⟨areaIndex (2,5,8),true,(2009/6250)⟩⟩, .regular ⟨.polynomial 41,[102, 27, 89],⟨areaIndex (2,5,9),true,(80527/250000)⟩⟩,
   .regular ⟨.polynomial 42,[99, 30, 93],⟨areaIndex (3,4,7),true,(281569/1000000)⟩⟩, .regular ⟨.polynomial 43,[94, 92, 18],⟨areaIndex (4,7,9),true,(78243/250000)⟩⟩,
   .regular ⟨.polynomial 3,[145, 17, 16, 58, 86],⟨areaIndex (0,1,9),true,(113039/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 127, 135, 18, 83],⟨areaIndex (0,4,7),true,(60567/500000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 95, 19, 109, 74],⟨areaIndex (0,4,8),true,(29689/250000)⟩⟩, .regular ⟨.polynomial 9,[2, 7, 20, 124, 78],⟨areaIndex (0,2,9),true,(57997/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(57997/500000)⟩, ⟨areaIndex (0,4,8),true,(29689/250000)⟩, ⟨areaIndex (0,4,7),true,(60567/500000)⟩,
   ⟨areaIndex (0,1,9),true,(113039/1000000)⟩, ⟨areaIndex (4,7,9),true,(78243/250000)⟩, ⟨areaIndex (3,4,7),true,(281569/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(80527/250000)⟩, ⟨areaIndex (2,5,8),true,(2009/6250)⟩, ⟨areaIndex (2,4,9),true,(344069/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(162881/500000)⟩, ⟨areaIndex (1,5,8),true,(37783/125000)⟩, ⟨areaIndex (1,4,9),true,(69471/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[8, 29, 21, 127, 0, 121, 90],⟨areaIndex (1,7,9),true,(132881/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 110, 6, 129, 122, 116, 45],⟨areaIndex (1,3,7),true,(131831/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[138, 104, 134, 107, 23, 105, 74],⟨areaIndex (0,3,8),true,(117667/1000000)⟩⟩, .regular ⟨.polynomial 45,[126, 100, 106, 14, 13, 107, 75],⟨areaIndex (1,3,8),true,(117267/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[119, 101, 107, 12, 11, 108, 76],⟨areaIndex (2,3,8),true,(14877/125000)⟩⟩, .regular ⟨.polynomial 17,[147, 7, 117],⟨areaIndex (0,2,4),true,(153567/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 7, 111],⟨areaIndex (0,3,4),true,(329423/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 127, 112],⟨areaIndex (1,3,4),true,(303267/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[126, 7, 104],⟨areaIndex (1,5,9),true,(318881/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 120, 114],⟨areaIndex (2,3,4),true,(38127/125000)⟩⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (2,4,5),false,(86873/125000)⟩⟩, .regular ⟨.polynomial 27,[20],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(337119/500000)⟩, ⟨areaIndex (2,4,5),false,(86873/125000)⟩, ⟨areaIndex (2,3,4),true,(38127/125000)⟩,
   ⟨areaIndex (1,5,9),true,(318881/1000000)⟩, ⟨areaIndex (1,3,4),true,(303267/1000000)⟩, ⟨areaIndex (0,3,4),true,(329423/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(153567/500000)⟩, ⟨areaIndex (2,3,8),true,(14877/125000)⟩, ⟨areaIndex (1,3,8),true,(117267/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(117667/1000000)⟩, ⟨areaIndex (1,3,7),true,(131831/1000000)⟩, ⟨areaIndex (1,7,9),true,(132881/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[106, 10, 150, 41, 148, 24, 119],⟨areaIndex (4,5,7),true,(5843/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[106, 134, 15, 42, 31, 142, 3],⟨areaIndex (2,3,7),true,(30609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[107, 135, 16, 43, 30, 140, 125],⟨areaIndex (2,7,8),true,(117637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[106, 1, 153, 157, 37, 22, 118],⟨areaIndex (5,7,8),true,(12153/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 1, 44, 158, 30, 130, 118],⟨areaIndex (3,7,9),true,(25269/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[103, 0, 147, 155, 10, 38],⟨areaIndex (0,4,7),true,(121297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[98, 5, 136, 139, 143, 26, 24],⟨areaIndex (2,7,9),true,(28731/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 124, 130, 14, 146, 17, 140],⟨areaIndex (1,7,8),true,(24589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[96, 117, 44, 131, 14, 41],⟨areaIndex (0,4,8),true,(59419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[46, 5, 6, 130, 170, 168, 40],⟨areaIndex (0,1,7),true,(63491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[47, 6, 7, 131, 11, 133],⟨areaIndex (2,4,7),false,(8671/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[98, 119, 4, 132, 18, 126, 125],⟨areaIndex (3,7,8),true,(1917/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1917/20000)⟩, ⟨areaIndex (2,4,7),false,(8671/20000)⟩, ⟨areaIndex (0,1,7),true,(63491/500000)⟩,
   ⟨areaIndex (0,4,8),true,(59419/500000)⟩, ⟨areaIndex (1,7,8),true,(24589/250000)⟩, ⟨areaIndex (2,7,9),true,(28731/200000)⟩,
   ⟨areaIndex (0,4,7),true,(121297/1000000)⟩, ⟨areaIndex (3,7,9),true,(25269/200000)⟩, ⟨areaIndex (5,7,8),true,(12153/100000)⟩,
   ⟨areaIndex (2,7,8),true,(117637/1000000)⟩, ⟨areaIndex (2,3,7),true,(30609/200000)⟩, ⟨areaIndex (4,5,7),true,(5843/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[98, 125, 127, 129, 162, 6, 158],⟨areaIndex (0,7,8),true,(19501/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[99, 126, 128, 130, 147, 36, 16],⟨areaIndex (1,8,9),true,(169471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[100, 127, 129, 131, 71, 15],⟨areaIndex (2,5,8),false,(9407/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[101, 128, 130, 132, 141, 35, 33],⟨areaIndex (2,8,9),true,(169461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[102, 129, 131, 133, 11, 32, 124],⟨areaIndex (7,8,9),true,(133337/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 128],⟨areaIndex (0,4,9),true,(139471/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 12, 151],⟨areaIndex (0,1,4),true,(341279/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 6, 11],⟨areaIndex (0,1,8),true,(322843/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[174, 170, 18],⟨areaIndex (0,2,3),true,(67809/200000)⟩⟩, .regular ⟨.polynomial 33,[175, 8, 18],⟨areaIndex (0,2,8),true,(154071/500000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 13, 139],⟨areaIndex (0,3,4),true,(65901/200000)⟩⟩, .regular ⟨.polynomial 0,[173, 165, 18],⟨areaIndex (0,3,9),true,(62469/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(62469/200000)⟩, ⟨areaIndex (0,3,4),true,(65901/200000)⟩, ⟨areaIndex (0,2,8),true,(154071/500000)⟩,
   ⟨areaIndex (0,2,3),true,(67809/200000)⟩, ⟨areaIndex (0,1,8),true,(322843/1000000)⟩, ⟨areaIndex (0,1,4),true,(341279/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(139471/200000)⟩, ⟨areaIndex (7,8,9),true,(133337/1000000)⟩, ⟨areaIndex (2,8,9),true,(169461/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(9407/15625)⟩, ⟨areaIndex (1,8,9),true,(169471/1000000)⟩, ⟨areaIndex (0,7,8),true,(19501/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[157, 154, 23],⟨areaIndex (1,4,5),true,(13283/40000)⟩⟩, .regular ⟨.polynomial 37,[157, 11, 134],⟨areaIndex (1,4,9),true,(355471/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[156, 18, 22],⟨areaIndex (1,5,8),true,(156443/500000)⟩⟩, .regular ⟨.polynomial 39,[151, 148, 26],⟨areaIndex (2,4,5),true,(13283/40000)⟩⟩,
   .regular ⟨.polynomial 2,[151, 12, 137],⟨areaIndex (2,4,9),true,(355461/1000000)⟩⟩, .regular ⟨.polynomial 40,[150, 26, 25],⟨areaIndex (2,5,8),true,(332167/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[151, 23, 138],⟨areaIndex (2,5,9),true,(65931/200000)⟩⟩, .regular ⟨.polynomial 42,[148, 19, 142],⟨areaIndex (3,4,7),true,(5637/20000)⟩⟩,
   .regular ⟨.polynomial 43,[143, 141, 15],⟨areaIndex (4,7,9),true,(319337/1000000)⟩⟩, .regular ⟨.polynomial 3,[194, 15, 14, 45, 135],⟨areaIndex (0,1,9),true,(118469/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 5, 16, 171, 125],⟨areaIndex (0,2,9),true,(59803/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 25, 17, 174, 0, 168, 137],⟨areaIndex (1,7,9),true,(137383/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(137383/1000000)⟩, ⟨areaIndex (0,2,9),true,(59803/500000)⟩, ⟨areaIndex (0,1,9),true,(118469/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(319337/1000000)⟩, ⟨areaIndex (3,4,7),true,(5637/20000)⟩, ⟨areaIndex (2,5,9),true,(65931/200000)⟩,
   ⟨areaIndex (2,5,8),true,(332167/1000000)⟩, ⟨areaIndex (2,4,9),true,(355461/1000000)⟩, ⟨areaIndex (2,4,5),true,(13283/40000)⟩,
   ⟨areaIndex (1,5,8),true,(156443/500000)⟩, ⟨areaIndex (1,4,9),true,(355471/1000000)⟩, ⟨areaIndex (1,4,5),true,(13283/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[13, 157, 4, 191, 186, 8, 93],⟨areaIndex (0,4,7),true,(12169/100000)⟩⟩, .regular ⟨.polynomial 44,[41, 158, 5, 177, 170, 164, 38],⟨areaIndex (1,3,7),true,(3349/25000)⟩⟩,
   .regular ⟨.polynomial 15,[186, 152, 182, 155, 20, 153, 122],⟨areaIndex (0,3,8),true,(58841/500000)⟩⟩, .regular ⟨.polynomial 48,[200, 6, 176, 2, 4, 172, 28],⟨areaIndex (0,1,9),true,(6013/50000)⟩⟩,
   .regular ⟨.polynomial 45,[175, 149, 155, 14, 13, 156, 124],⟨areaIndex (1,3,8),true,(119329/1000000)⟩⟩, .regular ⟨.polynomial 46,[168, 150, 156, 12, 11, 157, 125],⟨areaIndex (2,3,8),true,(2429/20000)⟩⟩,
   .regular ⟨.polynomial 17,[196, 5, 166],⟨areaIndex (0,2,4),true,(30769/100000)⟩⟩, .regular ⟨.polynomial 20,[2, 175, 160],⟨areaIndex (1,3,4),true,(305329/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[174, 8, 152],⟨areaIndex (1,5,9),true,(323383/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 168, 162],⟨areaIndex (2,3,4),true,(6149/20000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [14, 46] ⟨areaIndex (2,4,7),true,(12011/125000)⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(13851/20000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(13851/20000)⟩, ⟨areaIndex (2,4,7),true,(12011/125000)⟩, ⟨areaIndex (2,3,4),true,(6149/20000)⟩,
   ⟨areaIndex (1,5,9),true,(323383/1000000)⟩, ⟨areaIndex (1,3,4),true,(305329/1000000)⟩, ⟨areaIndex (0,2,4),true,(30769/100000)⟩,
   ⟨areaIndex (2,3,8),true,(2429/20000)⟩, ⟨areaIndex (1,3,8),true,(119329/1000000)⟩, ⟨areaIndex (0,1,9),true,(6013/50000)⟩,
   ⟨areaIndex (0,3,8),true,(58841/500000)⟩, ⟨areaIndex (1,3,7),true,(3349/25000)⟩, ⟨areaIndex (0,4,7),true,(12169/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[20],⟨areaIndex (2,3,4),false,(26717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[155, 11, 199, 39, 197, 24, 168],⟨areaIndex (4,5,7),true,(37049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[155, 183, 13, 40, 29, 191, 4],⟨areaIndex (2,3,7),true,(155627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[156, 184, 14, 41, 29, 189, 174],⟨areaIndex (2,7,8),true,(29501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[155, 1, 202, 206, 86, 22, 167],⟨areaIndex (5,7,8),true,(61367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[97, 1, 40, 207, 29, 179, 167],⟨areaIndex (3,7,9),true,(12739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[146, 4, 184, 187, 192, 177, 24],⟨areaIndex (2,7,8),true,(11823/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[147, 5, 185, 188, 192, 26, 24],⟨areaIndex (2,7,9),true,(145653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 173, 179, 14, 195, 18, 189],⟨areaIndex (1,7,8),true,(98703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[145, 166, 41, 180, 14, 39],⟨areaIndex (0,4,8),true,(118919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[43, 5, 3, 179, 219, 217, 38],⟨areaIndex (0,1,7),true,(16063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[44, 6, 4, 180, 11, 182],⟨areaIndex (2,4,7),false,(430021/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(430021/1000000)⟩, ⟨areaIndex (0,1,7),true,(16063/125000)⟩, ⟨areaIndex (0,4,8),true,(118919/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(98703/1000000)⟩, ⟨areaIndex (2,7,9),true,(145653/1000000)⟩, ⟨areaIndex (2,7,8),true,(11823/100000)⟩,
   ⟨areaIndex (3,7,9),true,(12739/100000)⟩, ⟨areaIndex (5,7,8),true,(61367/500000)⟩, ⟨areaIndex (2,7,8),true,(29501/250000)⟩,
   ⟨areaIndex (2,3,7),true,(155627/1000000)⟩, ⟨areaIndex (4,5,7),true,(37049/250000)⟩, ⟨areaIndex (2,3,4),false,(26717/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[147, 168, 4, 181, 18, 175, 174],⟨areaIndex (3,7,8),true,(96117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[147, 174, 176, 178, 211, 24, 207],⟨areaIndex (0,7,8),true,(3049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[148, 175, 177, 179, 196, 36, 17],⟨areaIndex (1,8,9),true,(4287/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[149, 176, 178, 180, 120, 15],⟨areaIndex (2,5,8),false,(30083/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[150, 177, 179, 181, 190, 35, 33],⟨areaIndex (2,8,9),true,(172477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[151, 178, 180, 182, 11, 32, 173],⟨areaIndex (7,8,9),true,(134517/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 177],⟨areaIndex (0,4,9),true,(348709/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 5, 10],⟨areaIndex (0,1,8),true,(12991/40000)⟩⟩,
   .regular ⟨.polynomial 31,[222, 218, 17],⟨areaIndex (0,2,3),true,(341627/1000000)⟩⟩, .regular ⟨.polynomial 34,[30, 11, 186],⟨areaIndex (0,3,4),true,(329601/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[220, 212, 16],⟨areaIndex (0,3,9),true,(31339/100000)⟩⟩, .regular ⟨.polynomial 36,[204, 201, 21],⟨areaIndex (1,4,5),true,(83549/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(83549/250000)⟩, ⟨areaIndex (0,3,9),true,(31339/100000)⟩, ⟨areaIndex (0,3,4),true,(329601/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(341627/1000000)⟩, ⟨areaIndex (0,1,8),true,(12991/40000)⟩, ⟨areaIndex (0,4,9),true,(348709/500000)⟩,
   ⟨areaIndex (7,8,9),true,(134517/1000000)⟩, ⟨areaIndex (2,8,9),true,(172477/1000000)⟩, ⟨areaIndex (2,5,8),false,(30083/50000)⟩,
   ⟨areaIndex (1,8,9),true,(4287/25000)⟩, ⟨areaIndex (0,7,8),true,(3049/31250)⟩, ⟨areaIndex (3,7,8),true,(96117/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[204, 9, 181],⟨areaIndex (1,4,9),true,(8937/25000)⟩⟩, .regular ⟨.polynomial 38,[203, 16, 20],⟨areaIndex (1,5,8),true,(314437/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 195, 24],⟨areaIndex (2,4,5),true,(84321/250000)⟩⟩, .regular ⟨.polynomial 2,[198, 10, 184],⟨areaIndex (2,4,9),true,(358477/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[197, 21, 23],⟨areaIndex (2,5,8),true,(83491/250000)⟩⟩, .regular ⟨.polynomial 41,[198, 21, 185],⟨areaIndex (2,5,9),true,(331653/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[195, 17, 189],⟨areaIndex (3,4,7),true,(282117/1000000)⟩⟩, .regular ⟨.polynomial 43,[190, 188, 13],⟨areaIndex (4,7,9),true,(320517/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 4, 13, 217, 171],⟨areaIndex (0,2,9),true,(12073/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 22, 14, 220, 0, 214, 183],⟨areaIndex (1,7,9),true,(69281/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 203, 3, 237, 232, 7, 139],⟨areaIndex (0,4,7),true,(122409/1000000)⟩⟩, .regular ⟨.polynomial 44,[39, 204, 4, 223, 216, 210, 35],⟨areaIndex (1,3,7),true,(16843/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(16843/125000)⟩, ⟨areaIndex (0,4,7),true,(122409/1000000)⟩, ⟨areaIndex (1,7,9),true,(69281/500000)⟩,
   ⟨areaIndex (0,2,9),true,(12073/100000)⟩, ⟨areaIndex (4,7,9),true,(320517/1000000)⟩, ⟨areaIndex (3,4,7),true,(282117/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(331653/1000000)⟩, ⟨areaIndex (2,5,8),true,(83491/250000)⟩, ⟨areaIndex (2,4,9),true,(358477/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(84321/250000)⟩, ⟨areaIndex (1,5,8),true,(314437/1000000)⟩, ⟨areaIndex (1,4,9),true,(8937/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[232, 198, 228, 201, 17, 199, 168],⟨areaIndex (0,3,8),true,(117689/1000000)⟩⟩, .regular ⟨.polynomial 48,[246, 5, 222, 2, 4, 218, 25],⟨areaIndex (0,1,9),true,(121901/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[221, 195, 201, 13, 12, 202, 170],⟨areaIndex (1,3,8),true,(119721/1000000)⟩⟩, .regular ⟨.polynomial 46,[214, 196, 202, 11, 10, 203, 171],⟨areaIndex (2,3,8),true,(121979/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[242, 5, 41],⟨areaIndex (0,2,4),true,(311497/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 221, 206],⟨areaIndex (1,3,4),true,(305721/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[220, 8, 198],⟨areaIndex (1,5,9),true,(162281/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 214, 208],⟨areaIndex (2,3,4),true,(307979/1000000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 43] ⟨areaIndex (2,4,7),true,(306/3125)⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(692021/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19],⟨areaIndex (2,3,4),false,(165679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[201, 11, 245, 36, 243, 23, 214],⟨areaIndex (4,5,7),true,(74387/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(74387/500000)⟩, ⟨areaIndex (2,3,4),false,(165679/250000)⟩, ⟨areaIndex (2,4,5),false,(692021/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(306/3125)⟩, ⟨areaIndex (2,3,4),true,(307979/1000000)⟩, ⟨areaIndex (1,5,9),true,(162281/500000)⟩,
   ⟨areaIndex (1,3,4),true,(305721/1000000)⟩, ⟨areaIndex (0,2,4),true,(311497/1000000)⟩, ⟨areaIndex (2,3,8),true,(121979/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(119721/1000000)⟩, ⟨areaIndex (0,1,9),true,(121901/1000000)⟩, ⟨areaIndex (0,3,8),true,(117689/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[201, 229, 13, 37, 27, 237, 4],⟨areaIndex (2,3,7),true,(7821/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[200, 0, 247, 251, 131, 20, 212],⟨areaIndex (5,7,8),true,(61473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[142, 43, 36, 252, 27, 224, 212],⟨areaIndex (3,7,9),true,(6381/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[191, 3, 229, 232, 237, 222, 22],⟨areaIndex (2,7,8),true,(118419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[192, 4, 230, 233, 237, 24, 22],⟨areaIndex (2,7,9),true,(73091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 218, 224, 13, 240, 17, 234],⟨areaIndex (1,7,8),true,(49429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[190, 211, 37, 225, 13, 35],⟨areaIndex (0,4,8),true,(119377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 5, 3, 224, 264, 262, 35],⟨areaIndex (0,1,7),true,(64413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[40, 6, 4, 225, 10, 227],⟨areaIndex (2,4,7),false,(107317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[192, 213, 4, 226, 17, 220, 219],⟨areaIndex (3,7,8),true,(3847/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[192, 219, 221, 223, 256, 23, 252],⟨areaIndex (0,7,8),true,(97683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[193, 220, 222, 224, 241, 34, 16],⟨areaIndex (1,8,9),true,(42997/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(42997/250000)⟩, ⟨areaIndex (0,7,8),true,(97683/1000000)⟩, ⟨areaIndex (3,7,8),true,(3847/40000)⟩,
   ⟨areaIndex (2,4,7),false,(107317/250000)⟩, ⟨areaIndex (0,1,7),true,(64413/500000)⟩, ⟨areaIndex (0,4,8),true,(119377/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(49429/500000)⟩, ⟨areaIndex (2,7,9),true,(73091/500000)⟩, ⟨areaIndex (2,7,8),true,(118419/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6381/50000)⟩, ⟨areaIndex (5,7,8),true,(61473/500000)⟩, ⟨areaIndex (2,3,7),true,(7821/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[194, 221, 223, 225, 165, 14],⟨areaIndex (2,5,8),false,(75197/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[195, 222, 224, 226, 235, 33, 31],⟨areaIndex (2,8,9),true,(43319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[196, 223, 225, 227, 11, 30, 218],⟨areaIndex (7,8,9),true,(134741/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 222],⟨areaIndex (0,4,9),true,(697533/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 262, 28],⟨areaIndex (0,1,3),true,(35657/100000)⟩⟩, .regular ⟨.polynomial 30,[9, 6, 11],⟨areaIndex (0,1,8),true,(325367/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[268, 264, 17],⟨areaIndex (0,2,3),true,(17121/50000)⟩⟩, .regular ⟨.polynomial 34,[30, 12, 232],⟨areaIndex (0,3,4),true,(165033/500000)⟩⟩,
   .regular ⟨.polynomial 0,[266, 258, 17],⟨areaIndex (0,3,9),true,(15681/50000)⟩⟩, .regular ⟨.polynomial 36,[250, 247, 21],⟨areaIndex (1,4,5),true,(167387/500000)⟩⟩,
   .regular ⟨.polynomial 37,[250, 10, 227],⟨areaIndex (1,4,9),true,(89497/250000)⟩⟩, .regular ⟨.polynomial 39,[26, 240, 23],⟨areaIndex (2,4,5),true,(169847/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(169847/500000)⟩, ⟨areaIndex (1,4,9),true,(89497/250000)⟩, ⟨areaIndex (1,4,5),true,(167387/500000)⟩,
   ⟨areaIndex (0,3,9),true,(15681/50000)⟩, ⟨areaIndex (0,3,4),true,(165033/500000)⟩, ⟨areaIndex (0,2,3),true,(17121/50000)⟩,
   ⟨areaIndex (0,1,8),true,(325367/1000000)⟩, ⟨areaIndex (0,1,3),true,(35657/100000)⟩, ⟨areaIndex (0,4,9),true,(697533/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(134741/1000000)⟩, ⟨areaIndex (2,8,9),true,(43319/250000)⟩, ⟨areaIndex (2,5,8),false,(75197/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[243, 10, 229],⟨areaIndex (2,4,9),true,(89819/250000)⟩⟩, .regular ⟨.polynomial 40,[242, 21, 23],⟨areaIndex (2,5,8),true,(66873/200000)⟩⟩,
   .regular ⟨.polynomial 41,[243, 21, 230],⟨areaIndex (2,5,9),true,(166091/500000)⟩⟩, .regular ⟨.polynomial 42,[240, 17, 234],⟨areaIndex (3,4,7),true,(11287/40000)⟩⟩,
   .regular ⟨.polynomial 43,[235, 233, 13],⟨areaIndex (4,7,9),true,(320741/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 4, 13, 262, 216],⟨areaIndex (0,2,9),true,(121509/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 22, 14, 265, 0, 259, 228],⟨areaIndex (1,7,9),true,(17363/125000)⟩⟩, .regular ⟨.polynomial 47,[11, 248, 3, 282, 277, 7, 184],⟨areaIndex (0,4,7),true,(122787/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 249, 4, 268, 261, 255, 34],⟨areaIndex (1,3,7),true,(134907/1000000)⟩⟩, .regular ⟨.polynomial 15,[277, 243, 273, 246, 17, 244, 213],⟨areaIndex (0,3,8),true,(117701/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[291, 5, 267, 2, 4, 263, 25],⟨areaIndex (0,1,9),true,(61207/500000)⟩⟩, .regular ⟨.polynomial 51,[18, 240, 1, 12, 17, 247, 228],⟨areaIndex (1,3,8),true,(11993/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(11993/100000)⟩, ⟨areaIndex (0,1,9),true,(61207/500000)⟩, ⟨areaIndex (0,3,8),true,(117701/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(134907/1000000)⟩, ⟨areaIndex (0,4,7),true,(122787/1000000)⟩, ⟨areaIndex (1,7,9),true,(17363/125000)⟩,
   ⟨areaIndex (0,2,9),true,(121509/1000000)⟩, ⟨areaIndex (4,7,9),true,(320741/1000000)⟩, ⟨areaIndex (3,4,7),true,(11287/40000)⟩,
   ⟨areaIndex (2,5,9),true,(166091/500000)⟩, ⟨areaIndex (2,5,8),true,(66873/200000)⟩, ⟨areaIndex (2,4,9),true,(89819/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[259, 241, 247, 11, 10, 248, 216],⟨areaIndex (2,3,8),true,(122111/1000000)⟩⟩, .regular ⟨.polynomial 17,[287, 5, 40],⟨areaIndex (0,2,4),true,(313707/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 266, 251],⟨areaIndex (1,3,4),true,(30593/100000)⟩⟩, .regular ⟨.polynomial 22,[265, 8, 243],⟨areaIndex (1,5,9),true,(40613/125000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 259, 253],⟨areaIndex (2,3,4),true,(308111/1000000)⟩⟩, .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 42] ⟨areaIndex (2,4,7),true,(99377/1000000)⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(691889/1000000)⟩⟩, .regular ⟨.polynomial 27,[19],⟨areaIndex (2,3,4),false,(330153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[246, 11, 290, 36, 288, 22, 259],⟨areaIndex (4,5,7),true,(148911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[246, 274, 13, 37, 26, 282, 4],⟨areaIndex (2,3,7),true,(7831/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[245, 0, 292, 296, 176, 20, 257],⟨areaIndex (5,7,8),true,(61497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[187, 43, 36, 297, 26, 269, 257],⟨areaIndex (3,7,9),true,(127711/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(127711/1000000)⟩, ⟨areaIndex (5,7,8),true,(61497/500000)⟩, ⟨areaIndex (2,3,7),true,(7831/50000)⟩,
   ⟨areaIndex (4,5,7),true,(148911/1000000)⟩, ⟨areaIndex (2,3,4),false,(330153/500000)⟩, ⟨areaIndex (2,4,5),false,(691889/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(99377/1000000)⟩, ⟨areaIndex (2,3,4),true,(308111/1000000)⟩, ⟨areaIndex (1,5,9),true,(40613/125000)⟩,
   ⟨areaIndex (1,3,4),true,(30593/100000)⟩, ⟨areaIndex (0,2,4),true,(313707/1000000)⟩, ⟨areaIndex (2,3,8),true,(122111/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[236, 3, 274, 277, 282, 267, 22],⟨areaIndex (2,7,8),true,(59231/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[237, 4, 275, 278, 282, 24, 22],⟨areaIndex (2,7,9),true,(73161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 263, 269, 13, 285, 17, 279],⟨areaIndex (1,7,8),true,(49451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[235, 256, 37, 270, 13, 35],⟨areaIndex (0,4,8),true,(29913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 5, 3, 269, 309, 307, 34],⟨areaIndex (0,1,7),true,(64461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[40, 6, 4, 270, 10, 272],⟨areaIndex (2,4,7),false,(107273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[237, 258, 4, 271, 17, 265, 264],⟨areaIndex (3,7,8),true,(9619/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[237, 264, 266, 268, 301, 23, 297],⟨areaIndex (0,7,8),true,(97743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[238, 265, 267, 269, 35, 40, 296],⟨areaIndex (0,8,9),true,(175579/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[239, 266, 268, 270, 287, 34, 17],⟨areaIndex (1,8,9),true,(172123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[240, 267, 269, 271, 211, 15],⟨areaIndex (2,5,8),false,(120311/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[241, 268, 270, 272, 281, 34, 32],⟨areaIndex (2,8,9),true,(173487/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(173487/1000000)⟩, ⟨areaIndex (2,5,8),false,(120311/200000)⟩, ⟨areaIndex (1,8,9),true,(172123/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(175579/500000)⟩, ⟨areaIndex (0,7,8),true,(97743/1000000)⟩, ⟨areaIndex (3,7,8),true,(9619/100000)⟩,
   ⟨areaIndex (2,4,7),false,(107273/250000)⟩, ⟨areaIndex (0,1,7),true,(64461/500000)⟩, ⟨areaIndex (0,4,8),true,(29913/250000)⟩,
   ⟨areaIndex (1,7,8),true,(49451/500000)⟩, ⟨areaIndex (2,7,9),true,(73161/500000)⟩, ⟨areaIndex (2,7,8),true,(59231/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[242, 269, 271, 273, 12, 31, 264],⟨areaIndex (7,8,9),true,(16849/125000)⟩⟩, .regular ⟨.polynomial 28,[5, 268],⟨areaIndex (0,4,9),true,(697593/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 308, 29],⟨areaIndex (0,1,3),true,(356829/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 7, 12],⟨areaIndex (0,1,8),true,(325567/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[314, 310, 18],⟨areaIndex (0,2,3),true,(17131/50000)⟩⟩, .regular ⟨.polynomial 32,[315, 33, 23],⟨areaIndex (0,2,4),true,(78791/250000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 14, 279],⟨areaIndex (0,3,4),true,(330353/1000000)⟩⟩, .regular ⟨.polynomial 0,[313, 305, 19],⟨areaIndex (0,3,9),true,(313711/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[297, 294, 23],⟨areaIndex (1,4,5),true,(334911/1000000)⟩⟩, .regular ⟨.polynomial 37,[297, 11, 274],⟨areaIndex (1,4,9),true,(358123/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 287, 25],⟨areaIndex (2,4,5),true,(42661/125000)⟩⟩, .regular ⟨.polynomial 2,[290, 11, 276],⟨areaIndex (2,4,9),true,(359487/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(359487/1000000)⟩, ⟨areaIndex (2,4,5),true,(42661/125000)⟩, ⟨areaIndex (1,4,9),true,(358123/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(334911/1000000)⟩, ⟨areaIndex (0,3,9),true,(313711/1000000)⟩, ⟨areaIndex (0,3,4),true,(330353/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(78791/250000)⟩, ⟨areaIndex (0,2,3),true,(17131/50000)⟩, ⟨areaIndex (0,1,8),true,(325567/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(356829/1000000)⟩, ⟨areaIndex (0,4,9),true,(697593/1000000)⟩, ⟨areaIndex (7,8,9),true,(16849/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 40,[289, 23, 25],⟨areaIndex (2,5,8),true,(41807/125000)⟩⟩, .regular ⟨.polynomial 41,[290, 23, 277],⟨areaIndex (2,5,9),true,(166161/500000)⟩⟩,
   .regular ⟨.polynomial 42,[287, 19, 281],⟨areaIndex (3,4,7),true,(28219/100000)⟩⟩, .regular ⟨.polynomial 43,[282, 280, 14],⟨areaIndex (4,7,9),true,(40099/125000)⟩⟩,
   .regular ⟨.polynomial 52,[333, 4, 10, 309, 272],⟨areaIndex (1,2,4),true,(46581/500000)⟩⟩, .regular ⟨.polynomial 7,[11, 282, 15, 296, 261],⟨areaIndex (0,4,8),true,(14979/125000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 6, 16, 311, 265],⟨areaIndex (0,2,9),true,(487/4000)⟩⟩, .regular ⟨.polynomial 11,[7, 26, 17, 314, 0, 308, 277],⟨areaIndex (1,7,9),true,(69503/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 297, 5, 331, 326, 9, 233],⟨areaIndex (0,4,7),true,(15379/125000)⟩⟩, .regular ⟨.polynomial 44,[42, 298, 6, 317, 310, 304, 38],⟨areaIndex (1,3,7),true,(134963/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[326, 292, 322, 295, 20, 293, 262],⟨areaIndex (0,3,8),true,(29427/250000)⟩⟩, .regular ⟨.polynomial 48,[340, 7, 316, 2, 4, 312, 29],⟨areaIndex (0,1,9),true,(6129/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(6129/50000)⟩, ⟨areaIndex (0,3,8),true,(29427/250000)⟩, ⟨areaIndex (1,3,7),true,(134963/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(15379/125000)⟩, ⟨areaIndex (1,7,9),true,(69503/500000)⟩, ⟨areaIndex (0,2,9),true,(487/4000)⟩,
   ⟨areaIndex (0,4,8),true,(14979/125000)⟩, ⟨areaIndex (1,2,4),true,(46581/500000)⟩, ⟨areaIndex (4,7,9),true,(40099/125000)⟩,
   ⟨areaIndex (3,4,7),true,(28219/100000)⟩, ⟨areaIndex (2,5,9),true,(166161/500000)⟩, ⟨areaIndex (2,5,8),true,(41807/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[21, 289, 1, 14, 20, 296, 277],⟨areaIndex (1,3,8),true,(3/25)⟩⟩, .regular ⟨.polynomial 46,[308, 290, 296, 13, 12, 297, 265],⟨areaIndex (2,3,8),true,(24429/200000)⟩⟩,
   .regular ⟨.polynomial 17,[336, 5, 44],⟨areaIndex (0,2,4),true,(315409/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 315, 300],⟨areaIndex (1,3,4),true,(153/500)⟩⟩,
   .regular ⟨.polynomial 22,[314, 8, 292],⟨areaIndex (1,5,9),true,(162503/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 308, 302],⟨areaIndex (2,3,4),true,(61629/200000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [15, 46] ⟨areaIndex (2,4,7),true,(100047/1000000)⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(138371/200000)⟩⟩,
   .regular ⟨.polynomial 27,[21],⟨areaIndex (2,3,4),false,(82339/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[295, 11, 339, 40, 337, 24, 308],⟨areaIndex (4,5,7),true,(37237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[295, 323, 13, 41, 29, 331, 4],⟨areaIndex (2,3,7),true,(78337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[294, 0, 341, 345, 225, 22, 306],⟨areaIndex (5,7,8),true,(24601/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(24601/200000)⟩, ⟨areaIndex (2,3,7),true,(78337/500000)⟩, ⟨areaIndex (4,5,7),true,(37237/250000)⟩,
   ⟨areaIndex (2,3,4),false,(82339/125000)⟩, ⟨areaIndex (2,4,5),false,(138371/200000)⟩, ⟨areaIndex (2,4,7),true,(100047/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(61629/200000)⟩, ⟨areaIndex (1,5,9),true,(162503/500000)⟩, ⟨areaIndex (1,3,4),true,(153/500)⟩,
   ⟨areaIndex (0,2,4),true,(315409/1000000)⟩, ⟨areaIndex (2,3,8),true,(24429/200000)⟩, ⟨areaIndex (1,3,8),true,(3/25)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[236, 47, 40, 346, 28, 318, 306],⟨areaIndex (3,7,9),true,(63869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[290, 21, 335, 16, 354, 20, 330],⟨areaIndex (1,2,7),true,(93017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[291, 303, 41, 20, 355, 21, 331],⟨areaIndex (1,2,8),true,(11633/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[287, 5, 325, 328, 0, 318, 26],⟨areaIndex (2,7,8),true,(59241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[288, 6, 326, 329, 333, 28, 26],⟨areaIndex (2,7,9),true,(146359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 314, 320, 15, 3, 19, 330],⟨areaIndex (1,7,8),true,(49463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[286, 307, 42, 321, 15, 40],⟨areaIndex (0,4,8),true,(119861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[44, 7, 3, 320, 360, 358, 39],⟨areaIndex (0,1,7),true,(64477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[45, 8, 4, 321, 12, 323],⟨areaIndex (2,4,7),false,(53631/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[288, 309, 4, 322, 19, 316, 315],⟨areaIndex (3,7,8),true,(96193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[288, 315, 317, 319, 352, 25, 348],⟨areaIndex (0,7,8),true,(48891/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[289, 316, 318, 320, 39, 45, 347],⟨areaIndex (0,8,9),true,(175591/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(175591/500000)⟩, ⟨areaIndex (0,7,8),true,(48891/500000)⟩, ⟨areaIndex (3,7,8),true,(96193/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(53631/125000)⟩, ⟨areaIndex (0,1,7),true,(64477/500000)⟩, ⟨areaIndex (0,4,8),true,(119861/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(49463/500000)⟩, ⟨areaIndex (2,7,9),true,(146359/1000000)⟩, ⟨areaIndex (2,7,8),true,(59241/500000)⟩,
   ⟨areaIndex (1,2,8),true,(11633/125000)⟩, ⟨areaIndex (1,2,7),true,(93017/1000000)⟩, ⟨areaIndex (3,7,9),true,(63869/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[290, 317, 319, 321, 338, 38, 19],⟨areaIndex (1,8,9),true,(172161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[291, 318, 320, 322, 262, 17],⟨areaIndex (2,5,8),false,(12031/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[292, 319, 321, 323, 332, 38, 36],⟨areaIndex (2,8,9),true,(173543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[293, 320, 322, 324, 14, 35, 315],⟨areaIndex (7,8,9),true,(33701/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 319],⟨areaIndex (0,4,9),true,(21801/31250)⟩⟩, .regular ⟨.polynomial 50,[9, 359, 31],⟨areaIndex (0,1,3),true,(356917/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 7, 12],⟨areaIndex (0,1,8),true,(162831/500000)⟩⟩, .regular ⟨.polynomial 31,[365, 361, 20],⟨areaIndex (0,2,3),true,(171337/500000)⟩⟩,
   .regular ⟨.polynomial 32,[366, 35, 25],⟨areaIndex (0,2,4),true,(316079/1000000)⟩⟩, .regular ⟨.polynomial 34,[34, 14, 330],⟨areaIndex (0,3,4),true,(330569/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[364, 356, 21],⟨areaIndex (0,3,9),true,(156869/500000)⟩⟩, .regular ⟨.polynomial 36,[348, 345, 25],⟨areaIndex (1,4,5),true,(83737/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(83737/250000)⟩, ⟨areaIndex (0,3,9),true,(156869/500000)⟩, ⟨areaIndex (0,3,4),true,(330569/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(316079/1000000)⟩, ⟨areaIndex (0,2,3),true,(171337/500000)⟩, ⟨areaIndex (0,1,8),true,(162831/500000)⟩,
   ⟨areaIndex (0,1,3),true,(356917/1000000)⟩, ⟨areaIndex (0,4,9),true,(21801/31250)⟩, ⟨areaIndex (7,8,9),true,(33701/250000)⟩,
   ⟨areaIndex (2,8,9),true,(173543/1000000)⟩, ⟨areaIndex (2,5,8),false,(12031/20000)⟩, ⟨areaIndex (1,8,9),true,(172161/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[348, 11, 325],⟨areaIndex (1,4,9),true,(358161/1000000)⟩⟩, .regular ⟨.polynomial 39,[30, 338, 27],⟨areaIndex (2,4,5),true,(68399/200000)⟩⟩,
   .regular ⟨.polynomial 2,[341, 11, 327],⟨areaIndex (2,4,9),true,(359543/1000000)⟩⟩, .regular ⟨.polynomial 40,[340, 23, 27],⟨areaIndex (2,5,8),true,(334487/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[341, 23, 328],⟨areaIndex (2,5,9),true,(332359/1000000)⟩⟩, .regular ⟨.polynomial 42,[338, 19, 332],⟨areaIndex (3,4,7),true,(282193/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[333, 331, 14],⟨areaIndex (4,7,9),true,(80201/250000)⟩⟩, .regular ⟨.polynomial 52,[384, 4, 10, 360, 323],⟨areaIndex (1,2,4),true,(5831/62500)⟩⟩,
   .regular ⟨.polynomial 7,[11, 333, 15, 347, 312],⟨areaIndex (0,4,8),true,(23989/200000)⟩⟩, .regular ⟨.polynomial 9,[45, 6, 16, 362, 316],⟨areaIndex (0,2,9),true,(121829/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 26, 17, 32, 0, 359, 328],⟨areaIndex (1,7,9),true,(139053/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 348, 5, 382, 377, 9, 284],⟨areaIndex (0,4,7),true,(123151/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(123151/1000000)⟩, ⟨areaIndex (1,7,9),true,(139053/1000000)⟩, ⟨areaIndex (0,2,9),true,(121829/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(23989/200000)⟩, ⟨areaIndex (1,2,4),true,(5831/62500)⟩, ⟨areaIndex (4,7,9),true,(80201/250000)⟩,
   ⟨areaIndex (3,4,7),true,(282193/1000000)⟩, ⟨areaIndex (2,5,9),true,(332359/1000000)⟩, ⟨areaIndex (2,5,8),true,(334487/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(359543/1000000)⟩, ⟨areaIndex (2,4,5),true,(68399/200000)⟩, ⟨areaIndex (1,4,9),true,(358161/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[44, 349, 6, 368, 361, 355, 40],⟨areaIndex (1,3,7),true,(6749/50000)⟩⟩, .regular ⟨.polynomial 15,[377, 343, 373, 346, 20, 344, 313],⟨areaIndex (0,3,8),true,(7357/62500)⟩⟩,
   .regular ⟨.polynomial 48,[391, 7, 367, 2, 4, 363, 29],⟨areaIndex (0,1,9),true,(61319/500000)⟩⟩, .regular ⟨.polynomial 51,[21, 340, 1, 14, 20, 347, 328],⟨areaIndex (1,3,8),true,(60013/500000)⟩⟩,
   .regular ⟨.polynomial 46,[359, 341, 347, 13, 12, 348, 316],⟨areaIndex (2,3,8),true,(61077/500000)⟩⟩, .regular ⟨.polynomial 17,[387, 5, 46],⟨areaIndex (0,2,4),true,(158099/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 366, 351],⟨areaIndex (1,3,4),true,(153013/500000)⟩⟩, .regular ⟨.polynomial 22,[365, 8, 343],⟨areaIndex (1,5,9),true,(325053/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 359, 353],⟨areaIndex (2,3,4),true,(154077/500000)⟩⟩, .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [15, 48] ⟨areaIndex (2,4,7),true,(12561/125000)⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(345923/500000)⟩⟩, .regular ⟨.polynomial 27,[21],⟨areaIndex (2,3,4),false,(131601/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(131601/200000)⟩, ⟨areaIndex (2,4,5),false,(345923/500000)⟩, ⟨areaIndex (2,4,7),true,(12561/125000)⟩,
   ⟨areaIndex (2,3,4),true,(154077/500000)⟩, ⟨areaIndex (1,5,9),true,(325053/1000000)⟩, ⟨areaIndex (1,3,4),true,(153013/500000)⟩,
   ⟨areaIndex (0,2,4),true,(158099/500000)⟩, ⟨areaIndex (2,3,8),true,(61077/500000)⟩, ⟨areaIndex (1,3,8),true,(60013/500000)⟩,
   ⟨areaIndex (0,1,9),true,(61319/500000)⟩, ⟨areaIndex (0,3,8),true,(7357/62500)⟩, ⟨areaIndex (1,3,7),true,(6749/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[346, 11, 390, 40, 388, 24, 359],⟨areaIndex (4,5,7),true,(148959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[346, 374, 13, 41, 29, 382, 4],⟨areaIndex (2,3,7),true,(15669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[345, 0, 392, 396, 276, 22, 357],⟨areaIndex (5,7,8),true,(123009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[287, 47, 40, 397, 28, 369, 357],⟨areaIndex (3,7,9),true,(31937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[341, 21, 386, 16, 405, 20, 381],⟨areaIndex (1,2,7),true,(93031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[342, 354, 41, 20, 406, 21, 382],⟨areaIndex (1,2,8),true,(46559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[338, 5, 376, 379, 0, 369, 26],⟨areaIndex (2,7,8),true,(23699/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[339, 6, 377, 380, 384, 28, 26],⟨areaIndex (2,7,9),true,(146369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 365, 371, 15, 3, 19, 381],⟨areaIndex (1,7,8),true,(98937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[337, 358, 42, 372, 15, 40],⟨areaIndex (0,4,8),true,(119959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[44, 7, 3, 371, 411, 409, 39],⟨areaIndex (0,1,7),true,(128969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[45, 8, 4, 372, 12, 374],⟨areaIndex (2,4,7),false,(85807/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(85807/200000)⟩, ⟨areaIndex (0,1,7),true,(128969/1000000)⟩, ⟨areaIndex (0,4,8),true,(119959/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(98937/1000000)⟩, ⟨areaIndex (2,7,9),true,(146369/1000000)⟩, ⟨areaIndex (2,7,8),true,(23699/200000)⟩,
   ⟨areaIndex (1,2,8),true,(46559/500000)⟩, ⟨areaIndex (1,2,7),true,(93031/1000000)⟩, ⟨areaIndex (3,7,9),true,(31937/250000)⟩,
   ⟨areaIndex (5,7,8),true,(123009/1000000)⟩, ⟨areaIndex (2,3,7),true,(15669/100000)⟩, ⟨areaIndex (4,5,7),true,(148959/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[339, 360, 4, 373, 19, 367, 366],⟨areaIndex (3,7,8),true,(48097/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[339, 366, 368, 370, 403, 25, 399],⟨areaIndex (0,7,8),true,(97801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[340, 367, 369, 371, 39, 45, 398],⟨areaIndex (0,8,9),true,(351193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[341, 368, 370, 372, 389, 38, 19],⟨areaIndex (1,8,9),true,(86087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[342, 369, 371, 373, 313, 17],⟨areaIndex (2,5,8),false,(150387/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[343, 370, 372, 374, 383, 38, 36],⟨areaIndex (2,8,9),true,(86779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[344, 371, 373, 375, 14, 35, 366],⟨areaIndex (7,8,9),true,(16851/125000)⟩⟩, .regular ⟨.polynomial 28,[5, 370],⟨areaIndex (0,4,9),true,(697651/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 410, 31],⟨areaIndex (0,1,3),true,(356949/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 7, 12],⟨areaIndex (0,1,8),true,(325707/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[416, 412, 20],⟨areaIndex (0,2,3),true,(34269/100000)⟩⟩, .regular ⟨.polynomial 32,[417, 35, 25],⟨areaIndex (0,2,4),true,(316639/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(316639/1000000)⟩, ⟨areaIndex (0,2,3),true,(34269/100000)⟩, ⟨areaIndex (0,1,8),true,(325707/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(356949/1000000)⟩, ⟨areaIndex (0,4,9),true,(697651/1000000)⟩, ⟨areaIndex (7,8,9),true,(16851/125000)⟩,
   ⟨areaIndex (2,8,9),true,(86779/500000)⟩, ⟨areaIndex (2,5,8),false,(150387/250000)⟩, ⟨areaIndex (1,8,9),true,(86087/500000)⟩,
   ⟨areaIndex (0,8,9),true,(351193/1000000)⟩, ⟨areaIndex (0,7,8),true,(97801/1000000)⟩, ⟨areaIndex (3,7,8),true,(48097/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 34,[34, 14, 381],⟨areaIndex (0,3,4),true,(330671/1000000)⟩⟩, .regular ⟨.polynomial 0,[415, 407, 21],⟨areaIndex (0,3,9),true,(78437/250000)⟩⟩,
   .regular ⟨.polynomial 36,[399, 396, 25],⟨areaIndex (1,4,5),true,(334959/1000000)⟩⟩, .regular ⟨.polynomial 37,[399, 11, 376],⟨areaIndex (1,4,9),true,(179087/500000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 389, 27],⟨areaIndex (2,4,5),true,(342447/1000000)⟩⟩, .regular ⟨.polynomial 2,[392, 11, 378],⟨areaIndex (2,4,9),true,(179779/500000)⟩⟩,
   .regular ⟨.polynomial 40,[391, 23, 27],⟨areaIndex (2,5,8),true,(41813/125000)⟩⟩, .regular ⟨.polynomial 41,[392, 23, 379],⟨areaIndex (2,5,9),true,(332369/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[389, 19, 383],⟨areaIndex (3,4,7),true,(141097/500000)⟩⟩, .regular ⟨.polynomial 43,[384, 382, 14],⟨areaIndex (4,7,9),true,(40101/125000)⟩⟩,
   .regular ⟨.polynomial 52,[435, 4, 10, 411, 374],⟨areaIndex (1,2,4),true,(747/8000)⟩⟩, .regular ⟨.polynomial 7,[11, 384, 15, 398, 363],⟨areaIndex (0,4,8),true,(120013/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(120013/1000000)⟩, ⟨areaIndex (1,2,4),true,(747/8000)⟩, ⟨areaIndex (4,7,9),true,(40101/125000)⟩,
   ⟨areaIndex (3,4,7),true,(141097/500000)⟩, ⟨areaIndex (2,5,9),true,(332369/1000000)⟩, ⟨areaIndex (2,5,8),true,(41813/125000)⟩,
   ⟨areaIndex (2,4,9),true,(179779/500000)⟩, ⟨areaIndex (2,4,5),true,(342447/1000000)⟩, ⟨areaIndex (1,4,9),true,(179087/500000)⟩,
   ⟨areaIndex (1,4,5),true,(334959/1000000)⟩, ⟨areaIndex (0,3,9),true,(78437/250000)⟩, ⟨areaIndex (0,3,4),true,(330671/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[45, 6, 16, 413, 367],⟨areaIndex (0,2,9),true,(1904/15625)⟩⟩, .regular ⟨.polynomial 11,[7, 26, 17, 32, 0, 410, 379],⟨areaIndex (1,7,9),true,(139077/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 399, 5, 433, 428, 9, 335],⟨areaIndex (0,4,7),true,(123223/1000000)⟩⟩, .regular ⟨.polynomial 44,[44, 400, 6, 419, 412, 406, 40],⟨areaIndex (1,3,7),true,(26997/200000)⟩⟩,
   .regular ⟨.polynomial 15,[428, 394, 424, 397, 20, 395, 364],⟨areaIndex (0,3,8),true,(58857/500000)⟩⟩, .regular ⟨.polynomial 48,[442, 7, 418, 2, 4, 414, 29],⟨areaIndex (0,1,9),true,(15333/125000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 391, 1, 14, 20, 398, 379],⟨areaIndex (1,3,8),true,(120037/1000000)⟩⟩, .regular ⟨.polynomial 46,[410, 392, 398, 13, 12, 399, 367],⟨areaIndex (2,3,8),true,(61079/500000)⟩⟩,
   .regular ⟨.polynomial 17,[438, 5, 46],⟨areaIndex (0,2,4),true,(316711/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 417, 402],⟨areaIndex (1,3,4),true,(306037/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[416, 8, 394],⟨areaIndex (1,5,9),true,(325077/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 410, 404],⟨areaIndex (2,3,4),true,(154079/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(154079/500000)⟩, ⟨areaIndex (1,5,9),true,(325077/1000000)⟩, ⟨areaIndex (1,3,4),true,(306037/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(316711/1000000)⟩, ⟨areaIndex (2,3,8),true,(61079/500000)⟩, ⟨areaIndex (1,3,8),true,(120037/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(15333/125000)⟩, ⟨areaIndex (0,3,8),true,(58857/500000)⟩, ⟨areaIndex (1,3,7),true,(26997/200000)⟩,
   ⟨areaIndex (0,4,7),true,(123223/1000000)⟩, ⟨areaIndex (1,7,9),true,(139077/1000000)⟩, ⟨areaIndex (0,2,9),true,(1904/15625)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [15, 48] ⟨areaIndex (2,4,7),true,(100683/1000000)⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(345921/500000)⟩⟩,
   .regular ⟨.polynomial 27,[21],⟨areaIndex (2,3,4),false,(657553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[397, 11, 441, 40, 439, 24, 410],⟨areaIndex (4,5,7),true,(37241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[397, 425, 13, 41, 29, 433, 4],⟨areaIndex (2,3,7),true,(156697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[396, 0, 443, 447, 327, 22, 408],⟨areaIndex (5,7,8),true,(123011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[338, 47, 40, 448, 28, 420, 408],⟨areaIndex (3,7,9),true,(63877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[392, 21, 437, 16, 456, 20, 432],⟨areaIndex (1,2,7),true,(93039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[393, 405, 41, 20, 457, 21, 433],⟨areaIndex (1,2,8),true,(93149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[389, 5, 427, 430, 0, 420, 26],⟨areaIndex (2,7,8),true,(59251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[390, 6, 428, 431, 435, 28, 26],⟨areaIndex (2,7,9),true,(146371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 416, 422, 15, 3, 19, 432],⟨areaIndex (1,7,8),true,(98943/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(98943/1000000)⟩, ⟨areaIndex (2,7,9),true,(146371/1000000)⟩, ⟨areaIndex (2,7,8),true,(59251/500000)⟩,
   ⟨areaIndex (1,2,8),true,(93149/1000000)⟩, ⟨areaIndex (1,2,7),true,(93039/1000000)⟩, ⟨areaIndex (3,7,9),true,(63877/500000)⟩,
   ⟨areaIndex (5,7,8),true,(123011/1000000)⟩, ⟨areaIndex (2,3,7),true,(156697/1000000)⟩, ⟨areaIndex (4,5,7),true,(37241/250000)⟩,
   ⟨areaIndex (2,3,4),false,(657553/1000000)⟩, ⟨areaIndex (2,4,5),false,(345921/500000)⟩, ⟨areaIndex (2,4,7),true,(100683/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[388, 409, 42, 423, 15, 40],⟨areaIndex (0,4,8),true,(60011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[44, 7, 3, 422, 462, 460, 39],⟨areaIndex (0,1,7),true,(8061/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[45, 8, 4, 423, 12, 425],⟨areaIndex (2,4,7),false,(42903/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[390, 411, 4, 424, 19, 418, 417],⟨areaIndex (3,7,8),true,(19239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[390, 417, 419, 421, 454, 25, 450],⟨areaIndex (0,7,8),true,(24453/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[391, 418, 420, 422, 39, 45, 449],⟨areaIndex (0,8,9),true,(351197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[392, 419, 421, 423, 440, 38, 19],⟨areaIndex (1,8,9),true,(8609/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[393, 420, 422, 424, 433, 37, 35],⟨areaIndex (2,8,9),true,(86781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[394, 421, 423, 425, 13, 34, 416],⟨areaIndex (7,8,9),true,(134809/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 420],⟨areaIndex (0,4,9),true,(348831/500000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 460, 30],⟨areaIndex (0,1,3),true,(356961/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 6, 11],⟨areaIndex (0,1,8),true,(325731/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(325731/1000000)⟩, ⟨areaIndex (0,1,3),true,(356961/1000000)⟩, ⟨areaIndex (0,4,9),true,(348831/500000)⟩,
   ⟨areaIndex (7,8,9),true,(134809/1000000)⟩, ⟨areaIndex (2,8,9),true,(86781/500000)⟩, ⟨areaIndex (1,8,9),true,(8609/50000)⟩,
   ⟨areaIndex (0,8,9),true,(351197/1000000)⟩, ⟨areaIndex (0,7,8),true,(24453/250000)⟩, ⟨areaIndex (3,7,8),true,(19239/200000)⟩,
   ⟨areaIndex (2,4,7),false,(42903/100000)⟩, ⟨areaIndex (0,1,7),true,(8061/62500)⟩, ⟨areaIndex (0,4,8),true,(60011/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[466, 462, 19],⟨areaIndex (0,2,3),true,(342697/1000000)⟩⟩, .regular ⟨.polynomial 32,[467, 34, 24],⟨areaIndex (0,2,4),true,(158453/500000)⟩⟩,
   .regular ⟨.polynomial 34,[33, 13, 431],⟨areaIndex (0,3,4),true,(20671/62500)⟩⟩, .regular ⟨.polynomial 0,[465, 457, 20],⟨areaIndex (0,3,9),true,(156877/500000)⟩⟩,
   .regular ⟨.polynomial 36,[449, 446, 24],⟨areaIndex (1,4,5),true,(83741/250000)⟩⟩, .regular ⟨.polynomial 37,[449, 10, 426],⟨areaIndex (1,4,9),true,(17909/50000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 439, 26],⟨areaIndex (2,4,5),true,(342647/1000000)⟩⟩, .regular ⟨.polynomial 2,[442, 11, 428],⟨areaIndex (2,4,9),true,(179781/500000)⟩⟩,
   .regular ⟨.polynomial 40,[441, 22, 26],⟨areaIndex (2,5,8),true,(334513/1000000)⟩⟩, .regular ⟨.polynomial 41,[442, 22, 429],⟨areaIndex (2,5,9),true,(332371/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[439, 18, 433],⟨areaIndex (3,4,7),true,(56439/200000)⟩⟩, .regular ⟨.polynomial 43,[434, 432, 14],⟨areaIndex (4,7,9),true,(320809/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(320809/1000000)⟩, ⟨areaIndex (3,4,7),true,(56439/200000)⟩, ⟨areaIndex (2,5,9),true,(332371/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(334513/1000000)⟩, ⟨areaIndex (2,4,9),true,(179781/500000)⟩, ⟨areaIndex (2,4,5),true,(342647/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(17909/50000)⟩, ⟨areaIndex (1,4,5),true,(83741/250000)⟩, ⟨areaIndex (0,3,9),true,(156877/500000)⟩,
   ⟨areaIndex (0,3,4),true,(20671/62500)⟩, ⟨areaIndex (0,2,4),true,(158453/500000)⟩, ⟨areaIndex (0,2,3),true,(342697/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 52,[485, 4, 10, 461, 424],⟨areaIndex (1,2,4),true,(93413/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 434, 15, 448, 413],⟨areaIndex (0,4,8),true,(60023/500000)⟩⟩,
   .regular ⟨.polynomial 9,[44, 6, 16, 463, 417],⟨areaIndex (0,2,9),true,(30467/250000)⟩⟩, .regular ⟨.polynomial 11,[7, 25, 17, 31, 0, 460, 429],⟨areaIndex (1,7,9),true,(139089/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 449, 5, 483, 478, 9, 385],⟨areaIndex (0,4,7),true,(123257/1000000)⟩⟩, .regular ⟨.polynomial 44,[43, 450, 6, 469, 462, 456, 39],⟨areaIndex (1,3,7),true,(134987/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[478, 444, 474, 447, 20, 445, 414],⟨areaIndex (0,3,8),true,(29429/250000)⟩⟩, .regular ⟨.polynomial 48,[492, 7, 468, 2, 4, 464, 28],⟨areaIndex (0,1,9),true,(30669/250000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 441, 1, 14, 20, 448, 429],⟨areaIndex (1,3,8),true,(60021/500000)⟩⟩, .regular ⟨.polynomial 46,[460, 442, 448, 13, 12, 449, 417],⟨areaIndex (2,3,8),true,(122159/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[450, 368, 24, 449, 18, 447, 433],⟨areaIndex (5,8,9),true,(123867/1000000)⟩⟩, .regular ⟨.polynomial 17,[489, 6, 46],⟨areaIndex (0,2,4),true,(15847/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(15847/50000)⟩, ⟨areaIndex (5,8,9),true,(123867/1000000)⟩, ⟨areaIndex (2,3,8),true,(122159/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(60021/500000)⟩, ⟨areaIndex (0,1,9),true,(30669/250000)⟩, ⟨areaIndex (0,3,8),true,(29429/250000)⟩,
   ⟨areaIndex (1,3,7),true,(134987/1000000)⟩, ⟨areaIndex (0,4,7),true,(123257/1000000)⟩, ⟨areaIndex (1,7,9),true,(139089/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(30467/250000)⟩, ⟨areaIndex (0,4,8),true,(60023/500000)⟩, ⟨areaIndex (1,2,4),true,(93413/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 20,[3, 468, 453],⟨areaIndex (1,3,4),true,(153021/500000)⟩⟩, .regular ⟨.polynomial 22,[467, 9, 445],⟨areaIndex (1,5,9),true,(325089/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 461, 455],⟨areaIndex (2,3,4),true,(308159/1000000)⟩⟩, .regular ⟨.polynomial 25,[452, 448, 4],⟨areaIndex (4,5,9),true,(309867/1000000)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [17, 49] ⟨areaIndex (2,4,7),true,(12601/125000)⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,5),false,(691841/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[23],⟨areaIndex (2,3,4),false,(657353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[449, 13, 493, 41, 491, 26, 462],⟨areaIndex (4,5,7),true,(74483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[449, 477, 15, 42, 31, 485, 5],⟨areaIndex (2,3,7),true,(1567/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[448, 0, 495, 499, 379, 24, 460],⟨areaIndex (5,7,8),true,(30753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[390, 48, 41, 500, 30, 472, 460],⟨areaIndex (3,7,9),true,(127757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[444, 23, 489, 18, 508, 22, 484],⟨areaIndex (1,2,7),true,(93043/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93043/1000000)⟩, ⟨areaIndex (3,7,9),true,(127757/1000000)⟩, ⟨areaIndex (5,7,8),true,(30753/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1567/10000)⟩, ⟨areaIndex (4,5,7),true,(74483/500000)⟩, ⟨areaIndex (2,3,4),false,(657353/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(691841/1000000)⟩, ⟨areaIndex (2,4,7),true,(12601/125000)⟩, ⟨areaIndex (4,5,9),true,(309867/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(308159/1000000)⟩, ⟨areaIndex (1,5,9),true,(325089/1000000)⟩, ⟨areaIndex (1,3,4),true,(153021/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[445, 457, 42, 22, 509, 23, 485],⟨areaIndex (1,2,8),true,(23291/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[441, 5, 479, 482, 0, 472, 28],⟨areaIndex (2,7,8),true,(23701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[442, 6, 480, 483, 487, 30, 28],⟨areaIndex (2,7,9),true,(36593/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 468, 474, 17, 3, 21, 484],⟨areaIndex (1,7,8),true,(49473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[440, 461, 44, 475, 16, 42],⟨areaIndex (0,4,8),true,(2401/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[441, 462, 45, 476, 26, 450],⟨areaIndex (0,8,9),false,(657437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[97, 8, 4, 475, 515, 513, 42],⟨areaIndex (0,1,7),true,(6449/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[98, 9, 5, 476, 13, 478],⟨areaIndex (2,4,7),false,(107257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[442, 469, 471, 473, 506, 27, 502],⟨areaIndex (0,7,8),true,(48909/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[443, 470, 472, 474, 41, 47, 501],⟨areaIndex (0,8,9),true,(439/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[444, 471, 473, 475, 492, 40, 20],⟨areaIndex (1,8,9),true,(172183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[445, 472, 474, 476, 416, 17],⟨areaIndex (2,5,8),false,(601547/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(601547/1000000)⟩, ⟨areaIndex (1,8,9),true,(172183/1000000)⟩, ⟨areaIndex (0,8,9),true,(439/1250)⟩,
   ⟨areaIndex (0,7,8),true,(48909/500000)⟩, ⟨areaIndex (2,4,7),false,(107257/250000)⟩, ⟨areaIndex (0,1,7),true,(6449/50000)⟩,
   ⟨areaIndex (0,8,9),false,(657437/1000000)⟩, ⟨areaIndex (0,4,8),true,(2401/20000)⟩, ⟨areaIndex (1,7,8),true,(49473/500000)⟩,
   ⟨areaIndex (2,7,9),true,(36593/250000)⟩, ⟨areaIndex (2,7,8),true,(23701/200000)⟩, ⟨areaIndex (1,2,8),true,(23291/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[446, 473, 475, 477, 486, 40, 38],⟨areaIndex (2,8,9),true,(173563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[447, 474, 476, 478, 14, 37, 469],⟨areaIndex (7,8,9),true,(13481/100000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 473],⟨areaIndex (0,4,9),true,(174417/250000)⟩⟩, .regular ⟨.polynomial 50,[8, 513, 33],⟨areaIndex (0,1,3),true,(356967/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[470, 9, 514],⟨areaIndex (1,3,7),false,(304367/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 8, 13],⟨areaIndex (0,1,8),true,(20359/62500)⟩⟩,
   .regular ⟨.polynomial 31,[520, 516, 21],⟨areaIndex (0,2,3),true,(3427/10000)⟩⟩, .regular ⟨.polynomial 32,[521, 38, 26],⟨areaIndex (0,2,4),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 15, 485],⟨areaIndex (0,3,4),true,(165383/500000)⟩⟩, .regular ⟨.polynomial 0,[519, 511, 22],⟨areaIndex (0,3,9),true,(313757/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[503, 500, 26],⟨areaIndex (1,4,5),true,(167483/500000)⟩⟩, .regular ⟨.polynomial 37,[503, 12, 480],⟨areaIndex (1,4,9),true,(358183/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(358183/1000000)⟩, ⟨areaIndex (1,4,5),true,(167483/500000)⟩, ⟨areaIndex (0,3,9),true,(313757/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(165383/500000)⟩, ⟨areaIndex (0,2,4),true,(63413/200000)⟩, ⟨areaIndex (0,2,3),true,(3427/10000)⟩,
   ⟨areaIndex (0,1,8),true,(20359/62500)⟩, ⟨areaIndex (1,3,7),false,(304367/500000)⟩, ⟨areaIndex (0,1,3),true,(356967/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(174417/250000)⟩, ⟨areaIndex (7,8,9),true,(13481/100000)⟩, ⟨areaIndex (2,8,9),true,(173563/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 39,[31, 493, 28],⟨areaIndex (2,4,5),true,(171387/500000)⟩⟩, .regular ⟨.polynomial 2,[496, 12, 482],⟨areaIndex (2,4,9),true,(359563/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[495, 24, 28],⟨areaIndex (2,5,8),true,(334517/1000000)⟩⟩, .regular ⟨.polynomial 41,[496, 24, 483],⟨areaIndex (2,5,9),true,(83093/250000)⟩⟩,
   .regular ⟨.polynomial 43,[487, 485, 14],⟨areaIndex (4,7,9),true,(32081/100000)⟩⟩, .regular ⟨.polynomial 52,[538, 3, 9, 514, 477],⟨areaIndex (1,2,4),true,(18687/200000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 487, 15, 501, 466],⟨areaIndex (0,4,8),true,(60033/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 5, 16, 516, 470],⟨areaIndex (0,2,9),true,(60937/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 40, 524, 496, 477],⟨areaIndex (3,5,9),true,(17493/125000)⟩⟩, .regular ⟨.polynomial 47,[12, 502, 58, 536, 531, 8, 438],⟨areaIndex (0,4,7),true,(123277/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[45, 503, 59, 522, 515, 509, 40],⟨areaIndex (1,3,7),true,(33747/250000)⟩⟩, .regular ⟨.polynomial 54,[531, 36, 43, 533, 527, 60, 480],⟨areaIndex (3,5,7),true,(8481/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8481/62500)⟩, ⟨areaIndex (1,3,7),true,(33747/250000)⟩, ⟨areaIndex (0,4,7),true,(123277/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(17493/125000)⟩, ⟨areaIndex (0,2,9),true,(60937/500000)⟩, ⟨areaIndex (0,4,8),true,(60033/500000)⟩,
   ⟨areaIndex (1,2,4),true,(18687/200000)⟩, ⟨areaIndex (4,7,9),true,(32081/100000)⟩, ⟨areaIndex (2,5,9),true,(83093/250000)⟩,
   ⟨areaIndex (2,5,8),true,(334517/1000000)⟩, ⟨areaIndex (2,4,9),true,(359563/1000000)⟩, ⟨areaIndex (2,4,5),true,(171387/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 48,[545, 7, 521, 2, 4, 517, 28],⟨areaIndex (0,1,9),true,(61341/500000)⟩⟩, .regular ⟨.polynomial 51,[21, 494, 54, 13, 19, 501, 482],⟨areaIndex (1,3,8),true,(30011/250000)⟩⟩,
   .regular ⟨.polynomial 46,[513, 495, 501, 12, 11, 502, 470],⟨areaIndex (2,3,8),true,(1527/12500)⟩⟩, .regular ⟨.polynomial 55,[32, 537, 4],⟨areaIndex (0,1,3),true,(44621/125000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 6, 521],⟨areaIndex (0,1,4),true,(345257/1000000)⟩⟩, .regular ⟨.polynomial 18,[58, 10, 506],⟨areaIndex (0,3,4),true,(165391/500000)⟩⟩,
   .regular ⟨.polynomial 57,[487, 532, 13],⟨areaIndex (0,4,7),false,(466327/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 523, 508],⟨areaIndex (1,3,4),true,(76511/250000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 515, 509],⟨areaIndex (2,3,4),true,(963/3125)⟩⟩, .regular ⟨.polynomial 58,[450, 514, 9],⟨areaIndex (2,3,7),false,(30769/62500)⟩⟩,
   .support 49 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [71, 51] ⟨areaIndex (2,4,7),true,(100863/1000000)⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,5),false,(2162/3125)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(2162/3125)⟩, ⟨areaIndex (2,4,7),true,(100863/1000000)⟩, ⟨areaIndex (2,3,7),false,(30769/62500)⟩,
   ⟨areaIndex (2,3,4),true,(963/3125)⟩, ⟨areaIndex (1,3,4),true,(76511/250000)⟩, ⟨areaIndex (0,4,7),false,(466327/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(165391/500000)⟩, ⟨areaIndex (0,1,4),true,(345257/1000000)⟩, ⟨areaIndex (0,1,3),true,(44621/125000)⟩,
   ⟨areaIndex (2,3,8),true,(1527/12500)⟩, ⟨areaIndex (1,3,8),true,(30011/250000)⟩, ⟨areaIndex (0,1,9),true,(61341/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 27,[23],⟨areaIndex (2,3,4),false,(328613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[503, 14, 547, 42, 545, 26, 516],⟨areaIndex (4,5,7),true,(148967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[503, 531, 16, 43, 31, 539, 5],⟨areaIndex (2,3,7),true,(156701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[443, 49, 42, 553, 29, 525, 513],⟨areaIndex (3,7,9),true,(63879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,1, true⟩,[497, 23, 542, 18, 505, 504],⟨areaIndex (0,1,7),false,(495537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[498, 510, 43, 22, 562, 23, 538],⟨areaIndex (1,2,8),true,(93173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[48, 40, 544, 45, 502, 483],⟨areaIndex (2,7,9),false,(4503/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[495, 5, 533, 536, 1, 526, 28],⟨areaIndex (2,7,8),true,(118507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[44, 58, 0, 525, 565, 563, 38],⟨areaIndex (0,1,7),true,(64491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[45, 59, 1, 526, 9, 528],⟨areaIndex (2,4,7),false,(429027/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(429027/1000000)⟩, ⟨areaIndex (0,1,7),true,(64491/500000)⟩, ⟨areaIndex (2,7,8),true,(118507/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(4503/8000)⟩, ⟨areaIndex (1,2,8),true,(93173/1000000)⟩, ⟨areaIndex (0,1,7),false,(495537/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(63879/500000)⟩, ⟨areaIndex (2,3,7),true,(156701/1000000)⟩, ⟨areaIndex (4,5,7),true,(148967/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(328613/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(279705461/500000000)⟩, ⟨areaIndex (0,1,3),true,(44621/125000)⟩,
   ⟨areaIndex (0,1,4),true,(345257/1000000)⟩, ⟨areaIndex (0,1,4),false,(10002339/12500000)⟩, ⟨areaIndex (0,1,7),true,(64491/500000)⟩,
   ⟨areaIndex (0,1,7),false,(495537/1000000)⟩, ⟨areaIndex (0,1,9),true,(61341/500000)⟩, ⟨areaIndex (0,1,9),false,(35374841479/50000000000)⟩,
   ⟨areaIndex (0,2,3),true,(3427/10000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(60937/500000)⟩, ⟨areaIndex (0,2,9),false,(42092173/62500000)⟩, ⟨areaIndex (0,3,4),true,(165391/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(313757/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(123277/1000000)⟩, ⟨areaIndex (0,4,7),false,(466327/1000000)⟩, ⟨areaIndex (0,4,9),true,(174417/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(76511/250000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(33747/250000)⟩,
   ⟨areaIndex (1,3,7),false,(304367/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(358183/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(963/3125)⟩, ⟨areaIndex (2,3,4),false,(328613/500000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(156701/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(30769/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,4,5),true,(171387/500000)⟩, ⟨areaIndex (2,4,5),false,(2162/3125)⟩, ⟨areaIndex (2,4,7),true,(100863/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(429027/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(359563/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(39299192171/50000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(83093/250000)⟩,
   ⟨areaIndex (2,7,9),false,(4503/8000)⟩, ⟨areaIndex (2,8,9),true,(173563/1000000)⟩, ⟨areaIndex (2,8,9),false,(37499/62500)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (3,4,7),true,(56439/200000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(8481/62500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(17493/125000)⟩, ⟨areaIndex (3,7,9),true,(63879/500000)⟩,
   ⟨areaIndex (3,7,9),false,(601137/1000000)⟩, ⟨areaIndex (4,7,9),true,(32081/100000)⟩, ⟨areaIndex (4,7,9),false,(330587/500000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpppStage2
