module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(835813/1000000)), ((21139/200000),(70803/125000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(70803/125000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(375401/500000)), ((119863/1000000),(700963/1000000)), ((82649/200000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(19537/31250))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,3,9),false,(96865866357/200000000000)⟩, ⟨areaIndex (2,3,4),false,(434179/500000)⟩, ⟨areaIndex (1,5,9),false,(6002398893/6250000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(70803/125000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(62316340011/125000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(898569821899/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(162710113569/200000000000)⟩,
   ⟨areaIndex (0,1,8),false,(24950138009/31250000000)⟩, ⟨areaIndex (0,1,5),false,(62316340011/125000000000)⟩, ⟨areaIndex (0,1,4),false,(70803/125000)⟩,
   ⟨areaIndex (0,1,3),false,(109516878161/125000000000)⟩, ⟨areaIndex (0,1,2),false,(324246131033/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (96865866357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (434179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (6002398893/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (70803/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (62316340011/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898569821899/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (162710113569/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (24950138009/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (62316340011/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (70803/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (109516878161/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (324246131033/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 1 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 3 4 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 8 1 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms26 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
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
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,5,8) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 2 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 8 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 9 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 1 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,5,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,1,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 1 7 8 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,3,5,7)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,1,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,3,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 2 3 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,1,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 48, 31],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 32, 30],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 52, 55, 54, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[70, 43, 67, 45, 22],⟨areaIndex (2,4,9),true,(115503/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 34, 56, 44, 8],⟨areaIndex (1,3,9),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 5,[57, 34, 56, 36, 7],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 35, 47, 37, 8],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 7,[48, 37, 47, 39, 11],⟨areaIndex (3,5,9),true,(20441/125000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 40, 69, 60, 25],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 9,[79, 41, 70, 60, 16],⟨areaIndex (0,3,5),true,(14263/125000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 41, 72, 58, 9],⟨areaIndex (0,4,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[59, 40, 56, 42, 10],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (0,4,8),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(14263/125000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(20441/125000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (1,3,9),true,(26709/250000)⟩, ⟨areaIndex (2,4,9),true,(115503/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 72, 44, 81, 3, 75, 21],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 69, 43, 82, 8, 0, 19],⟨areaIndex (0,3,7),true,(113343/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 58, 43, 63, 45, 60, 12],⟨areaIndex (1,3,7),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 15,[67, 48, 45, 69, 10, 53, 21],⟨areaIndex (2,3,7),true,(112293/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 61, 63, 45, 11, 4, 26],⟨areaIndex (5,8,9),true,(127923/1000000)⟩⟩, .regular ⟨.polynomial 17,[86, 3, 2],⟨areaIndex (0,1,3),true,(314989/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[83, 4, 2],⟨areaIndex (0,2,3),true,(79659/250000)⟩⟩, .regular ⟨.polynomial 19,[81, 8, 50],⟨areaIndex (0,3,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 20,[30, 14, 51],⟨areaIndex (1,4,8),false,(312279/500000)⟩⟩, .regular ⟨.polynomial 21,[14, 58, 52],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 51, 10],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [91, 2] ⟨areaIndex (0,1,4),true,(54333/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(54333/500000)⟩, ⟨areaIndex (3,4,5),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,4,8),false,(312279/500000)⟩, ⟨areaIndex (0,3,4),true,(57071/200000)⟩, ⟨areaIndex (0,2,3),true,(79659/250000)⟩,
   ⟨areaIndex (0,1,3),true,(314989/1000000)⟩, ⟨areaIndex (5,8,9),true,(127923/1000000)⟩, ⟨areaIndex (2,3,7),true,(112293/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(54323/500000)⟩, ⟨areaIndex (0,3,7),true,(113343/1000000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 25,[65],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[51, 12, 13, 96, 91, 80, 67],⟨areaIndex (2,7,9),true,(23213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[49, 72, 85, 97, 9, 25, 21],⟨areaIndex (2,3,7),true,(1994/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[49, 72, 85, 98, 9, 81, 59],⟨areaIndex (3,4,7),true,(163583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[50, 73, 86, 99, 92, 24, 58],⟨areaIndex (3,7,8),true,(102573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[51, 74, 87, 100, 20, 79, 58],⟨areaIndex (4,7,8),true,(28747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[51, 3, 18, 97, 93, 71, 9],⟨areaIndex (4,5,7),true,(136369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[51, 5, 89, 98, 23, 74, 25],⟨areaIndex (3,5,7),true,(80589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[52, 6, 90, 99, 93, 69, 17],⟨areaIndex (5,7,8),true,(30651/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[52, 66, 24, 97, 99, 75, 31],⟨areaIndex (2,8,9),true,(115843/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(115843/1000000)⟩, ⟨areaIndex (5,7,8),true,(30651/250000)⟩, ⟨areaIndex (3,5,7),true,(80589/500000)⟩,
   ⟨areaIndex (4,5,7),true,(136369/1000000)⟩, ⟨areaIndex (4,7,8),true,(28747/250000)⟩, ⟨areaIndex (3,7,8),true,(102573/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(163583/500000)⟩, ⟨areaIndex (2,3,7),true,(1994/15625)⟩, ⟨areaIndex (2,7,9),true,(23213/200000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[46, 6, 85, 21, 106, 26, 97],⟨areaIndex (0,5,7),true,(47597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[47, 68, 85, 31, 61, 60],⟨areaIndex (0,1,8),false,(144763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[48, 69, 86, 32, 14, 18],⟨areaIndex (0,4,8),true,(100323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[49, 70, 87, 33, 109, 29, 100],⟨areaIndex (0,5,8),true,(99583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, false⟩,[50, 71, 88, 34, 49, 47],⟨areaIndex (1,5,8),false,(401727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[51, 72, 89, 35, 32, 18],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 7, 86, 88, 39, 83, 35],⟨areaIndex (2,3,7),true,(34679/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 8, 87, 89, 96, 77, 7],⟨areaIndex (2,7,9),true,(117173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 10, 80, 1, 116, 26, 114],⟨areaIndex (0,1,7),true,(3809/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[47, 3, 74, 76, 61, 59],⟨areaIndex (0,5,8),false,(679221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[48, 4, 75, 77, 32, 33, 9],⟨areaIndex (0,7,8),true,(12421/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[49, 5, 76, 78, 57, 38],⟨areaIndex (1,4,8),false,(591853/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(591853/1000000)⟩, ⟨areaIndex (0,7,8),true,(12421/125000)⟩, ⟨areaIndex (0,5,8),false,(679221/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(3809/31250)⟩, ⟨areaIndex (2,7,9),true,(117173/1000000)⟩, ⟨areaIndex (2,3,7),true,(34679/250000)⟩,
   ⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (1,5,8),false,(401727/500000)⟩, ⟨areaIndex (0,5,8),true,(99583/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(100323/1000000)⟩, ⟨areaIndex (0,1,8),false,(144763/200000)⟩, ⟨areaIndex (0,5,7),true,(47597/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[50, 6, 77, 79, 57, 55],⟨areaIndex (1,5,8),false,(765023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[51, 7, 78, 80, 27, 90],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[51, 77, 78, 81, 7, 88, 6],⟨areaIndex (2,7,8),true,(20473/200000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [85, 25] ⟨areaIndex (2,4,9),true,(86453/500000)⟩,
   .regular ⟨.polynomial 27,[96, 21],⟨areaIndex (1,3,4),true,(702423/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 6, 97],⟨areaIndex (0,1,8),true,(19641/62500)⟩⟩,
   .regular ⟨.polynomial 29,[119, 110, 10],⟨areaIndex (0,2,9),true,(303173/1000000)⟩⟩, .regular ⟨.polynomial 30,[117, 16, 86],⟨areaIndex (0,3,4),true,(286323/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[105, 100, 24],⟨areaIndex (1,4,8),true,(75247/250000)⟩⟩, .regular ⟨.polynomial 32,[103, 101, 22],⟨areaIndex (1,5,8),true,(77151/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 95, 89],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 34,[97, 95, 26],⟨areaIndex (2,4,5),true,(322369/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(322369/1000000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,5,8),true,(77151/250000)⟩,
   ⟨areaIndex (1,4,8),true,(75247/250000)⟩, ⟨areaIndex (0,3,4),true,(286323/1000000)⟩, ⟨areaIndex (0,2,9),true,(303173/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(19641/62500)⟩, ⟨areaIndex (1,3,4),true,(702423/1000000)⟩, ⟨areaIndex (2,4,9),true,(86453/500000)⟩,
   ⟨areaIndex (2,7,8),true,(20473/200000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (1,5,8),false,(765023/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[96, 9, 25],⟨areaIndex (2,5,8),true,(317969/1000000)⟩⟩, .regular ⟨.polynomial 36,[97, 17, 87],⟨areaIndex (2,5,9),true,(303173/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[93, 91, 20],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩, .regular ⟨.polynomial 2,[118, 58, 116, 10, 69],⟨areaIndex (1,2,3),true,(851/8000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 108, 58, 113, 16],⟨areaIndex (1,3,7),true,(138147/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 95, 12, 105, 38],⟨areaIndex (1,3,9),true,(65883/500000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 95, 117, 97, 68],⟨areaIndex (1,3,8),true,(22261/125000)⟩⟩, .regular ⟨.polynomial 6,[8, 96, 108, 98, 69],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 7,[109, 98, 108, 5, 41],⟨areaIndex (3,5,9),true,(197923/1000000)⟩⟩, .regular ⟨.polynomial 8,[45, 6, 130, 16, 86],⟨areaIndex (1,4,5),true,(2841/25000)⟩⟩,
   .regular ⟨.polynomial 9,[140, 7, 131, 121, 77],⟨areaIndex (0,3,5),true,(115343/1000000)⟩⟩, .regular ⟨.polynomial 10,[17, 102, 133, 14, 70],⟨areaIndex (0,4,8),true,(27387/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(27387/250000)⟩, ⟨areaIndex (0,3,5),true,(115343/1000000)⟩, ⟨areaIndex (1,4,5),true,(2841/25000)⟩,
   ⟨areaIndex (3,5,9),true,(197923/1000000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (1,3,8),true,(22261/125000)⟩,
   ⟨areaIndex (1,3,9),true,(65883/500000)⟩, ⟨areaIndex (1,3,7),true,(138147/1000000)⟩, ⟨areaIndex (1,2,3),true,(851/8000)⟩,
   ⟨areaIndex (3,4,5),true,(286543/1000000)⟩, ⟨areaIndex (2,5,9),true,(303173/1000000)⟩, ⟨areaIndex (2,5,8),true,(317969/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[15, 101, 14, 103, 71],⟨areaIndex (4,5,8),true,(54271/500000)⟩⟩, .regular ⟨.polynomial 12,[20, 36, 10, 28, 3, 59, 82],⟨areaIndex (0,4,7),true,(115811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 130, 104, 29, 8, 0, 80],⟨areaIndex (0,3,7),true,(25627/200000)⟩⟩, .regular ⟨.polynomial 38,[6, 129, 13, 10, 115, 121, 50],⟨areaIndex (1,7,9),true,(19293/200000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 112, 46, 142, 1, 16, 51],⟨areaIndex (0,4,7),true,(34409/250000)⟩⟩, .regular ⟨.polynomial 40,[118, 104, 15, 108, 117, 4, 77],⟨areaIndex (2,4,8),true,(1891/20000)⟩⟩,
   .regular ⟨.polynomial 41,[108, 17, 26, 107, 118, 5, 51],⟨areaIndex (5,8,9),true,(31869/200000)⟩⟩, .regular ⟨.polynomial 17,[34, 4, 14],⟨areaIndex (0,1,3),true,(38817/100000)⟩⟩,
   .regular ⟨.polynomial 18,[145, 5, 37],⟨areaIndex (0,2,3),true,(359851/1000000)⟩⟩, .regular ⟨.polynomial 19,[143, 9, 112],⟨areaIndex (0,3,4),true,(73887/250000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 25, 113],⟨areaIndex (1,3,8),false,(500317/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 5, 114],⟨areaIndex (2,3,4),true,(150737/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(150737/500000)⟩, ⟨areaIndex (1,3,8),false,(500317/1000000)⟩, ⟨areaIndex (0,3,4),true,(73887/250000)⟩,
   ⟨areaIndex (0,2,3),true,(359851/1000000)⟩, ⟨areaIndex (0,1,3),true,(38817/100000)⟩, ⟨areaIndex (5,8,9),true,(31869/200000)⟩,
   ⟨areaIndex (2,4,8),true,(1891/20000)⟩, ⟨areaIndex (0,4,7),true,(34409/250000)⟩, ⟨areaIndex (1,7,9),true,(19293/200000)⟩,
   ⟨areaIndex (0,3,7),true,(25627/200000)⟩, ⟨areaIndex (0,4,7),true,(115811/1000000)⟩, ⟨areaIndex (4,5,8),true,(54271/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[115, 113, 11],⟨areaIndex (3,4,5),true,(147271/500000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 37] ⟨areaIndex (0,1,4),true,(33111/250000)⟩,
   .regular ⟨.polynomial 42,[22],⟨areaIndex (1,2,5),true,(851/8000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(352729/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(349263/500000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (2,3,4),false,(677631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[114, 25, 15, 45, 35, 143, 130],⟨areaIndex (2,7,9),true,(126139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[53, 135, 44, 46, 10, 27, 23],⟨areaIndex (2,3,7),true,(70107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[112, 16, 148, 47, 10, 39, 122],⟨areaIndex (3,4,7),true,(65873/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[113, 17, 149, 48, 155, 26, 121],⟨areaIndex (3,7,8),true,(51363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[114, 18, 150, 49, 22, 37, 121],⟨areaIndex (4,7,8),true,(59369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[114, 3, 20, 160, 156, 35, 10],⟨areaIndex (4,5,7),true,(73283/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(73283/500000)⟩, ⟨areaIndex (4,7,8),true,(59369/500000)⟩, ⟨areaIndex (3,7,8),true,(51363/500000)⟩,
   ⟨areaIndex (3,4,7),true,(65873/200000)⟩, ⟨areaIndex (2,3,7),true,(70107/500000)⟩, ⟨areaIndex (2,7,9),true,(126139/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(677631/1000000)⟩, ⟨areaIndex (2,4,5),false,(349263/500000)⟩, ⟨areaIndex (2,3,5),false,(352729/500000)⟩,
   ⟨areaIndex (1,2,5),true,(851/8000)⟩, ⟨areaIndex (0,1,4),true,(33111/250000)⟩, ⟨areaIndex (3,4,5),true,(147271/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[114, 5, 152, 161, 25, 137, 27],⟨areaIndex (3,5,7),true,(83347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[115, 6, 153, 162, 57, 36, 18],⟨areaIndex (5,7,8),true,(17107/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[108, 5, 147, 33, 168, 27, 159],⟨areaIndex (0,5,7),true,(95323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[109, 130, 42, 32, 123, 122],⟨areaIndex (0,1,8),false,(723351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[110, 131, 43, 33, 14, 18],⟨areaIndex (0,4,8),true,(56621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[111, 132, 44, 34, 171, 30, 162],⟨areaIndex (0,5,8),true,(100519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[112, 133, 45, 35, 32, 17],⟨areaIndex (4,5,8),true,(27737/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[54, 5, 147, 149, 39, 144, 35],⟨areaIndex (2,3,7),true,(144927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 7, 140, 0, 176, 24, 174],⟨areaIndex (0,1,7),true,(16489/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[107, 2, 134, 136, 30, 28, 6],⟨areaIndex (0,7,8),true,(54147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[108, 3, 135, 137, 116, 36],⟨areaIndex (1,4,8),false,(591397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[109, 4, 136, 138, 23, 148],⟨areaIndex (2,3,8),true,(57121/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(57121/500000)⟩, ⟨areaIndex (1,4,8),false,(591397/1000000)⟩, ⟨areaIndex (0,7,8),true,(54147/500000)⟩,
   ⟨areaIndex (0,1,7),true,(16489/125000)⟩, ⟨areaIndex (2,3,7),true,(144927/1000000)⟩, ⟨areaIndex (4,5,8),true,(27737/250000)⟩,
   ⟨areaIndex (0,5,8),true,(100519/1000000)⟩, ⟨areaIndex (0,4,8),true,(56621/500000)⟩, ⟨areaIndex (0,1,8),false,(723351/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95323/1000000)⟩, ⟨areaIndex (5,7,8),true,(17107/125000)⟩, ⟨areaIndex (3,5,7),true,(83347/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[110, 5, 137, 139, 20, 19],⟨areaIndex (2,5,8),false,(29601/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[111, 6, 138, 140, 149, 57, 47],⟨areaIndex (2,8,9),true,(139191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[111, 137, 138, 141, 6, 148, 19],⟨areaIndex (2,7,8),true,(104399/1000000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [49, 22] ⟨areaIndex (2,4,9),true,(7547/40000)⟩,
   .regular ⟨.polynomial 27,[156, 18],⟨areaIndex (1,3,4),true,(43911/62500)⟩⟩, .regular ⟨.polynomial 28,[8, 7, 157],⟨areaIndex (0,1,8),true,(166603/500000)⟩⟩,
   .regular ⟨.polynomial 43,[179, 39, 10],⟨areaIndex (0,2,3),true,(183031/500000)⟩⟩, .regular ⟨.polynomial 29,[180, 171, 24],⟨areaIndex (0,2,9),true,(312139/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[178, 15, 147],⟨areaIndex (0,3,4),true,(149621/500000)⟩⟩, .regular ⟨.polynomial 31,[166, 161, 22],⟨areaIndex (1,4,8),true,(152369/500000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 162, 20],⟨areaIndex (1,5,8),true,(40357/125000)⟩⟩, .regular ⟨.polynomial 33,[11, 41, 150],⟨areaIndex (2,3,4),true,(9431/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(9431/31250)⟩, ⟨areaIndex (1,5,8),true,(40357/125000)⟩, ⟨areaIndex (1,4,8),true,(152369/500000)⟩,
   ⟨areaIndex (0,3,4),true,(149621/500000)⟩, ⟨areaIndex (0,2,9),true,(312139/1000000)⟩, ⟨areaIndex (0,2,3),true,(183031/500000)⟩,
   ⟨areaIndex (0,1,8),true,(166603/500000)⟩, ⟨areaIndex (1,3,4),true,(43911/62500)⟩, ⟨areaIndex (2,4,9),true,(7547/40000)⟩,
   ⟨areaIndex (2,7,8),true,(104399/1000000)⟩, ⟨areaIndex (2,8,9),true,(139191/1000000)⟩, ⟨areaIndex (2,5,8),false,(29601/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[158, 156, 24],⟨areaIndex (2,4,5),true,(166283/500000)⟩⟩, .regular ⟨.polynomial 35,[157, 10, 23],⟨areaIndex (2,5,8),true,(66851/200000)⟩⟩,
   .regular ⟨.polynomial 36,[158, 31, 148],⟨areaIndex (2,5,9),true,(312139/1000000)⟩⟩, .regular ⟨.polynomial 1,[154, 152, 20],⟨areaIndex (3,4,5),true,(74237/250000)⟩⟩,
   .regular ⟨.polynomial 2,[179, 58, 177, 11, 130],⟨areaIndex (1,2,3),true,(114169/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 169, 58, 174, 18],⟨areaIndex (1,3,7),true,(17311/125000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 156, 9, 166, 36],⟨areaIndex (0,3,9),true,(95893/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 157, 14, 167, 37],⟨areaIndex (1,3,9),true,(14343/100000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 157, 179, 159, 130],⟨areaIndex (1,3,8),true,(178113/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 158, 170, 160, 131],⟨areaIndex (2,3,8),true,(114293/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[171, 160, 170, 6, 40],⟨areaIndex (3,5,9),true,(106009/500000)⟩⟩, .regular ⟨.polynomial 8,[45, 7, 192, 18, 148],⟨areaIndex (1,4,5),true,(123307/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(123307/1000000)⟩, ⟨areaIndex (3,5,9),true,(106009/500000)⟩, ⟨areaIndex (2,3,8),true,(114293/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(178113/1000000)⟩, ⟨areaIndex (1,3,9),true,(14343/100000)⟩, ⟨areaIndex (0,3,9),true,(95893/500000)⟩,
   ⟨areaIndex (1,3,7),true,(17311/125000)⟩, ⟨areaIndex (1,2,3),true,(114169/1000000)⟩, ⟨areaIndex (3,4,5),true,(74237/250000)⟩,
   ⟨areaIndex (2,5,9),true,(312139/1000000)⟩, ⟨areaIndex (2,5,8),true,(66851/200000)⟩, ⟨areaIndex (2,4,5),true,(166283/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[202, 8, 193, 183, 139],⟨areaIndex (0,3,5),true,(117051/1000000)⟩⟩, .regular ⟨.polynomial 10,[19, 164, 195, 15, 50],⟨areaIndex (0,4,8),true,(59291/500000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 163, 15, 165, 51],⟨areaIndex (4,5,8),true,(58329/500000)⟩⟩, .regular ⟨.polynomial 13,[22, 191, 165, 30, 7, 58, 141],⟨areaIndex (0,3,7),true,(136289/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 194, 12, 20, 15, 9, 48],⟨areaIndex (0,4,9),true,(16349/62500)⟩⟩, .regular ⟨.polynomial 38,[6, 191, 14, 11, 177, 183, 49],⟨areaIndex (1,7,9),true,(50743/500000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 174, 45, 204, 2, 17, 50],⟨areaIndex (0,4,7),true,(147117/1000000)⟩⟩, .regular ⟨.polynomial 46,[26, 16, 169, 52, 11, 18, 51],⟨areaIndex (1,4,9),true,(420549/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 178, 17, 47, 180, 44, 52],⟨areaIndex (4,7,9),true,(193003/1000000)⟩⟩, .regular ⟨.polynomial 40,[182, 168, 18, 172, 181, 6, 141],⟨areaIndex (2,4,8),true,(96501/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[172, 20, 30, 171, 182, 7, 52],⟨areaIndex (5,8,9),true,(179527/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 7, 17],⟨areaIndex (0,1,3),true,(406689/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(406689/1000000)⟩, ⟨areaIndex (5,8,9),true,(179527/1000000)⟩, ⟨areaIndex (2,4,8),true,(96501/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(193003/1000000)⟩, ⟨areaIndex (1,4,9),true,(420549/1000000)⟩, ⟨areaIndex (0,4,7),true,(147117/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(50743/500000)⟩, ⟨areaIndex (0,4,9),true,(16349/62500)⟩, ⟨areaIndex (0,3,7),true,(136289/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(58329/500000)⟩, ⟨areaIndex (0,4,8),true,(59291/500000)⟩, ⟨areaIndex (0,3,5),true,(117051/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[209, 8, 40],⟨areaIndex (0,2,3),true,(46777/125000)⟩⟩, .regular ⟨.polynomial 19,[207, 11, 176],⟨areaIndex (0,3,4),true,(152291/500000)⟩⟩,
   .regular ⟨.polynomial 20,[156, 28, 177],⟨areaIndex (1,3,8),false,(496567/1000000)⟩⟩, .regular ⟨.polynomial 48,[193, 9, 173],⟨areaIndex (1,5,9),true,(143743/500000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 6, 179],⟨areaIndex (2,3,4),true,(151897/500000)⟩⟩, .regular ⟨.polynomial 22,[180, 178, 14],⟨areaIndex (3,4,5),true,(151329/500000)⟩⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 43] ⟨areaIndex (0,1,4),true,(140579/1000000)⟩, .regular ⟨.polynomial 42,[26],⟨areaIndex (1,2,5),true,(114169/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(348671/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(348103/500000)⟩⟩,
   .regular ⟨.polynomial 25,[33],⟨areaIndex (2,3,4),false,(333717/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[55, 199, 49, 50, 10, 30, 25],⟨areaIndex (2,3,7),true,(1181/8000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1181/8000)⟩, ⟨areaIndex (2,3,4),false,(333717/500000)⟩, ⟨areaIndex (2,4,5),false,(348103/500000)⟩,
   ⟨areaIndex (2,3,5),false,(348671/500000)⟩, ⟨areaIndex (1,2,5),true,(114169/1000000)⟩, ⟨areaIndex (0,1,4),true,(140579/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(151329/500000)⟩, ⟨areaIndex (2,3,4),true,(151897/500000)⟩, ⟨areaIndex (1,5,9),true,(143743/500000)⟩,
   ⟨areaIndex (1,3,8),false,(496567/1000000)⟩, ⟨areaIndex (0,3,4),true,(152291/500000)⟩, ⟨areaIndex (0,2,3),true,(46777/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[56, 200, 50, 51, 40, 209, 46],⟨areaIndex (2,7,9),true,(129597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[177, 19, 213, 52, 11, 44, 187],⟨areaIndex (3,4,7),true,(330611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[178, 20, 214, 53, 220, 29, 186],⟨areaIndex (3,7,8),true,(102729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[179, 21, 215, 54, 25, 41, 186],⟨areaIndex (4,7,8),true,(24079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[179, 4, 24, 225, 221, 39, 10],⟨areaIndex (4,5,7),true,(75517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[179, 4, 217, 226, 28, 202, 30],⟨areaIndex (3,5,7),true,(169833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[180, 5, 218, 227, 60, 40, 19],⟨areaIndex (5,7,8),true,(35607/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[173, 5, 212, 37, 233, 30, 224],⟨areaIndex (0,5,7),true,(95501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[174, 195, 46, 35, 188, 187],⟨areaIndex (0,1,8),false,(361671/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[175, 196, 47, 36, 235, 32, 226],⟨areaIndex (0,5,8),true,(20239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[117, 3, 210, 212, 188, 120],⟨areaIndex (0,5,7),false,(140753/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[118, 4, 211, 213, 42, 208, 37],⟨areaIndex (2,3,7),true,(150871/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(150871/1000000)⟩, ⟨areaIndex (0,5,7),false,(140753/250000)⟩, ⟨areaIndex (0,5,8),true,(20239/200000)⟩,
   ⟨areaIndex (0,1,8),false,(361671/500000)⟩, ⟨areaIndex (0,5,7),true,(95501/1000000)⟩, ⟨areaIndex (5,7,8),true,(35607/250000)⟩,
   ⟨areaIndex (3,5,7),true,(169833/1000000)⟩, ⟨areaIndex (4,5,7),true,(75517/500000)⟩, ⟨areaIndex (4,7,8),true,(24079/200000)⟩,
   ⟨areaIndex (3,7,8),true,(102729/1000000)⟩, ⟨areaIndex (3,4,7),true,(330611/1000000)⟩, ⟨areaIndex (2,7,9),true,(129597/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 6, 204, 0, 240, 24, 238],⟨areaIndex (0,1,7),true,(67417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 8, 205, 207, 209, 199, 38],⟨areaIndex (3,7,9),true,(8359/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[61, 7, 59, 206, 17, 199],⟨areaIndex (3,5,7),false,(56277/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[173, 36, 200, 202, 35, 32, 7],⟨areaIndex (0,7,8),true,(111867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[174, 37, 201, 203, 182, 40],⟨areaIndex (1,4,8),false,(294929/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[175, 38, 202, 204, 45, 33, 25],⟨areaIndex (1,8,9),true,(3289/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[176, 39, 203, 205, 25, 215],⟨areaIndex (2,3,8),true,(28653/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[177, 40, 204, 206, 22, 21],⟨areaIndex (2,5,8),false,(586119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[178, 41, 205, 207, 216, 64, 53],⟨areaIndex (2,8,9),true,(14313/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[179, 42, 206, 208, 7, 36, 203],⟨areaIndex (7,8,9),true,(58531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[179, 205, 206, 209, 10, 216, 21],⟨areaIndex (2,7,8),true,(105659/1000000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [56, 25] ⟨areaIndex (2,4,9),true,(194647/1000000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(194647/1000000)⟩, ⟨areaIndex (2,7,8),true,(105659/1000000)⟩, ⟨areaIndex (7,8,9),true,(58531/500000)⟩,
   ⟨areaIndex (2,8,9),true,(14313/100000)⟩, ⟨areaIndex (2,5,8),false,(586119/1000000)⟩, ⟨areaIndex (2,3,8),true,(28653/250000)⟩,
   ⟨areaIndex (1,8,9),true,(3289/15625)⟩, ⟨areaIndex (1,4,8),false,(294929/500000)⟩, ⟨areaIndex (0,7,8),true,(111867/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(56277/125000)⟩, ⟨areaIndex (3,7,9),true,(8359/62500)⟩, ⟨areaIndex (0,1,7),true,(67417/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[224, 21],⟨areaIndex (1,3,4),true,(702579/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 9, 225],⟨areaIndex (0,1,8),true,(339701/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 238, 44],⟨areaIndex (0,1,9),true,(8233/25000)⟩⟩, .regular ⟨.polynomial 43,[248, 47, 15],⟨areaIndex (0,2,3),true,(1188/3125)⟩⟩,
   .regular ⟨.polynomial 29,[249, 240, 27],⟨areaIndex (0,2,9),true,(315597/1000000)⟩⟩, .regular ⟨.polynomial 31,[234, 229, 25],⟨areaIndex (1,4,8),true,(61279/200000)⟩⟩,
   .regular ⟨.polynomial 32,[232, 230, 23],⟨areaIndex (1,5,8),true,(82107/250000)⟩⟩, .regular ⟨.polynomial 33,[12, 45, 218],⟨areaIndex (2,3,4),true,(304113/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[226, 224, 27],⟨areaIndex (2,4,5),true,(168517/500000)⟩⟩, .regular ⟨.polynomial 35,[225, 10, 26],⟨areaIndex (2,5,8),true,(341087/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[226, 33, 216],⟨areaIndex (2,5,9),true,(315597/1000000)⟩⟩, .regular ⟨.polynomial 50,[261, 54, 8, 252, 214],⟨areaIndex (0,5,9),true,(97019/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(97019/1000000)⟩, ⟨areaIndex (2,5,9),true,(315597/1000000)⟩, ⟨areaIndex (2,5,8),true,(341087/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(168517/500000)⟩, ⟨areaIndex (2,3,4),true,(304113/1000000)⟩, ⟨areaIndex (1,5,8),true,(82107/250000)⟩,
   ⟨areaIndex (1,4,8),true,(61279/200000)⟩, ⟨areaIndex (0,2,9),true,(315597/1000000)⟩, ⟨areaIndex (0,2,3),true,(1188/3125)⟩,
   ⟨areaIndex (0,1,9),true,(8233/25000)⟩, ⟨areaIndex (0,1,8),true,(339701/1000000)⟩, ⟨areaIndex (1,3,4),true,(702579/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 2,[247, 64, 245, 11, 198],⟨areaIndex (1,2,3),true,(7363/62500)⟩⟩, .regular ⟨.polynomial 37,[12, 237, 64, 242, 20],⟨areaIndex (1,3,7),true,(69427/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 224, 48, 234, 39],⟨areaIndex (0,3,9),true,(100677/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 225, 14, 235, 40],⟨areaIndex (1,3,9),true,(147143/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 225, 237, 227, 198],⟨areaIndex (2,3,8),true,(114663/1000000)⟩⟩, .regular ⟨.polynomial 7,[238, 227, 237, 47, 42],⟨areaIndex (3,5,9),true,(216053/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 48, 259, 17, 215],⟨areaIndex (1,4,5),true,(127099/1000000)⟩⟩, .regular ⟨.polynomial 9,[269, 49, 260, 250, 206],⟨areaIndex (0,3,5),true,(117989/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 231, 262, 14, 53],⟨areaIndex (0,4,8),true,(30251/250000)⟩⟩, .regular ⟨.polynomial 11,[15, 230, 14, 232, 54],⟨areaIndex (4,5,8),true,(118893/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 258, 232, 33, 6, 63, 208],⟨areaIndex (0,3,7),true,(34833/250000)⟩⟩, .regular ⟨.polynomial 45,[15, 11, 53, 18, 14, 8, 50],⟨areaIndex (0,4,9),true,(276601/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(276601/1000000)⟩, ⟨areaIndex (0,3,7),true,(34833/250000)⟩, ⟨areaIndex (4,5,8),true,(118893/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(30251/250000)⟩, ⟨areaIndex (0,3,5),true,(117989/1000000)⟩, ⟨areaIndex (1,4,5),true,(127099/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(216053/1000000)⟩, ⟨areaIndex (2,3,8),true,(114663/1000000)⟩, ⟨areaIndex (1,3,9),true,(147143/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(100677/500000)⟩, ⟨areaIndex (1,3,7),true,(69427/500000)⟩, ⟨areaIndex (1,2,3),true,(7363/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[58, 240, 46, 270, 1, 15, 51],⟨areaIndex (0,4,7),true,(38013/250000)⟩⟩, .regular ⟨.polynomial 46,[24, 14, 235, 53, 9, 16, 52],⟨areaIndex (1,4,9),true,(434761/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[250, 15, 28, 54, 32, 242, 30],⟨areaIndex (1,7,9),true,(106277/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 245, 16, 49, 247, 46, 54],⟨areaIndex (4,7,9),true,(198581/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[249, 235, 17, 239, 248, 6, 208],⟨areaIndex (2,4,8),true,(1518/15625)⟩⟩, .regular ⟨.polynomial 41,[239, 19, 29, 238, 249, 7, 54],⟨areaIndex (5,8,9),true,(186269/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[41, 7, 16],⟨areaIndex (0,1,3),true,(20651/50000)⟩⟩, .regular ⟨.polynomial 19,[273, 10, 242],⟨areaIndex (0,3,4),true,(76751/250000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 45, 41],⟨areaIndex (0,3,5),false,(109237/125000)⟩⟩, .regular ⟨.polynomial 20,[223, 27, 244],⟨areaIndex (1,3,8),false,(49491/100000)⟩⟩,
   .regular ⟨.polynomial 48,[260, 7, 240],⟨areaIndex (1,5,9),true,(292277/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 6, 246],⟨areaIndex (2,3,4),true,(60963/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(60963/200000)⟩, ⟨areaIndex (1,5,9),true,(292277/1000000)⟩, ⟨areaIndex (1,3,8),false,(49491/100000)⟩,
   ⟨areaIndex (0,3,5),false,(109237/125000)⟩, ⟨areaIndex (0,3,4),true,(76751/250000)⟩, ⟨areaIndex (0,1,3),true,(20651/50000)⟩,
   ⟨areaIndex (5,8,9),true,(186269/1000000)⟩, ⟨areaIndex (2,4,8),true,(1518/15625)⟩, ⟨areaIndex (4,7,9),true,(198581/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(106277/1000000)⟩, ⟨areaIndex (1,4,9),true,(434761/1000000)⟩, ⟨areaIndex (0,4,7),true,(38013/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[247, 245, 14],⟨areaIndex (3,4,5),true,(304893/1000000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 44] ⟨areaIndex (0,1,4),true,(14383/100000)⟩,
   .regular ⟨.polynomial 42,[25],⟨areaIndex (1,2,5),true,(7363/62500)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(695107/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(139037/200000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(331483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 266, 50, 53, 37, 275, 45],⟨areaIndex (2,7,9),true,(130963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[243, 16, 279, 54, 11, 42, 253],⟨areaIndex (3,4,7),true,(331079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[244, 17, 280, 55, 23, 38, 251],⟨areaIndex (4,7,8),true,(30263/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[244, 57, 22, 290, 286, 36, 8],⟨areaIndex (4,5,7),true,(15277/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[244, 3, 282, 291, 26, 267, 28],⟨areaIndex (3,5,7),true,(8553/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[245, 4, 283, 292, 61, 37, 17],⟨areaIndex (5,7,8),true,(72371/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(72371/500000)⟩, ⟨areaIndex (3,5,7),true,(8553/50000)⟩, ⟨areaIndex (4,5,7),true,(15277/100000)⟩,
   ⟨areaIndex (4,7,8),true,(30263/250000)⟩, ⟨areaIndex (3,4,7),true,(331079/1000000)⟩, ⟨areaIndex (2,7,9),true,(130963/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(331483/500000)⟩, ⟨areaIndex (2,4,5),false,(139037/200000)⟩, ⟨areaIndex (2,3,5),false,(695107/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(7363/62500)⟩, ⟨areaIndex (0,1,4),true,(14383/100000)⟩, ⟨areaIndex (3,4,5),true,(304893/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[238, 4, 277, 34, 298, 28, 289],⟨areaIndex (0,5,7),true,(47799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[239, 260, 43, 100, 299, 29, 290],⟨areaIndex (0,5,8),true,(101561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[181, 2, 274, 276, 37, 271, 33],⟨areaIndex (2,3,7),true,(30377/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 267, 0, 303, 20, 301],⟨areaIndex (0,1,7),true,(16977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 268, 270, 272, 262, 34],⟨areaIndex (3,7,9),true,(16793/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[235, 31, 262, 264, 20, 247],⟨areaIndex (0,5,8),false,(84371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[236, 32, 263, 265, 31, 29, 5],⟨areaIndex (0,7,8),true,(11349/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[237, 33, 264, 266, 245, 36],⟨areaIndex (1,4,8),false,(294627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[238, 34, 265, 267, 40, 30, 21],⟨areaIndex (1,8,9),true,(216053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[239, 35, 266, 268, 21, 278],⟨areaIndex (2,3,8),true,(57387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[240, 36, 267, 269, 18, 17],⟨areaIndex (2,5,8),false,(58447/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[241, 37, 268, 270, 279, 59, 48],⟨areaIndex (2,8,9),true,(144631/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(144631/1000000)⟩, ⟨areaIndex (2,5,8),false,(58447/100000)⟩, ⟨areaIndex (2,3,8),true,(57387/500000)⟩,
   ⟨areaIndex (1,8,9),true,(216053/1000000)⟩, ⟨areaIndex (1,4,8),false,(294627/500000)⟩, ⟨areaIndex (0,7,8),true,(11349/100000)⟩,
   ⟨areaIndex (0,5,8),false,(84371/125000)⟩, ⟨areaIndex (3,7,9),true,(16793/125000)⟩, ⟨areaIndex (0,1,7),true,(16977/125000)⟩,
   ⟨areaIndex (2,3,7),true,(30377/200000)⟩, ⟨areaIndex (0,5,8),true,(101561/1000000)⟩, ⟨areaIndex (0,5,7),true,(47799/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[242, 38, 269, 271, 7, 32, 266],⟨areaIndex (7,8,9),true,(29557/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[242, 268, 269, 272, 10, 279, 18],⟨areaIndex (2,7,8),true,(52989/500000)⟩⟩,
   .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [51, 21] ⟨areaIndex (2,4,9),true,(196977/1000000)⟩, .regular ⟨.polynomial 53,[11, 40, 49],⟨areaIndex (0,1,3),true,(207001/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 9, 288],⟨areaIndex (0,1,8),true,(171153/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 301, 38],⟨areaIndex (0,1,9),true,(335093/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[311, 43, 15],⟨areaIndex (0,2,3),true,(384217/1000000)⟩⟩, .regular ⟨.polynomial 29,[312, 303, 24],⟨areaIndex (0,2,9),true,(316963/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[297, 292, 23],⟨areaIndex (1,4,8),true,(76763/250000)⟩⟩, .regular ⟨.polynomial 32,[295, 293, 21],⟨areaIndex (1,5,8),true,(165371/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 41, 281],⟨areaIndex (2,3,4),true,(152463/500000)⟩⟩, .regular ⟨.polynomial 34,[289, 287, 25],⟨areaIndex (2,4,5),true,(33877/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(33877/100000)⟩, ⟨areaIndex (2,3,4),true,(152463/500000)⟩, ⟨areaIndex (1,5,8),true,(165371/500000)⟩,
   ⟨areaIndex (1,4,8),true,(76763/250000)⟩, ⟨areaIndex (0,2,9),true,(316963/1000000)⟩, ⟨areaIndex (0,2,3),true,(384217/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(335093/1000000)⟩, ⟨areaIndex (0,1,8),true,(171153/500000)⟩, ⟨areaIndex (0,1,3),true,(207001/500000)⟩,
   ⟨areaIndex (2,4,9),true,(196977/1000000)⟩, ⟨areaIndex (2,7,8),true,(52989/500000)⟩, ⟨areaIndex (7,8,9),true,(29557/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[288, 10, 24],⟨areaIndex (2,5,8),true,(8593/25000)⟩⟩, .regular ⟨.polynomial 36,[289, 30, 279],⟨areaIndex (2,5,9),true,(316963/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 315, 324, 42, 277],⟨areaIndex (0,3,5),true,(5919/50000)⟩⟩, .regular ⟨.polynomial 50,[325, 51, 9, 316, 278],⟨areaIndex (0,5,9),true,(6277/62500)⟩⟩,
   .regular ⟨.polynomial 2,[311, 60, 309, 75, 262],⟨areaIndex (1,2,3),true,(59483/500000)⟩⟩, .regular ⟨.polynomial 37,[76, 301, 128, 306, 21],⟨areaIndex (1,3,7),true,(34749/250000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 288, 46, 298, 36],⟨areaIndex (0,3,9),true,(102379/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 289, 78, 299, 37],⟨areaIndex (1,3,9),true,(74311/500000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 289, 301, 291, 262],⟨areaIndex (2,3,8),true,(14349/125000)⟩⟩, .regular ⟨.polynomial 7,[302, 291, 301, 44, 39],⟨areaIndex (3,5,9),true,(217823/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 45, 323, 81, 279],⟨areaIndex (1,4,5),true,(128637/1000000)⟩⟩, .regular ⟨.polynomial 10,[18, 294, 325, 14, 49],⟨areaIndex (0,4,8),true,(61011/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(61011/500000)⟩, ⟨areaIndex (1,4,5),true,(128637/1000000)⟩, ⟨areaIndex (3,5,9),true,(217823/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(14349/125000)⟩, ⟨areaIndex (1,3,9),true,(74311/500000)⟩, ⟨areaIndex (0,3,9),true,(102379/500000)⟩,
   ⟨areaIndex (1,3,7),true,(34749/250000)⟩, ⟨areaIndex (1,2,3),true,(59483/500000)⟩, ⟨areaIndex (0,5,9),true,(6277/62500)⟩,
   ⟨areaIndex (0,3,5),true,(5919/50000)⟩, ⟨areaIndex (2,5,9),true,(316963/1000000)⟩, ⟨areaIndex (2,5,8),true,(8593/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 11,[15, 293, 14, 295, 50],⟨areaIndex (4,5,8),true,(119849/1000000)⟩⟩, .regular ⟨.polynomial 13,[84, 321, 295, 33, 5, 60, 271],⟨areaIndex (0,3,7),true,(70351/500000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 10, 49, 18, 14, 7, 46],⟨areaIndex (0,4,9),true,(282877/1000000)⟩⟩, .regular ⟨.polynomial 39,[55, 303, 43, 333, 1, 15, 47],⟨areaIndex (0,4,7),true,(153943/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[87, 14, 298, 49, 8, 16, 48],⟨areaIndex (1,4,9),true,(55011/125000)⟩⟩, .regular ⟨.polynomial 51,[313, 15, 28, 50, 32, 305, 30],⟨areaIndex (1,7,9),true,(108643/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 308, 16, 46, 310, 44, 50],⟨areaIndex (4,7,9),true,(200551/1000000)⟩⟩, .regular ⟨.polynomial 40,[312, 298, 17, 302, 311, 6, 271],⟨areaIndex (2,4,8),true,(97417/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[302, 19, 29, 301, 312, 7, 50],⟨areaIndex (5,8,9),true,(189093/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 7, 15],⟨areaIndex (0,1,3),true,(207757/500000)⟩⟩,
   .regular ⟨.polynomial 19,[336, 10, 305],⟨areaIndex (0,3,4),true,(154011/500000)⟩⟩, .regular ⟨.polynomial 20,[285, 26, 306],⟨areaIndex (1,3,8),false,(494253/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(494253/1000000)⟩, ⟨areaIndex (0,3,4),true,(154011/500000)⟩, ⟨areaIndex (0,1,3),true,(207757/500000)⟩,
   ⟨areaIndex (5,8,9),true,(189093/1000000)⟩, ⟨areaIndex (2,4,8),true,(97417/1000000)⟩, ⟨areaIndex (4,7,9),true,(200551/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(108643/1000000)⟩, ⟨areaIndex (1,4,9),true,(55011/125000)⟩, ⟨areaIndex (0,4,7),true,(153943/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(282877/1000000)⟩, ⟨areaIndex (0,3,7),true,(70351/500000)⟩, ⟨areaIndex (4,5,8),true,(119849/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[322, 6, 302],⟨areaIndex (1,5,9),true,(294643/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 5, 308],⟨areaIndex (2,3,4),true,(305209/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[309, 307, 13],⟨areaIndex (3,4,5),true,(305849/1000000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [34, 43] ⟨areaIndex (0,1,4),true,(29027/200000)⟩,
   .regular ⟨.polynomial 42,[23],⟨areaIndex (1,2,5),true,(59483/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(694151/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(694791/1000000)⟩⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (2,3,4),false,(66123/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[119, 328, 49, 52, 36, 337, 44],⟨areaIndex (2,7,9),true,(131489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[305, 15, 341, 53, 10, 104, 315],⟨areaIndex (3,4,7),true,(10353/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[306, 16, 342, 54, 22, 37, 313],⟨areaIndex (4,7,8),true,(1896/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[306, 56, 21, 352, 348, 35, 8],⟨areaIndex (4,5,7),true,(153513/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(153513/1000000)⟩, ⟨areaIndex (4,7,8),true,(1896/15625)⟩, ⟨areaIndex (3,4,7),true,(10353/31250)⟩,
   ⟨areaIndex (2,7,9),true,(131489/1000000)⟩, ⟨areaIndex (2,3,4),false,(66123/100000)⟩, ⟨areaIndex (2,4,5),false,(694791/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(694151/1000000)⟩, ⟨areaIndex (1,2,5),true,(59483/500000)⟩, ⟨areaIndex (0,1,4),true,(29027/200000)⟩,
   ⟨areaIndex (3,4,5),true,(305849/1000000)⟩, ⟨areaIndex (2,3,4),true,(305209/1000000)⟩, ⟨areaIndex (1,5,9),true,(294643/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[306, 3, 344, 353, 33, 329, 26],⟨areaIndex (3,5,7),true,(2681/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[307, 4, 345, 354, 59, 36, 16],⟨areaIndex (5,7,8),true,(145741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[300, 4, 339, 32, 360, 35, 351],⟨areaIndex (0,5,7),true,(95639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[301, 322, 42, 162, 361, 36, 352],⟨areaIndex (0,5,8),true,(50857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[243, 2, 336, 338, 314, 58],⟨areaIndex (0,5,7),false,(69913/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[244, 3, 337, 339, 36, 334, 32],⟨areaIndex (2,3,7),true,(152199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 5, 330, 0, 366, 20, 364],⟨areaIndex (0,1,7),true,(136209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 7, 331, 333, 335, 325, 33],⟨areaIndex (3,7,9),true,(33651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[57, 6, 54, 332, 14, 325],⟨areaIndex (3,5,7),false,(88607/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[299, 32, 326, 328, 31, 29, 6],⟨areaIndex (0,7,8),true,(11417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[300, 33, 327, 329, 308, 35],⟨areaIndex (1,4,8),false,(589009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[301, 34, 328, 330, 39, 30, 22],⟨areaIndex (1,8,9),true,(109143/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(109143/500000)⟩, ⟨areaIndex (1,4,8),false,(589009/1000000)⟩, ⟨areaIndex (0,7,8),true,(11417/100000)⟩,
   ⟨areaIndex (3,5,7),false,(88607/200000)⟩, ⟨areaIndex (3,7,9),true,(33651/250000)⟩, ⟨areaIndex (0,1,7),true,(136209/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(152199/1000000)⟩, ⟨areaIndex (0,5,7),false,(69913/125000)⟩, ⟨areaIndex (0,5,8),true,(50857/500000)⟩,
   ⟨areaIndex (0,5,7),true,(95639/1000000)⟩, ⟨areaIndex (5,7,8),true,(145741/1000000)⟩, ⟨areaIndex (3,5,7),true,(2681/15625)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[302, 35, 329, 331, 22, 341],⟨areaIndex (2,3,8),true,(114837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[303, 36, 330, 332, 19, 18],⟨areaIndex (2,5,8),false,(73003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[304, 37, 331, 333, 342, 59, 48],⟨areaIndex (2,8,9),true,(7261/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[305, 38, 332, 334, 7, 32, 329],⟨areaIndex (7,8,9),true,(118663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[305, 331, 332, 335, 10, 342, 19],⟨areaIndex (2,7,8),true,(10609/100000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [51, 22] ⟨areaIndex (2,4,9),true,(197897/1000000)⟩,
   .regular ⟨.polynomial 53,[11, 40, 48],⟨areaIndex (0,1,3),true,(415907/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 9, 351],⟨areaIndex (0,1,8),true,(343379/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 364, 38],⟨areaIndex (0,1,9),true,(84463/250000)⟩⟩, .regular ⟨.polynomial 43,[374, 43, 15],⟨areaIndex (0,2,3),true,(385901/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[375, 366, 25],⟨areaIndex (0,2,9),true,(317489/1000000)⟩⟩, .regular ⟨.polynomial 31,[360, 355, 24],⟨areaIndex (1,4,8),true,(19209/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(19209/62500)⟩, ⟨areaIndex (0,2,9),true,(317489/1000000)⟩, ⟨areaIndex (0,2,3),true,(385901/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(84463/250000)⟩, ⟨areaIndex (0,1,8),true,(343379/1000000)⟩, ⟨areaIndex (0,1,3),true,(415907/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(197897/1000000)⟩, ⟨areaIndex (2,7,8),true,(10609/100000)⟩, ⟨areaIndex (7,8,9),true,(118663/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(7261/50000)⟩, ⟨areaIndex (2,5,8),false,(73003/125000)⟩, ⟨areaIndex (2,3,8),true,(114837/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[358, 356, 22],⟨areaIndex (1,5,8),true,(331741/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 41, 344],⟨areaIndex (2,3,4),true,(152627/500000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 350, 25],⟨areaIndex (2,3,5),true,(416783/1000000)⟩⟩, .regular ⟨.polynomial 34,[353, 351, 27],⟨areaIndex (2,4,5),true,(339513/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[352, 11, 26],⟨areaIndex (2,5,8),true,(344831/1000000)⟩⟩, .regular ⟨.polynomial 36,[353, 32, 343],⟨areaIndex (2,5,9),true,(317489/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 379, 388, 43, 341],⟨areaIndex (0,3,5),true,(5943/50000)⟩⟩, .regular ⟨.polynomial 50,[389, 52, 10, 380, 342],⟨areaIndex (0,5,9),true,(25479/250000)⟩⟩,
   .regular ⟨.polynomial 2,[375, 60, 373, 139, 326],⟨areaIndex (1,2,3),true,(29857/250000)⟩⟩, .regular ⟨.polynomial 37,[140, 365, 192, 370, 22],⟨areaIndex (1,3,7),true,(69527/500000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 352, 47, 362, 38],⟨areaIndex (0,3,9),true,(206149/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 353, 142, 363, 39],⟨areaIndex (1,3,9),true,(149207/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(149207/1000000)⟩, ⟨areaIndex (0,3,9),true,(206149/1000000)⟩, ⟨areaIndex (1,3,7),true,(69527/500000)⟩,
   ⟨areaIndex (1,2,3),true,(29857/250000)⟩, ⟨areaIndex (0,5,9),true,(25479/250000)⟩, ⟨areaIndex (0,3,5),true,(5943/50000)⟩,
   ⟨areaIndex (2,5,9),true,(317489/1000000)⟩, ⟨areaIndex (2,5,8),true,(344831/1000000)⟩, ⟨areaIndex (2,4,5),true,(339513/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(416783/1000000)⟩, ⟨areaIndex (2,3,4),true,(152627/500000)⟩, ⟨areaIndex (1,5,8),true,(331741/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[10, 353, 9, 355, 326],⟨areaIndex (2,3,8),true,(4599/40000)⟩⟩, .regular ⟨.polynomial 7,[10, 355, 365, 46, 41],⟨areaIndex (3,5,9),true,(109437/500000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 47, 387, 145, 343],⟨areaIndex (1,4,5),true,(129269/1000000)⟩⟩, .regular ⟨.polynomial 10,[19, 358, 389, 15, 51],⟨areaIndex (0,4,8),true,(122441/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 357, 15, 359, 52],⟨areaIndex (4,5,8),true,(120251/1000000)⟩⟩, .regular ⟨.polynomial 13,[148, 385, 359, 34, 5, 61, 335],⟨areaIndex (0,3,7),true,(141239/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 10, 51, 19, 14, 7, 48],⟨areaIndex (0,4,9),true,(142767/500000)⟩⟩, .regular ⟨.polynomial 39,[56, 367, 45, 397, 1, 15, 49],⟨areaIndex (0,4,7),true,(77367/500000)⟩⟩,
   .regular ⟨.polynomial 46,[151, 14, 362, 51, 8, 16, 50],⟨areaIndex (1,4,9),true,(442137/1000000)⟩⟩, .regular ⟨.polynomial 51,[377, 15, 29, 52, 33, 369, 31],⟨areaIndex (1,7,9),true,(6843/62500)⟩⟩,
   .regular ⟨.polynomial 47,[8, 372, 16, 48, 374, 46, 52],⟨areaIndex (4,7,9),true,(100709/500000)⟩⟩, .regular ⟨.polynomial 40,[20, 362, 17, 366, 375, 6, 335],⟨areaIndex (2,4,8),true,(6101/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(6101/62500)⟩, ⟨areaIndex (4,7,9),true,(100709/500000)⟩, ⟨areaIndex (1,7,9),true,(6843/62500)⟩,
   ⟨areaIndex (1,4,9),true,(442137/1000000)⟩, ⟨areaIndex (0,4,7),true,(77367/500000)⟩, ⟨areaIndex (0,4,9),true,(142767/500000)⟩,
   ⟨areaIndex (0,3,7),true,(141239/1000000)⟩, ⟨areaIndex (4,5,8),true,(120251/1000000)⟩, ⟨areaIndex (0,4,8),true,(122441/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(129269/1000000)⟩, ⟨areaIndex (3,5,9),true,(109437/500000)⟩, ⟨areaIndex (2,3,8),true,(4599/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[366, 19, 30, 365, 376, 7, 52],⟨areaIndex (5,8,9),true,(47561/250000)⟩⟩, .regular ⟨.polynomial 17,[42, 7, 15],⟨areaIndex (0,1,3),true,(208251/500000)⟩⟩,
   .regular ⟨.polynomial 19,[400, 10, 369],⟨areaIndex (0,3,4),true,(308441/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 46, 42],⟨areaIndex (0,3,5),false,(8611/10000)⟩⟩,
   .regular ⟨.polynomial 20,[350, 28, 371],⟨areaIndex (1,3,8),false,(493961/1000000)⟩⟩, .regular ⟨.polynomial 48,[387, 7, 367],⟨areaIndex (1,5,9),true,(4617/15625)⟩⟩,
   .regular ⟨.polynomial 21,[17, 6, 373],⟨areaIndex (2,3,4),true,(305591/1000000)⟩⟩, .regular ⟨.polynomial 22,[374, 372, 14],⟨areaIndex (3,4,5),true,(306251/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 45] ⟨areaIndex (0,1,4),true,(18209/125000)⟩, .regular ⟨.polynomial 42,[24],⟨areaIndex (1,2,5),true,(29857/250000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(693749/1000000)⟩⟩, .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(583217/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(583217/1000000)⟩, ⟨areaIndex (2,3,5),false,(693749/1000000)⟩, ⟨areaIndex (1,2,5),true,(29857/250000)⟩,
   ⟨areaIndex (0,1,4),true,(18209/125000)⟩, ⟨areaIndex (3,4,5),true,(306251/1000000)⟩, ⟨areaIndex (2,3,4),true,(305591/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(4617/15625)⟩, ⟨areaIndex (1,3,8),false,(493961/1000000)⟩, ⟨areaIndex (0,3,5),false,(8611/10000)⟩,
   ⟨areaIndex (0,3,4),true,(308441/1000000)⟩, ⟨areaIndex (0,1,3),true,(208251/500000)⟩, ⟨areaIndex (5,8,9),true,(47561/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(694409/1000000)⟩⟩, .regular ⟨.polynomial 25,[33],⟨areaIndex (2,3,4),false,(660487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[185, 394, 52, 55, 39, 403, 47],⟨areaIndex (2,7,9),true,(26339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[371, 17, 407, 56, 12, 170, 381],⟨areaIndex (3,4,7),true,(331383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[372, 18, 408, 57, 24, 40, 379],⟨areaIndex (4,7,8),true,(15183/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[372, 59, 23, 418, 414, 37, 9],⟨areaIndex (4,5,7),true,(76909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[372, 3, 410, 419, 35, 39, 28],⟨areaIndex (3,5,7),true,(34437/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[373, 4, 411, 420, 63, 38, 18],⟨areaIndex (5,7,8),true,(36539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[366, 4, 405, 34, 426, 37, 417],⟨areaIndex (0,5,7),true,(95689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[367, 388, 45, 228, 427, 38, 418],⟨areaIndex (0,5,8),true,(101887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[309, 2, 402, 404, 37, 43, 33],⟨areaIndex (2,3,7),true,(30503/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 4, 395, 0, 431, 21, 429],⟨areaIndex (0,1,7),true,(68183/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(68183/500000)⟩, ⟨areaIndex (2,3,7),true,(30503/200000)⟩, ⟨areaIndex (0,5,8),true,(101887/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95689/1000000)⟩, ⟨areaIndex (5,7,8),true,(36539/250000)⟩, ⟨areaIndex (3,5,7),true,(34437/200000)⟩,
   ⟨areaIndex (4,5,7),true,(76909/500000)⟩, ⟨areaIndex (4,7,8),true,(15183/125000)⟩, ⟨areaIndex (3,4,7),true,(331383/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(26339/200000)⟩, ⟨areaIndex (2,3,4),false,(660487/1000000)⟩, ⟨areaIndex (2,4,5),false,(694409/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 396, 398, 400, 390, 34],⟨areaIndex (3,7,9),true,(8423/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[13, 32, 390, 392, 21, 375],⟨areaIndex (0,5,8),false,(332987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 33, 391, 393, 32, 30, 5],⟨areaIndex (0,7,8),true,(1789/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[15, 34, 392, 394, 182, 414],⟨areaIndex (1,3,8),true,(178363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[16, 35, 393, 395, 374, 37],⟨areaIndex (1,4,8),false,(1839/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[17, 36, 394, 396, 374, 372],⟨areaIndex (1,5,8),false,(764707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[18, 37, 395, 397, 42, 33, 24],⟨areaIndex (1,8,9),true,(219243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[19, 38, 396, 398, 24, 52],⟨areaIndex (2,3,8),true,(11519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[20, 39, 397, 399, 21, 19],⟨areaIndex (2,5,8),false,(583543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[21, 40, 398, 400, 409, 63, 51],⟨areaIndex (2,8,9),true,(36381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[22, 41, 399, 401, 9, 35, 396],⟨areaIndex (7,8,9),true,(1189/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[372, 398, 399, 402, 12, 409, 20],⟨areaIndex (2,7,8),true,(1327/12500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1327/12500)⟩, ⟨areaIndex (7,8,9),true,(1189/10000)⟩, ⟨areaIndex (2,8,9),true,(36381/250000)⟩,
   ⟨areaIndex (2,5,8),false,(583543/1000000)⟩, ⟨areaIndex (2,3,8),true,(11519/100000)⟩, ⟨areaIndex (1,8,9),true,(219243/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(764707/1000000)⟩, ⟨areaIndex (1,4,8),false,(1839/3125)⟩, ⟨areaIndex (1,3,8),true,(178363/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1789/15625)⟩, ⟨areaIndex (0,5,8),false,(332987/500000)⟩, ⟨areaIndex (3,7,9),true,(8423/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [54, 23] ⟨areaIndex (2,4,9),true,(198291/1000000)⟩, .regular ⟨.polynomial 53,[13, 43, 51],⟨areaIndex (0,1,3),true,(416659/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 11, 418],⟨areaIndex (0,1,8),true,(171931/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 431, 41],⟨areaIndex (0,1,9),true,(169427/500000)⟩⟩,
   .regular ⟨.polynomial 43,[441, 46, 17],⟨areaIndex (0,2,3),true,(193377/500000)⟩⟩, .regular ⟨.polynomial 29,[442, 433, 26],⟨areaIndex (0,2,9),true,(63539/200000)⟩⟩,
   .regular ⟨.polynomial 31,[427, 422, 25],⟨areaIndex (1,4,8),true,(38433/125000)⟩⟩, .regular ⟨.polynomial 32,[425, 423, 23],⟨areaIndex (1,5,8),true,(83039/250000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 44, 411],⟨areaIndex (2,3,4),true,(152903/500000)⟩⟩, .regular ⟨.polynomial 55,[22, 417, 26],⟨areaIndex (2,3,5),true,(4177/10000)⟩⟩,
   .regular ⟨.polynomial 34,[420, 418, 28],⟨areaIndex (2,4,5),true,(169909/500000)⟩⟩, .regular ⟨.polynomial 35,[419, 11, 27],⟨areaIndex (2,5,8),true,(86329/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(86329/250000)⟩, ⟨areaIndex (2,4,5),true,(169909/500000)⟩, ⟨areaIndex (2,3,5),true,(4177/10000)⟩,
   ⟨areaIndex (2,3,4),true,(152903/500000)⟩, ⟨areaIndex (1,5,8),true,(83039/250000)⟩, ⟨areaIndex (1,4,8),true,(38433/125000)⟩,
   ⟨areaIndex (0,2,9),true,(63539/200000)⟩, ⟨areaIndex (0,2,3),true,(193377/500000)⟩, ⟨areaIndex (0,1,9),true,(169427/500000)⟩,
   ⟨areaIndex (0,1,8),true,(171931/500000)⟩, ⟨areaIndex (0,1,3),true,(416659/1000000)⟩, ⟨areaIndex (2,4,9),true,(198291/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 36,[420, 33, 410],⟨areaIndex (2,5,9),true,(63539/200000)⟩⟩, .regular ⟨.polynomial 54,[11, 446, 455, 46, 408],⟨areaIndex (0,3,5),true,(29763/250000)⟩⟩,
   .regular ⟨.polynomial 50,[456, 55, 10, 447, 409],⟨areaIndex (0,5,9),true,(25629/250000)⟩⟩, .regular ⟨.polynomial 2,[442, 63, 440, 206, 393],⟨areaIndex (1,2,3),true,(11961/100000)⟩⟩,
   .regular ⟨.polynomial 37,[207, 432, 24, 437, 23],⟨areaIndex (1,3,7),true,(139219/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 419, 50, 429, 39],⟨areaIndex (0,3,9),true,(206801/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 420, 209, 430, 40],⟨areaIndex (1,3,9),true,(149451/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 420, 9, 422, 43],⟨areaIndex (2,3,8),true,(11537/100000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 422, 432, 48, 42],⟨areaIndex (3,5,9),true,(54891/250000)⟩⟩, .regular ⟨.polynomial 8,[48, 49, 454, 212, 410],⟨areaIndex (1,4,5),true,(32383/250000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 425, 456, 15, 53],⟨areaIndex (0,4,8),true,(122627/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 424, 15, 426, 54],⟨areaIndex (4,5,8),true,(120423/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(120423/1000000)⟩, ⟨areaIndex (0,4,8),true,(122627/1000000)⟩, ⟨areaIndex (1,4,5),true,(32383/250000)⟩,
   ⟨areaIndex (3,5,9),true,(54891/250000)⟩, ⟨areaIndex (2,3,8),true,(11537/100000)⟩, ⟨areaIndex (1,3,9),true,(149451/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(206801/1000000)⟩, ⟨areaIndex (1,3,7),true,(139219/1000000)⟩, ⟨areaIndex (1,2,3),true,(11961/100000)⟩,
   ⟨areaIndex (0,5,9),true,(25629/250000)⟩, ⟨areaIndex (0,3,5),true,(29763/250000)⟩, ⟨areaIndex (2,5,9),true,(63539/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 13,[215, 452, 426, 36, 5, 64, 402],⟨areaIndex (0,3,7),true,(141463/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 10, 53, 19, 14, 7, 50],⟨areaIndex (0,4,9),true,(28673/100000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 434, 46, 464, 1, 15, 51],⟨areaIndex (0,4,7),true,(155063/1000000)⟩⟩, .regular ⟨.polynomial 46,[218, 14, 429, 53, 8, 16, 52],⟨areaIndex (1,4,9),true,(442973/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[444, 15, 29, 54, 33, 436, 31],⟨areaIndex (1,7,9),true,(54953/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 439, 16, 49, 441, 47, 54],⟨areaIndex (4,7,9),true,(100903/500000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 429, 17, 433, 442, 6, 402],⟨areaIndex (2,4,8),true,(24441/250000)⟩⟩, .regular ⟨.polynomial 41,[433, 19, 30, 432, 443, 7, 53],⟨areaIndex (5,8,9),true,(190743/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 7, 15],⟨areaIndex (0,1,3),true,(52131/125000)⟩⟩, .regular ⟨.polynomial 19,[467, 10, 436],⟨areaIndex (0,3,4),true,(308627/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[416, 27, 437],⟨areaIndex (1,3,8),false,(493841/1000000)⟩⟩, .regular ⟨.polynomial 48,[453, 6, 433],⟨areaIndex (1,5,9),true,(147953/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(147953/500000)⟩, ⟨areaIndex (1,3,8),false,(493841/1000000)⟩, ⟨areaIndex (0,3,4),true,(308627/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(52131/125000)⟩, ⟨areaIndex (5,8,9),true,(190743/1000000)⟩, ⟨areaIndex (2,4,8),true,(24441/250000)⟩,
   ⟨areaIndex (4,7,9),true,(100903/500000)⟩, ⟨areaIndex (1,7,9),true,(54953/500000)⟩, ⟨areaIndex (1,4,9),true,(442973/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(155063/1000000)⟩, ⟨areaIndex (0,4,9),true,(28673/100000)⟩, ⟨areaIndex (0,3,7),true,(141463/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[16, 5, 439],⟨areaIndex (2,3,4),true,(153067/500000)⟩⟩, .regular ⟨.polynomial 22,[440, 438, 13],⟨areaIndex (3,4,5),true,(306423/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 45] ⟨areaIndex (0,1,4),true,(29211/200000)⟩, .regular ⟨.polynomial 42,[23],⟨areaIndex (1,2,5),true,(11961/100000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(693577/1000000)⟩⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (3,4,5),false,(5823/10000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(346933/500000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(330091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[251, 460, 53, 56, 38, 469, 46],⟨areaIndex (2,7,9),true,(13179/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[437, 16, 473, 57, 11, 236, 447],⟨areaIndex (3,4,7),true,(331423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[438, 17, 474, 58, 480, 54, 446],⟨areaIndex (3,7,8),true,(51379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[439, 18, 475, 59, 24, 40, 446],⟨areaIndex (4,7,8),true,(60759/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(60759/500000)⟩, ⟨areaIndex (3,7,8),true,(51379/500000)⟩, ⟨areaIndex (3,4,7),true,(331423/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(13179/100000)⟩, ⟨areaIndex (2,3,4),false,(330091/500000)⟩, ⟨areaIndex (2,4,5),false,(346933/500000)⟩,
   ⟨areaIndex (3,4,5),false,(5823/10000)⟩, ⟨areaIndex (2,3,5),false,(693577/1000000)⟩, ⟨areaIndex (1,2,5),true,(11961/100000)⟩,
   ⟨areaIndex (0,1,4),true,(29211/200000)⟩, ⟨areaIndex (3,4,5),true,(306423/1000000)⟩, ⟨areaIndex (2,3,4),true,(153067/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[439, 61, 23, 485, 481, 37, 10],⟨areaIndex (4,5,7),true,(30789/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[439, 4, 477, 486, 35, 39, 28],⟨areaIndex (3,5,7),true,(172541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[440, 5, 478, 487, 64, 38, 18],⟨areaIndex (5,7,8),true,(29283/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[433, 5, 472, 34, 493, 37, 484],⟨areaIndex (0,5,7),true,(95709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[434, 455, 45, 60, 448, 447],⟨areaIndex (0,1,8),false,(144651/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[435, 456, 46, 61, 495, 39, 486],⟨areaIndex (0,5,8),true,(25489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[60, 3, 470, 472, 448, 64],⟨areaIndex (0,5,7),false,(276461/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[61, 4, 471, 473, 39, 45, 35],⟨areaIndex (2,3,7),true,(152949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 6, 464, 0, 500, 23, 498],⟨areaIndex (0,1,7),true,(2729/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 8, 465, 467, 469, 459, 36],⟨areaIndex (3,7,9),true,(134893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[61, 7, 58, 466, 17, 459],⟨areaIndex (3,5,7),false,(221021/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[17, 35, 460, 462, 34, 32, 7],⟨areaIndex (0,7,8),true,(2293/20000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2293/20000)⟩, ⟨areaIndex (3,5,7),false,(221021/500000)⟩, ⟨areaIndex (3,7,9),true,(134893/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2729/20000)⟩, ⟨areaIndex (2,3,7),true,(152949/1000000)⟩, ⟨areaIndex (0,5,7),false,(276461/500000)⟩,
   ⟨areaIndex (0,5,8),true,(25489/250000)⟩, ⟨areaIndex (0,1,8),false,(144651/200000)⟩, ⟨areaIndex (0,5,7),true,(95709/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(29283/200000)⟩, ⟨areaIndex (3,5,7),true,(172541/1000000)⟩, ⟨areaIndex (4,5,7),true,(30789/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[18, 36, 461, 463, 251, 483],⟨areaIndex (1,3,8),true,(44661/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[19, 37, 462, 464, 443, 39],⟨areaIndex (1,4,8),false,(146989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[20, 38, 463, 465, 443, 441],⟨areaIndex (1,5,8),false,(11943/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[21, 39, 464, 466, 44, 35, 27],⟨areaIndex (1,8,9),true,(5493/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[22, 40, 465, 467, 27, 54],⟨areaIndex (2,3,8),true,(28901/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[23, 41, 466, 468, 24, 22],⟨areaIndex (2,5,8),false,(145747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[24, 42, 467, 469, 478, 65, 53],⟨areaIndex (2,8,9),true,(72851/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[25, 43, 468, 470, 9, 37, 465],⟨areaIndex (7,8,9),true,(119041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[441, 467, 468, 471, 12, 478, 23],⟨areaIndex (2,7,8),true,(106231/1000000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [56, 26] ⟨areaIndex (2,4,9),true,(198513/1000000)⟩,
   .regular ⟨.polynomial 27,[486, 23],⟨areaIndex (1,3,4),true,(43913/62500)⟩⟩, .regular ⟨.polynomial 53,[14, 46, 54],⟨areaIndex (0,1,3),true,(104283/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(104283/250000)⟩, ⟨areaIndex (1,3,4),true,(43913/62500)⟩, ⟨areaIndex (2,4,9),true,(198513/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106231/1000000)⟩, ⟨areaIndex (7,8,9),true,(119041/1000000)⟩, ⟨areaIndex (2,8,9),true,(72851/500000)⟩,
   ⟨areaIndex (2,5,8),false,(145747/250000)⟩, ⟨areaIndex (2,3,8),true,(28901/250000)⟩, ⟨areaIndex (1,8,9),true,(5493/25000)⟩,
   ⟨areaIndex (1,5,8),false,(11943/15625)⟩, ⟨areaIndex (1,4,8),false,(146989/250000)⟩, ⟨areaIndex (1,3,8),true,(44661/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 28,[15, 12, 488],⟨areaIndex (0,1,8),true,(3441/10000)⟩⟩, .regular ⟨.polynomial 49,[16, 501, 44],⟨areaIndex (0,1,9),true,(84839/250000)⟩⟩,
   .regular ⟨.polynomial 43,[511, 49, 18],⟨areaIndex (0,2,3),true,(96853/250000)⟩⟩, .regular ⟨.polynomial 29,[512, 503, 30],⟨areaIndex (0,2,9),true,(31779/100000)⟩⟩,
   .regular ⟨.polynomial 31,[497, 492, 28],⟨areaIndex (1,4,8),true,(153759/500000)⟩⟩, .regular ⟨.polynomial 32,[495, 493, 26],⟨areaIndex (1,5,8),true,(66483/200000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 47, 481],⟨areaIndex (2,3,4),true,(4787/15625)⟩⟩, .regular ⟨.polynomial 55,[23, 487, 29],⟨areaIndex (2,3,5),true,(41849/100000)⟩⟩,
   .regular ⟨.polynomial 34,[490, 488, 31],⟨areaIndex (2,4,5),true,(67989/200000)⟩⟩, .regular ⟨.polynomial 35,[489, 12, 30],⟨areaIndex (2,5,8),true,(172823/500000)⟩⟩,
   .regular ⟨.polynomial 36,[490, 37, 480],⟨areaIndex (2,5,9),true,(31779/100000)⟩⟩, .regular ⟨.polynomial 54,[11, 516, 525, 49, 478],⟨areaIndex (0,3,5),true,(2979/25000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(2979/25000)⟩, ⟨areaIndex (2,5,9),true,(31779/100000)⟩, ⟨areaIndex (2,5,8),true,(172823/500000)⟩,
   ⟨areaIndex (2,4,5),true,(67989/200000)⟩, ⟨areaIndex (2,3,5),true,(41849/100000)⟩, ⟨areaIndex (2,3,4),true,(4787/15625)⟩,
   ⟨areaIndex (1,5,8),true,(66483/200000)⟩, ⟨areaIndex (1,4,8),true,(153759/500000)⟩, ⟨areaIndex (0,2,9),true,(31779/100000)⟩,
   ⟨areaIndex (0,2,3),true,(96853/250000)⟩, ⟨areaIndex (0,1,9),true,(84839/250000)⟩, ⟨areaIndex (0,1,8),true,(3441/10000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 50,[526, 58, 10, 517, 479],⟨areaIndex (0,5,9),true,(20559/200000)⟩⟩, .regular ⟨.polynomial 2,[512, 66, 510, 14, 463],⟨areaIndex (1,2,3),true,(11969/100000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 502, 25, 507, 24],⟨areaIndex (1,3,7),true,(2178/15625)⟩⟩, .regular ⟨.polynomial 44,[12, 489, 53, 499, 43],⟨areaIndex (0,3,9),true,(259/1250)⟩⟩,
   .regular ⟨.polynomial 4,[2, 490, 17, 500, 44],⟨areaIndex (1,3,9),true,(74779/500000)⟩⟩, .regular ⟨.polynomial 5,[18, 490, 512, 492, 47],⟨areaIndex (1,3,8),true,(22331/125000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 491, 10, 493, 48],⟨areaIndex (2,3,8),true,(14471/125000)⟩⟩, .regular ⟨.polynomial 7,[11, 493, 503, 53, 47],⟨areaIndex (3,5,9),true,(27503/125000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 54, 525, 21, 481],⟨areaIndex (1,4,5),true,(64851/500000)⟩⟩, .regular ⟨.polynomial 10,[20, 496, 527, 16, 58],⟨areaIndex (0,4,8),true,(15339/125000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 495, 16, 497, 59],⟨areaIndex (4,5,8),true,(1883/15625)⟩⟩, .regular ⟨.polynomial 13,[24, 523, 497, 38, 6, 68, 473],⟨areaIndex (0,3,7),true,(28313/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(28313/200000)⟩, ⟨areaIndex (4,5,8),true,(1883/15625)⟩, ⟨areaIndex (0,4,8),true,(15339/125000)⟩,
   ⟨areaIndex (1,4,5),true,(64851/500000)⟩, ⟨areaIndex (3,5,9),true,(27503/125000)⟩, ⟨areaIndex (2,3,8),true,(14471/125000)⟩,
   ⟨areaIndex (1,3,8),true,(22331/125000)⟩, ⟨areaIndex (1,3,9),true,(74779/500000)⟩, ⟨areaIndex (0,3,9),true,(259/1250)⟩,
   ⟨areaIndex (1,3,7),true,(2178/15625)⟩, ⟨areaIndex (1,2,3),true,(11969/100000)⟩, ⟨areaIndex (0,5,9),true,(20559/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 45,[17, 11, 58, 20, 15, 8, 55],⟨areaIndex (0,4,9),true,(143681/500000)⟩⟩, .regular ⟨.polynomial 39,[63, 505, 51, 535, 1, 16, 56],⟨areaIndex (0,4,7),true,(19401/125000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 15, 500, 58, 9, 17, 57],⟨areaIndex (1,4,9),true,(88669/200000)⟩⟩, .regular ⟨.polynomial 51,[515, 16, 31, 59, 35, 507, 33],⟨areaIndex (1,7,9),true,(13771/125000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 510, 17, 54, 512, 51, 59],⟨areaIndex (4,7,9),true,(201999/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 500, 18, 504, 513, 6, 473],⟨areaIndex (2,4,8),true,(24469/250000)⟩⟩,
   .regular ⟨.polynomial 41,[504, 20, 32, 503, 514, 7, 58],⟨areaIndex (5,8,9),true,(95507/500000)⟩⟩, .regular ⟨.polynomial 17,[46, 7, 16],⟨areaIndex (0,1,3),true,(417407/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[538, 10, 507],⟨areaIndex (0,3,4),true,(38589/125000)⟩⟩, .regular ⟨.polynomial 52,[9, 50, 46],⟨areaIndex (0,3,5),false,(853399/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[488, 29, 509],⟨areaIndex (1,3,8),false,(493787/1000000)⟩⟩, .regular ⟨.polynomial 48,[525, 7, 505],⟨areaIndex (1,5,9),true,(37021/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(37021/125000)⟩, ⟨areaIndex (1,3,8),false,(493787/1000000)⟩, ⟨areaIndex (0,3,5),false,(853399/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(38589/125000)⟩, ⟨areaIndex (0,1,3),true,(417407/1000000)⟩, ⟨areaIndex (5,8,9),true,(95507/500000)⟩,
   ⟨areaIndex (2,4,8),true,(24469/250000)⟩, ⟨areaIndex (4,7,9),true,(201999/1000000)⟩, ⟨areaIndex (1,7,9),true,(13771/125000)⟩,
   ⟨areaIndex (1,4,9),true,(88669/200000)⟩, ⟨areaIndex (0,4,7),true,(19401/125000)⟩, ⟨areaIndex (0,4,9),true,(143681/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 21,[17, 6, 511],⟨areaIndex (2,3,4),true,(76661/250000)⟩⟩, .regular ⟨.polynomial 22,[512, 510, 14],⟨areaIndex (3,4,5),true,(19157/62500)⟩⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [37, 48] ⟨areaIndex (0,1,4),true,(36583/250000)⟩, .regular ⟨.polynomial 42,[25],⟨areaIndex (1,2,5),true,(11969/100000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(43343/62500)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (3,4,5),false,(58151/100000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(173339/250000)⟩⟩, .regular ⟨.polynomial 25,[34],⟨areaIndex (2,3,4),false,(132011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[63, 532, 56, 59, 40, 541, 49],⟨areaIndex (2,7,9),true,(131847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[509, 17, 545, 60, 12, 46, 519],⟨areaIndex (3,4,7),true,(331447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[510, 18, 546, 61, 552, 28, 518],⟨areaIndex (3,7,8),true,(10279/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[511, 19, 547, 62, 25, 42, 518],⟨areaIndex (4,7,8),true,(24309/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24309/200000)⟩, ⟨areaIndex (3,7,8),true,(10279/100000)⟩, ⟨areaIndex (3,4,7),true,(331447/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(131847/1000000)⟩, ⟨areaIndex (2,3,4),false,(132011/200000)⟩, ⟨areaIndex (2,4,5),false,(173339/250000)⟩,
   ⟨areaIndex (3,4,5),false,(58151/100000)⟩, ⟨areaIndex (2,3,5),false,(43343/62500)⟩, ⟨areaIndex (1,2,5),true,(11969/100000)⟩,
   ⟨areaIndex (0,1,4),true,(36583/250000)⟩, ⟨areaIndex (3,4,5),true,(19157/62500)⟩, ⟨areaIndex (2,3,4),true,(76661/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[511, 64, 24, 557, 553, 39, 10],⟨areaIndex (4,5,7),true,(77001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[511, 4, 549, 558, 37, 41, 29],⟨areaIndex (3,5,7),true,(43197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[512, 5, 550, 559, 68, 40, 19],⟨areaIndex (5,7,8),true,(73273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[505, 5, 544, 36, 565, 39, 556],⟨areaIndex (0,5,7),true,(2393/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[506, 527, 47, 34, 520, 519],⟨areaIndex (0,1,8),false,(723157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[507, 528, 48, 35, 567, 41, 558],⟨areaIndex (0,5,8),true,(20399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[63, 3, 542, 544, 40, 46, 35],⟨areaIndex (2,3,7),true,(19169/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 5, 535, 0, 571, 23, 569],⟨areaIndex (0,1,7),true,(17063/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 7, 536, 538, 540, 530, 36],⟨areaIndex (3,7,9),true,(26997/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[15, 34, 530, 532, 23, 515],⟨areaIndex (0,5,8),false,(660163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[16, 35, 531, 533, 34, 32, 6],⟨areaIndex (0,7,8),true,(57367/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[17, 36, 532, 534, 60, 554],⟨areaIndex (1,3,8),true,(178891/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(178891/1000000)⟩, ⟨areaIndex (0,7,8),true,(57367/500000)⟩, ⟨areaIndex (0,5,8),false,(660163/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26997/200000)⟩, ⟨areaIndex (0,1,7),true,(17063/125000)⟩, ⟨areaIndex (2,3,7),true,(19169/125000)⟩,
   ⟨areaIndex (0,5,8),true,(20399/200000)⟩, ⟨areaIndex (0,1,8),false,(723157/1000000)⟩, ⟨areaIndex (0,5,7),true,(2393/25000)⟩,
   ⟨areaIndex (5,7,8),true,(73273/500000)⟩, ⟨areaIndex (3,5,7),true,(43197/250000)⟩, ⟨areaIndex (4,5,7),true,(77001/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[18, 37, 533, 535, 514, 39],⟨areaIndex (1,4,8),false,(587513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[19, 38, 534, 536, 514, 512],⟨areaIndex (1,5,8),false,(152809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[20, 39, 535, 537, 45, 35, 26],⟨areaIndex (1,8,9),true,(21999/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[21, 40, 536, 538, 26, 55],⟨areaIndex (2,3,8),true,(115969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[22, 41, 537, 539, 23, 21],⟨areaIndex (2,5,8),false,(582559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[23, 42, 538, 540, 549, 67, 54],⟨areaIndex (2,8,9),true,(4557/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[24, 43, 539, 541, 9, 37, 536],⟨areaIndex (7,8,9),true,(119133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[512, 538, 539, 542, 12, 549, 22],⟨areaIndex (2,7,8),true,(106293/1000000)⟩⟩,
   .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [57, 25] ⟨areaIndex (2,4,9),true,(9933/50000)⟩, .regular ⟨.polynomial 27,[557, 22],⟨areaIndex (1,3,4),true,(8783/12500)⟩⟩,
   .regular ⟨.polynomial 53,[14, 46, 55],⟨areaIndex (0,1,3),true,(417461/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 12, 559],⟨areaIndex (0,1,8),true,(172119/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(172119/500000)⟩, ⟨areaIndex (0,1,3),true,(417461/1000000)⟩, ⟨areaIndex (1,3,4),true,(8783/12500)⟩,
   ⟨areaIndex (2,4,9),true,(9933/50000)⟩, ⟨areaIndex (2,7,8),true,(106293/1000000)⟩, ⟨areaIndex (7,8,9),true,(119133/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(4557/31250)⟩, ⟨areaIndex (2,5,8),false,(582559/1000000)⟩, ⟨areaIndex (2,3,8),true,(115969/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(21999/100000)⟩, ⟨areaIndex (1,5,8),false,(152809/200000)⟩, ⟨areaIndex (1,4,8),false,(587513/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 49,[16, 572, 44],⟨areaIndex (0,1,9),true,(42459/125000)⟩⟩, .regular ⟨.polynomial 43,[582, 49, 18],⟨areaIndex (0,2,3),true,(387917/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[583, 574, 29],⟨areaIndex (0,2,9),true,(317847/1000000)⟩⟩, .regular ⟨.polynomial 31,[568, 563, 27],⟨areaIndex (1,4,8),true,(61509/200000)⟩⟩,
   .regular ⟨.polynomial 32,[566, 564, 25],⟨areaIndex (1,5,8),true,(166273/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 47, 552],⟨areaIndex (2,3,4),true,(61369/200000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 558, 28],⟨areaIndex (2,3,5),true,(20957/50000)⟩⟩, .regular ⟨.polynomial 34,[561, 559, 30],⟨areaIndex (2,4,5),true,(170001/500000)⟩⟩,
   .regular ⟨.polynomial 35,[560, 12, 29],⟨areaIndex (2,5,8),true,(345839/1000000)⟩⟩, .regular ⟨.polynomial 36,[561, 36, 551],⟨areaIndex (2,5,9),true,(317847/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 587, 596, 49, 549],⟨areaIndex (0,3,5),true,(29807/250000)⟩⟩, .regular ⟨.polynomial 50,[597, 58, 10, 588, 550],⟨areaIndex (0,5,9),true,(102951/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(102951/1000000)⟩, ⟨areaIndex (0,3,5),true,(29807/250000)⟩, ⟨areaIndex (2,5,9),true,(317847/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(345839/1000000)⟩, ⟨areaIndex (2,4,5),true,(170001/500000)⟩, ⟨areaIndex (2,3,5),true,(20957/50000)⟩,
   ⟨areaIndex (2,3,4),true,(61369/200000)⟩, ⟨areaIndex (1,5,8),true,(166273/500000)⟩, ⟨areaIndex (1,4,8),true,(61509/200000)⟩,
   ⟨areaIndex (0,2,9),true,(317847/1000000)⟩, ⟨areaIndex (0,2,3),true,(387917/1000000)⟩, ⟨areaIndex (0,1,9),true,(42459/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 2,[583, 67, 581, 14, 534],⟨areaIndex (1,2,3),true,(59863/500000)⟩⟩, .regular ⟨.polynomial 37,[15, 573, 25, 578, 24],⟨areaIndex (1,3,7),true,(139541/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 560, 53, 570, 42],⟨areaIndex (0,3,9),true,(103733/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 561, 17, 571, 43],⟨areaIndex (1,3,9),true,(149607/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 561, 583, 563, 46],⟨areaIndex (1,3,8),true,(11181/62500)⟩⟩, .regular ⟨.polynomial 6,[11, 562, 10, 564, 47],⟨areaIndex (2,3,8),true,(23221/200000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 564, 574, 52, 46],⟨areaIndex (3,5,9),true,(220353/1000000)⟩⟩, .regular ⟨.polynomial 8,[52, 53, 596, 21, 552],⟨areaIndex (1,4,5),true,(129821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 567, 598, 16, 57],⟨areaIndex (0,4,8),true,(122757/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 566, 16, 568, 58],⟨areaIndex (4,5,8),true,(60277/500000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 594, 568, 38, 6, 68, 544],⟨areaIndex (0,3,7),true,(70809/500000)⟩⟩, .regular ⟨.polynomial 45,[17, 11, 57, 20, 15, 8, 54],⟨areaIndex (0,4,9),true,(35969/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(35969/125000)⟩, ⟨areaIndex (0,3,7),true,(70809/500000)⟩, ⟨areaIndex (4,5,8),true,(60277/500000)⟩,
   ⟨areaIndex (0,4,8),true,(122757/1000000)⟩, ⟨areaIndex (1,4,5),true,(129821/1000000)⟩, ⟨areaIndex (3,5,9),true,(220353/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(23221/200000)⟩, ⟨areaIndex (1,3,8),true,(11181/62500)⟩, ⟨areaIndex (1,3,9),true,(149607/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(103733/500000)⟩, ⟨areaIndex (1,3,7),true,(139541/1000000)⟩, ⟨areaIndex (1,2,3),true,(59863/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 39,[63, 576, 50, 606, 1, 16, 55],⟨areaIndex (0,4,7),true,(1941/12500)⟩⟩, .regular ⟨.polynomial 46,[27, 15, 571, 57, 9, 17, 56],⟨areaIndex (1,4,9),true,(443543/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[586, 16, 31, 58, 35, 578, 33],⟨areaIndex (1,7,9),true,(110337/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 581, 17, 53, 583, 50, 58],⟨areaIndex (4,7,9),true,(40423/200000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 571, 18, 575, 584, 6, 544],⟨areaIndex (2,4,8),true,(97961/1000000)⟩⟩, .regular ⟨.polynomial 41,[575, 20, 32, 574, 585, 7, 57],⟨areaIndex (5,8,9),true,(191159/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 7, 16],⟨areaIndex (0,1,3),true,(417663/1000000)⟩⟩, .regular ⟨.polynomial 18,[612, 8, 48],⟨areaIndex (0,2,3),true,(38797/100000)⟩⟩,
   .regular ⟨.polynomial 56,[613, 7, 586],⟨areaIndex (0,2,4),true,(2133/6250)⟩⟩, .regular ⟨.polynomial 19,[611, 12, 580],⟨areaIndex (0,3,4),true,(308757/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[560, 30, 581],⟨areaIndex (1,3,8),false,(1543/3125)⟩⟩, .regular ⟨.polynomial 48,[597, 8, 577],⟨areaIndex (1,5,9),true,(296337/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(296337/1000000)⟩, ⟨areaIndex (1,3,8),false,(1543/3125)⟩, ⟨areaIndex (0,3,4),true,(308757/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(2133/6250)⟩, ⟨areaIndex (0,2,3),true,(38797/100000)⟩, ⟨areaIndex (0,1,3),true,(417663/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(191159/1000000)⟩, ⟨areaIndex (2,4,8),true,(97961/1000000)⟩, ⟨areaIndex (4,7,9),true,(40423/200000)⟩,
   ⟨areaIndex (1,7,9),true,(110337/1000000)⟩, ⟨areaIndex (1,4,9),true,(443543/1000000)⟩, ⟨areaIndex (0,4,7),true,(1941/12500)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 21,[18, 7, 583],⟨areaIndex (2,3,4),true,(153533/500000)⟩⟩, .regular ⟨.polynomial 22,[584, 582, 15],⟨areaIndex (3,4,5),true,(153277/500000)⟩⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [38, 49] ⟨areaIndex (0,1,4),true,(7327/50000)⟩, .regular ⟨.polynomial 42,[26],⟨areaIndex (1,2,5),true,(59863/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(346723/500000)⟩⟩, .regular ⟨.polynomial 24,[34],⟨areaIndex (3,4,5),false,(29043/50000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(346467/500000)⟩⟩, .regular ⟨.polynomial 25,[35],⟨areaIndex (2,3,4),false,(329999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[63, 604, 57, 60, 41, 613, 50],⟨areaIndex (2,7,9),true,(131887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[581, 18, 617, 61, 11, 47, 591],⟨areaIndex (3,4,7),true,(331463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[582, 19, 618, 62, 624, 29, 590],⟨areaIndex (3,7,8),true,(102819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[583, 20, 619, 63, 26, 43, 590],⟨areaIndex (4,7,8),true,(121561/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(121561/1000000)⟩, ⟨areaIndex (3,7,8),true,(102819/1000000)⟩, ⟨areaIndex (3,4,7),true,(331463/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(131887/1000000)⟩, ⟨areaIndex (2,3,4),false,(329999/500000)⟩, ⟨areaIndex (2,4,5),false,(346467/500000)⟩,
   ⟨areaIndex (3,4,5),false,(29043/50000)⟩, ⟨areaIndex (2,3,5),false,(346723/500000)⟩, ⟨areaIndex (1,2,5),true,(59863/500000)⟩,
   ⟨areaIndex (0,1,4),true,(7327/50000)⟩, ⟨areaIndex (3,4,5),true,(153277/500000)⟩, ⟨areaIndex (2,3,4),true,(153533/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[583, 65, 25, 629, 625, 40, 10],⟨areaIndex (4,5,7),true,(15403/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[583, 4, 621, 630, 38, 42, 30],⟨areaIndex (3,5,7),true,(172969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[584, 5, 622, 631, 68, 41, 20],⟨areaIndex (5,7,8),true,(146619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[577, 5, 616, 37, 637, 40, 628],⟨areaIndex (0,5,7),true,(95727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[578, 599, 48, 35, 592, 591],⟨areaIndex (0,1,8),false,(723071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[579, 600, 49, 36, 639, 42, 630],⟨areaIndex (0,5,8),true,(102019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[65, 6, 614, 619, 56, 37],⟨areaIndex (1,3,7),true,(69771/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[65, 4, 615, 617, 593, 69],⟨areaIndex (0,5,7),false,(548791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[66, 5, 616, 618, 43, 49, 38],⟨areaIndex (2,3,7),true,(30737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 7, 609, 0, 645, 26, 643],⟨areaIndex (0,1,7),true,(136541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 9, 610, 612, 614, 604, 39],⟨areaIndex (3,7,9),true,(27011/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[66, 8, 63, 611, 18, 604],⟨areaIndex (3,5,7),false,(441373/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(441373/1000000)⟩, ⟨areaIndex (3,7,9),true,(27011/200000)⟩, ⟨areaIndex (0,1,7),true,(136541/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(30737/200000)⟩, ⟨areaIndex (0,5,7),false,(548791/1000000)⟩, ⟨areaIndex (1,3,7),true,(69771/500000)⟩,
   ⟨areaIndex (0,5,8),true,(102019/1000000)⟩, ⟨areaIndex (0,1,8),false,(723071/1000000)⟩, ⟨areaIndex (0,5,7),true,(95727/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(146619/1000000)⟩, ⟨areaIndex (3,5,7),true,(172969/1000000)⟩, ⟨areaIndex (4,5,7),true,(15403/100000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[18, 38, 605, 607, 37, 35, 8],⟨areaIndex (0,7,8),true,(57393/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[19, 39, 606, 608, 63, 628],⟨areaIndex (1,3,8),true,(22387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[20, 40, 607, 609, 588, 42],⟨areaIndex (1,4,8),false,(11743/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[21, 41, 608, 610, 588, 586],⟨areaIndex (1,5,8),false,(47737/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[22, 42, 609, 611, 48, 38, 28],⟨areaIndex (1,8,9),true,(688/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[23, 43, 610, 612, 28, 58],⟨areaIndex (2,3,8),true,(11627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[24, 44, 611, 613, 22, 58],⟨areaIndex (2,4,8),false,(19711/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[25, 45, 612, 614, 26, 24],⟨areaIndex (2,5,8),false,(582339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[26, 46, 613, 615, 624, 71, 58],⟨areaIndex (2,8,9),true,(36479/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[27, 47, 614, 616, 27],⟨areaIndex (4,5,8),false,(19743/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[28, 48, 615, 617, 11, 42, 612],⟨areaIndex (7,8,9),true,(59599/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[588, 614, 615, 618, 39, 38, 68],⟨areaIndex (0,2,8),true,(20649/62500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(20649/62500)⟩, ⟨areaIndex (7,8,9),true,(59599/500000)⟩, ⟨areaIndex (4,5,8),false,(19743/50000)⟩,
   ⟨areaIndex (2,8,9),true,(36479/250000)⟩, ⟨areaIndex (2,5,8),false,(582339/1000000)⟩, ⟨areaIndex (2,4,8),false,(19711/50000)⟩,
   ⟨areaIndex (2,3,8),true,(11627/100000)⟩, ⟨areaIndex (1,8,9),true,(688/3125)⟩, ⟨areaIndex (1,5,8),false,(47737/62500)⟩,
   ⟨areaIndex (1,4,8),false,(11743/20000)⟩, ⟨areaIndex (1,3,8),true,(22387/125000)⟩, ⟨areaIndex (0,7,8),true,(57393/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[589, 615, 616, 619, 15, 626, 27],⟨areaIndex (2,7,8),true,(106343/1000000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [63, 30] ⟨areaIndex (2,4,9),true,(12423/62500)⟩,
   .regular ⟨.polynomial 27,[634, 27],⟨areaIndex (1,3,4),true,(702669/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 52, 20],⟨areaIndex (0,1,3),true,(417701/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 15, 636],⟨areaIndex (0,1,8),true,(344327/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 649, 50],⟨areaIndex (0,1,9),true,(169939/500000)⟩⟩,
   .regular ⟨.polynomial 43,[659, 55, 21],⟨areaIndex (0,2,3),true,(388303/1000000)⟩⟩, .regular ⟨.polynomial 29,[660, 651, 34],⟨areaIndex (0,2,9),true,(317887/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[645, 640, 32],⟨areaIndex (1,4,8),true,(307561/1000000)⟩⟩, .regular ⟨.polynomial 32,[643, 641, 30],⟨areaIndex (1,5,8),true,(332619/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 53, 629],⟨areaIndex (2,3,4),true,(307231/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 635, 33],⟨areaIndex (2,3,5),true,(209827/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(209827/500000)⟩, ⟨areaIndex (2,3,4),true,(307231/1000000)⟩, ⟨areaIndex (1,5,8),true,(332619/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(307561/1000000)⟩, ⟨areaIndex (0,2,9),true,(317887/1000000)⟩, ⟨areaIndex (0,2,3),true,(388303/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(169939/500000)⟩, ⟨areaIndex (0,1,8),true,(344327/1000000)⟩, ⟨areaIndex (0,1,3),true,(417701/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(702669/1000000)⟩, ⟨areaIndex (2,4,9),true,(12423/62500)⟩, ⟨areaIndex (2,7,8),true,(106343/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 34,[638, 636, 35],⟨areaIndex (2,4,5),true,(34003/100000)⟩⟩, .regular ⟨.polynomial 35,[637, 12, 34],⟨areaIndex (2,5,8),true,(172981/500000)⟩⟩,
   .regular ⟨.polynomial 36,[638, 41, 628],⟨areaIndex (2,5,9),true,(317887/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 664, 673, 53, 626],⟨areaIndex (0,3,5),true,(4771/40000)⟩⟩,
   .regular ⟨.polynomial 50,[674, 64, 10, 665, 627],⟨areaIndex (0,5,9),true,(103049/1000000)⟩⟩, .regular ⟨.polynomial 2,[660, 73, 658, 14, 611],⟨areaIndex (1,2,3),true,(23949/200000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 650, 28, 655, 27],⟨areaIndex (1,3,7),true,(8729/62500)⟩⟩, .regular ⟨.polynomial 44,[12, 637, 57, 647, 47],⟨areaIndex (0,3,9),true,(207653/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 638, 17, 648, 48],⟨areaIndex (1,3,9),true,(2338/15625)⟩⟩, .regular ⟨.polynomial 5,[18, 638, 660, 640, 51],⟨areaIndex (1,3,8),true,(179101/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 639, 10, 641, 52],⟨areaIndex (2,3,8),true,(116379/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 641, 651, 57, 51],⟨areaIndex (3,5,9),true,(55149/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(55149/250000)⟩, ⟨areaIndex (2,3,8),true,(116379/1000000)⟩, ⟨areaIndex (1,3,8),true,(179101/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(2338/15625)⟩, ⟨areaIndex (0,3,9),true,(207653/1000000)⟩, ⟨areaIndex (1,3,7),true,(8729/62500)⟩,
   ⟨areaIndex (1,2,3),true,(23949/200000)⟩, ⟨areaIndex (0,5,9),true,(103049/1000000)⟩, ⟨areaIndex (0,3,5),true,(4771/40000)⟩,
   ⟨areaIndex (2,5,9),true,(317887/1000000)⟩, ⟨areaIndex (2,5,8),true,(172981/500000)⟩, ⟨areaIndex (2,4,5),true,(34003/100000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 8,[57, 58, 673, 21, 629],⟨areaIndex (1,4,5),true,(129907/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 1, 10, 59, 56],⟨areaIndex (4,5,9),true,(124349/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 645, 676, 17, 63],⟨areaIndex (0,4,8),true,(122783/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 644, 17, 646, 64],⟨areaIndex (4,5,8),true,(60289/500000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 672, 646, 42, 7, 75, 622],⟨areaIndex (0,3,7),true,(141649/1000000)⟩⟩, .regular ⟨.polynomial 58,[647, 29, 27, 679, 657, 2, 57],⟨areaIndex (0,8,9),true,(46243/250000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 13, 64, 22, 17, 10, 61],⟨areaIndex (0,4,9),true,(288007/1000000)⟩⟩, .regular ⟨.polynomial 39,[69, 655, 57, 685, 2, 18, 62],⟨areaIndex (0,4,7),true,(155319/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[626, 63, 650, 64, 11, 19, 29],⟨areaIndex (2,5,9),false,(38131/50000)⟩⟩, .regular ⟨.polynomial 46,[30, 18, 651, 65, 12, 20, 64],⟨areaIndex (1,4,9),true,(443657/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[666, 19, 35, 66, 41, 658, 38],⟨areaIndex (1,7,9),true,(110433/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 661, 20, 61, 663, 58, 66],⟨areaIndex (4,7,9),true,(20219/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(20219/100000)⟩, ⟨areaIndex (1,7,9),true,(110433/1000000)⟩, ⟨areaIndex (1,4,9),true,(443657/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(38131/50000)⟩, ⟨areaIndex (0,4,7),true,(155319/1000000)⟩, ⟨areaIndex (0,4,9),true,(288007/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(46243/250000)⟩, ⟨areaIndex (0,3,7),true,(141649/1000000)⟩, ⟨areaIndex (4,5,8),true,(60289/500000)⟩,
   ⟨areaIndex (0,4,8),true,(122783/1000000)⟩, ⟨areaIndex (4,5,9),true,(124349/500000)⟩, ⟨areaIndex (1,4,5),true,(129907/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 40,[24, 651, 21, 655, 664, 8, 624],⟨areaIndex (2,4,8),true,(98027/1000000)⟩⟩, .regular ⟨.polynomial 41,[655, 23, 35, 654, 665, 9, 65],⟨areaIndex (5,8,9),true,(95623/500000)⟩⟩,
   .regular ⟨.polynomial 17,[52, 9, 19],⟨areaIndex (0,1,3),true,(208927/500000)⟩⟩, .regular ⟨.polynomial 59,[53, 683, 4],⟨areaIndex (0,1,9),true,(169987/500000)⟩⟩,
   .regular ⟨.polynomial 18,[693, 11, 55],⟨areaIndex (0,2,3),true,(194167/500000)⟩⟩, .regular ⟨.polynomial 19,[691, 14, 660],⟨areaIndex (0,3,4),true,(308783/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 58, 54],⟨areaIndex (0,3,5),false,(169703/200000)⟩⟩, .regular ⟨.polynomial 20,[641, 34, 662],⟨areaIndex (1,3,8),false,(30859/62500)⟩⟩,
   .regular ⟨.polynomial 48,[678, 9, 658],⟨areaIndex (1,5,9),true,(296433/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 8, 664],⟨areaIndex (2,3,4),true,(153703/500000)⟩⟩,
   .regular ⟨.polynomial 22,[665, 663, 18],⟨areaIndex (3,4,5),true,(153289/500000)⟩⟩, .regular ⟨.polynomial 42,[29],⟨areaIndex (1,2,5),true,(23949/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(23949/200000)⟩, ⟨areaIndex (3,4,5),true,(153289/500000)⟩, ⟨areaIndex (2,3,4),true,(153703/500000)⟩,
   ⟨areaIndex (1,5,9),true,(296433/1000000)⟩, ⟨areaIndex (1,3,8),false,(30859/62500)⟩, ⟨areaIndex (0,3,5),false,(169703/200000)⟩,
   ⟨areaIndex (0,3,4),true,(308783/1000000)⟩, ⟨areaIndex (0,2,3),true,(194167/500000)⟩, ⟨areaIndex (0,1,9),true,(169987/500000)⟩,
   ⟨areaIndex (0,1,3),true,(208927/500000)⟩, ⟨areaIndex (5,8,9),true,(95623/500000)⟩, ⟨areaIndex (2,4,8),true,(98027/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,5),false,(346711/500000)⟩⟩, .regular ⟨.polynomial 24,[37],⟨areaIndex (3,4,5),false,(290173/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(346297/500000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(65997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[71, 684, 63, 66, 44, 693, 55],⟨areaIndex (2,7,9),true,(32979/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[661, 18, 697, 67, 11, 50, 671],⟨areaIndex (3,4,7),true,(331473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[662, 19, 698, 68, 704, 32, 670],⟨areaIndex (3,7,8),true,(51421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[663, 20, 699, 69, 28, 46, 670],⟨areaIndex (4,7,8),true,(12157/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[663, 71, 27, 709, 705, 43, 9],⟨areaIndex (4,5,7),true,(77023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,2, true⟩,[663, 4, 701, 710, 663],⟨areaIndex (0,2,7),false,(117271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[664, 5, 702, 711, 42, 46, 34],⟨areaIndex (3,5,7),true,(34621/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[665, 6, 703, 712, 77, 45, 21],⟨areaIndex (5,7,8),true,(29333/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(29333/200000)⟩, ⟨areaIndex (3,5,7),true,(34621/200000)⟩, ⟨areaIndex (0,2,7),false,(117271/250000)⟩,
   ⟨areaIndex (4,5,7),true,(77023/500000)⟩, ⟨areaIndex (4,7,8),true,(12157/100000)⟩, ⟨areaIndex (3,7,8),true,(51421/500000)⟩,
   ⟨areaIndex (3,4,7),true,(331473/1000000)⟩, ⟨areaIndex (2,7,9),true,(32979/250000)⟩, ⟨areaIndex (2,3,4),false,(65997/100000)⟩,
   ⟨areaIndex (2,4,5),false,(346297/500000)⟩, ⟨areaIndex (3,4,5),false,(290173/500000)⟩, ⟨areaIndex (2,3,5),false,(346711/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[658, 6, 697, 41, 718, 44, 709],⟨areaIndex (0,5,7),true,(23933/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, true⟩,[659, 680, 52, 39, 661, 9],⟨areaIndex (2,3,8),false,(448511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[660, 681, 53, 40, 658, 651],⟨areaIndex (3,8,9),false,(229929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[72, 7, 695, 700, 60, 41],⟨areaIndex (1,3,7),true,(27933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[73, 8, 696, 701, 659, 66],⟨areaIndex (4,5,7),false,(449533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,9, false⟩,[74, 9, 697, 702, 659, 680],⟨areaIndex (4,7,9),false,(596273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[74, 6, 698, 700, 48, 54, 43],⟨areaIndex (2,3,7),true,(4811/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 686, 30, 44, 708, 663, 661],⟨areaIndex (1,8,9),false,(90863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 9, 692, 1, 728, 29, 726],⟨areaIndex (0,1,7),true,(17071/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[20, 10, 693, 2, 20],⟨areaIndex (2,3,7),false,(427317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[21, 11, 694, 3, 18, 20],⟨areaIndex (3,4,7),false,(553779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,8, false⟩,[22, 12, 695, 4, 76, 690, 73],⟨areaIndex (4,7,8),false,(32927/100000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(32927/100000)⟩, ⟨areaIndex (3,4,7),false,(553779/1000000)⟩, ⟨areaIndex (2,3,7),false,(427317/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(17071/125000)⟩, ⟨areaIndex (1,8,9),false,(90863/125000)⟩, ⟨areaIndex (2,3,7),true,(4811/31250)⟩,
   ⟨areaIndex (4,7,9),false,(596273/1000000)⟩, ⟨areaIndex (4,5,7),false,(449533/1000000)⟩, ⟨areaIndex (1,3,7),true,(27933/200000)⟩,
   ⟨areaIndex (3,8,9),false,(229929/500000)⟩, ⟨areaIndex (2,3,8),false,(448511/1000000)⟩, ⟨areaIndex (0,5,7),true,(23933/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[23, 13, 696, 5, 39, 48],⟨areaIndex (5,7,9),false,(461439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[22, 16, 697, 699, 701, 691, 49],⟨areaIndex (3,7,9),true,(33777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[24, 46, 691, 693, 45, 42, 13],⟨areaIndex (0,7,8),true,(5741/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[25, 47, 692, 694, 57, 718, 27],⟨areaIndex (1,2,8),true,(29053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[26, 48, 693, 695, 73, 715],⟨areaIndex (1,3,8),true,(8963/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[27, 49, 694, 696, 675, 52],⟨areaIndex (1,4,8),false,(117373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[28, 50, 695, 697, 675, 673],⟨areaIndex (1,5,8),false,(95449/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[29, 51, 696, 698, 58, 45, 34],⟨areaIndex (1,8,9),true,(110137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[30, 52, 697, 699, 34, 68],⟨areaIndex (2,3,8),true,(11651/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[31, 53, 698, 700, 29, 68],⟨areaIndex (2,4,8),false,(196981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[32, 54, 699, 701, 32],⟨areaIndex (4,5,8),false,(197173/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,9, true⟩,[12, 27, 28, 702, 686, 684, 727],⟨areaIndex (0,8,9),false,(87037/125000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(87037/125000)⟩, ⟨areaIndex (4,5,8),false,(197173/500000)⟩, ⟨areaIndex (2,4,8),false,(196981/500000)⟩,
   ⟨areaIndex (2,3,8),true,(11651/100000)⟩, ⟨areaIndex (1,8,9),true,(110137/500000)⟩, ⟨areaIndex (1,5,8),false,(95449/125000)⟩,
   ⟨areaIndex (1,4,8),false,(117373/200000)⟩, ⟨areaIndex (1,3,8),true,(8963/50000)⟩, ⟨areaIndex (1,2,8),true,(29053/200000)⟩,
   ⟨areaIndex (0,7,8),true,(5741/50000)⟩, ⟨areaIndex (3,7,9),true,(33777/250000)⟩, ⟨areaIndex (5,7,9),false,(461439/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(324246131033/500000000000)⟩, ⟨areaIndex (0,1,3),true,(208927/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(17071/125000)⟩, ⟨areaIndex (0,1,9),true,(169987/500000)⟩,
   ⟨areaIndex (0,1,9),false,(162710113569/200000000000)⟩, ⟨areaIndex (0,2,3),true,(194167/500000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),false,(117271/250000)⟩, ⟨areaIndex (0,3,4),true,(308783/1000000)⟩, ⟨areaIndex (0,3,5),true,(4771/40000)⟩,
   ⟨areaIndex (0,3,5),false,(169703/200000)⟩, ⟨areaIndex (0,3,7),true,(141649/1000000)⟩, ⟨areaIndex (0,3,9),true,(207653/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(155319/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(288007/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(23933/250000)⟩,
   ⟨areaIndex (0,7,8),true,(5741/50000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(46243/250000)⟩,
   ⟨areaIndex (0,8,9),false,(87037/125000)⟩, ⟨areaIndex (1,2,3),true,(23949/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(29053/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(702669/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(27933/200000)⟩, ⟨areaIndex (1,3,8),true,(8963/50000)⟩, ⟨areaIndex (1,3,8),false,(30859/62500)⟩,
   ⟨areaIndex (1,3,9),true,(2338/15625)⟩, ⟨areaIndex (1,4,5),false,(70803/125000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(307561/1000000)⟩, ⟨areaIndex (1,4,8),false,(117373/200000)⟩, ⟨areaIndex (1,4,9),true,(443657/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,8),true,(332619/1000000)⟩, ⟨areaIndex (1,5,8),false,(95449/125000)⟩,
   ⟨areaIndex (1,5,9),true,(296433/1000000)⟩, ⟨areaIndex (1,5,9),false,(6002398893/6250000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(110137/500000)⟩, ⟨areaIndex (1,8,9),false,(90863/125000)⟩, ⟨areaIndex (2,3,4),true,(153703/500000)⟩,
   ⟨areaIndex (2,3,4),false,(65997/100000)⟩, ⟨areaIndex (2,3,5),true,(209827/500000)⟩, ⟨areaIndex (2,3,5),false,(346711/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4811/31250)⟩, ⟨areaIndex (2,3,7),false,(427317/1000000)⟩, ⟨areaIndex (2,3,8),true,(11651/100000)⟩,
   ⟨areaIndex (2,3,8),false,(448511/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(96865866357/200000000000)⟩,
   ⟨areaIndex (2,4,5),true,(34003/100000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(98027/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(196981/500000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(317887/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(32979/250000)⟩, ⟨areaIndex (3,4,5),true,(153289/500000)⟩, ⟨areaIndex (3,4,5),false,(290173/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(34621/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(55149/250000)⟩, ⟨areaIndex (3,7,8),true,(51421/500000)⟩,
   ⟨areaIndex (3,7,9),true,(33777/250000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),false,(229929/500000)⟩,
   ⟨areaIndex (4,5,7),false,(449533/1000000)⟩, ⟨areaIndex (4,5,8),false,(197173/500000)⟩, ⟨areaIndex (4,5,9),true,(124349/500000)⟩,
   ⟨areaIndex (4,7,8),true,(12157/100000)⟩, ⟨areaIndex (4,7,8),false,(32927/100000)⟩, ⟨areaIndex (4,7,9),true,(20219/100000)⟩,
   ⟨areaIndex (4,7,9),false,(596273/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),false,(461439/1000000)⟩, ⟨areaIndex (5,8,9),true,(95623/500000)⟩]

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmmStage2
