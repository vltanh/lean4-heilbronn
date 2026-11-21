module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(20777/25000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(6587/10000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(275277/500000)), ((63469/200000),(779879/1000000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(540923/1000000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(3895386937/5000000000)⟩, ⟨areaIndex (4,5,7),false,(899329697/2000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(157773593739/200000000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (1,5,9),false,(190295571297/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(6587/10000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(11225116573/12500000000)⟩,
   ⟨areaIndex (0,1,4),false,(16176776011/25000000000)⟩, ⟨areaIndex (0,1,3),false,(10948274293/12500000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(60338656293/500000000000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347702399/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (3895386937/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (899329697/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (157773593739/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190295571297/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (6587/10000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (11225116573/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16176776011/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (10948274293/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (60338656293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (347702399/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 0 2 1 3 4 9

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 0 7 3 4 5 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 4 0 3 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 4 0 3 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,1,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,7,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,5,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,1,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,2,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (1,4,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,3,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,5) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,5,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (5,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨3,4,5,8,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 7 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 1 2 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,4,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .six 3 5 1 2 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,5,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 27, 25],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[40, 26, 39, 28, 5],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 31, 61, 49, 11],⟨areaIndex (0,3,5),true,(2453/25000)⟩⟩, .regular ⟨.polynomial 3,[51, 66, 29, 72, 49, 69, 17],⟨areaIndex (1,4,9),true,(23449/250000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 60, 25, 65, 30, 62, 6],⟨areaIndex (0,4,7),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 5,[2, 49, 63, 53, 66, 50, 20],⟨areaIndex (3,5,7),true,(52087/500000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 2, 62, 54, 66, 50, 21],⟨areaIndex (3,7,9),true,(103553/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 39, 35, 59, 51, 45, 12],⟨areaIndex (1,3,7),true,(3073/25000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 69, 0],⟨areaIndex (0,1,3),true,(7723/25000)⟩⟩, .regular ⟨.polynomial 9,[70, 65, 2],⟨areaIndex (0,3,9),true,(289553/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 44, 37],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 11,[5, 4, 29],⟨areaIndex (3,5,9),true,(300727/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(300727/1000000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (0,3,9),true,(289553/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(7723/25000)⟩, ⟨areaIndex (1,3,7),true,(3073/25000)⟩, ⟨areaIndex (3,7,9),true,(103553/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(52087/500000)⟩, ⟨areaIndex (0,4,7),true,(19123/200000)⟩, ⟨areaIndex (1,4,9),true,(23449/250000)⟩,
   ⟨areaIndex (0,3,5),true,(2453/25000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.support 12 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [40, 16] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 13,[42],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 14,[51],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[31, 60, 11, 83, 80, 66, 50],⟨areaIndex (2,7,8),true,(29933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[32, 61, 12, 84, 7, 63, 43],⟨areaIndex (3,7,9),true,(73991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[33, 62, 13, 85, 73, 58, 37],⟨areaIndex (7,8,9),true,(29933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[32, 1, 75, 80, 78, 48, 40],⟨areaIndex (4,5,7),true,(136951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[33, 2, 76, 81, 77, 45, 37],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[30, 1, 64, 65, 75, 10, 59],⟨areaIndex (2,3,7),true,(167353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[31, 2, 65, 66, 68, 48, 10],⟨areaIndex (3,7,9),true,(148589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 10, 55, 1, 92, 14, 91],⟨areaIndex (0,1,7),true,(2417/20000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2417/20000)⟩, ⟨areaIndex (3,7,9),true,(148589/1000000)⟩, ⟨areaIndex (2,3,7),true,(167353/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(136951/1000000)⟩, ⟨areaIndex (7,8,9),true,(29933/250000)⟩,
   ⟨areaIndex (3,7,9),true,(73991/500000)⟩, ⟨areaIndex (2,7,8),true,(29933/250000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[10, 11, 56, 2, 8, 28],⟨areaIndex (3,4,7),false,(596209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[29, 47, 50, 52, 86, 20, 83],⟨areaIndex (0,7,8),true,(11677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[30, 48, 51, 53, 15, 64],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[31, 49, 52, 54, 13, 12],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[32, 50, 53, 55, 30, 28],⟨areaIndex (5,8,9),false,(339447/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 49, 53, 56, 26, 88, 87],⟨areaIndex (0,5,8),true,(46899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[33, 49, 53, 57, 22, 74, 71],⟨areaIndex (1,7,8),true,(97009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[2, 12, 49, 10, 96, 95, 94],⟨areaIndex (0,2,7),true,(118479/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 6, 1],⟨areaIndex (0,1,8),true,(12451/40000)⟩⟩, .regular ⟨.polynomial 16,[1, 94, 11],⟨areaIndex (0,2,3),true,(23677/62500)⟩⟩,
   .regular ⟨.polynomial 17,[2, 8, 17],⟨areaIndex (0,2,8),true,(331627/1000000)⟩⟩, .regular ⟨.polynomial 18,[96, 91, 12],⟨areaIndex (0,3,9),true,(334589/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(334589/1000000)⟩, ⟨areaIndex (0,2,8),true,(331627/1000000)⟩, ⟨areaIndex (0,2,3),true,(23677/62500)⟩,
   ⟨areaIndex (0,1,8),true,(12451/40000)⟩, ⟨areaIndex (0,2,7),true,(118479/1000000)⟩, ⟨areaIndex (1,7,8),true,(97009/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46899/500000)⟩, ⟨areaIndex (5,8,9),false,(339447/500000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩,
   ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,7,8),true,(11677/125000)⟩, ⟨areaIndex (3,4,7),false,(596209/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[80, 79, 16],⟨areaIndex (1,4,5),true,(322951/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 71, 64],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 21,[73, 70, 18],⟨areaIndex (2,4,5),true,(322951/1000000)⟩⟩, .regular ⟨.polynomial 22,[26, 16, 57],⟨areaIndex (3,5,9),true,(180653/500000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 58, 21],⟨areaIndex (5,8,9),true,(327707/1000000)⟩⟩, .regular ⟨.polynomial 24,[95, 1, 88, 78, 27],⟨areaIndex (1,3,9),true,(50129/500000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 67, 80, 69, 46],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 25,[70, 3, 69, 68, 47],⟨areaIndex (3,8,9),true,(2549/25000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 102, 73, 12, 5, 105, 30],⟨areaIndex (0,4,7),true,(31533/250000)⟩⟩, .regular ⟨.polynomial 7,[93, 77, 73, 97, 89, 83, 30],⟨areaIndex (1,3,7),true,(34467/250000)⟩⟩,
   .regular ⟨.polynomial 27,[96, 6, 76, 93, 95, 71, 32],⟨areaIndex (1,8,9),true,(56127/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 81, 74],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (1,8,9),true,(56127/500000)⟩, ⟨areaIndex (1,3,7),true,(34467/250000)⟩,
   ⟨areaIndex (0,4,7),true,(31533/250000)⟩, ⟨areaIndex (3,8,9),true,(2549/25000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩,
   ⟨areaIndex (1,3,9),true,(50129/500000)⟩, ⟨areaIndex (5,8,9),true,(327707/1000000)⟩, ⟨areaIndex (3,5,9),true,(180653/500000)⟩,
   ⟨areaIndex (2,4,5),true,(322951/1000000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,5),true,(322951/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[75, 4, 67],⟨areaIndex (3,4,9),true,(7199/25000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,5),false,(175019/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(677049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[67, 5, 112, 27, 110, 14, 80],⟨areaIndex (4,5,7),true,(3577/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[67, 96, 7, 28, 18, 106, 4],⟨areaIndex (2,3,7),true,(172727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[68, 97, 8, 29, 18, 103, 87],⟨areaIndex (2,7,8),true,(1989/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[69, 98, 9, 30, 18, 12, 5],⟨areaIndex (3,7,9),true,(168993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[68, 0, 111, 116, 25, 80, 14],⟨areaIndex (5,7,8),true,(120901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[65, 4, 99, 100, 9, 75, 15],⟨areaIndex (7,8,9),true,(130319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 84, 91, 14, 108, 11, 101],⟨areaIndex (1,7,8),true,(99163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[44, 45, 90, 5, 7, 62],⟨areaIndex (3,4,7),false,(141859/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 3, 5, 91, 128, 127, 26],⟨areaIndex (0,1,7),true,(126643/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(126643/1000000)⟩, ⟨areaIndex (3,4,7),false,(141859/250000)⟩, ⟨areaIndex (1,7,8),true,(99163/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(130319/1000000)⟩, ⟨areaIndex (5,7,8),true,(120901/1000000)⟩, ⟨areaIndex (3,7,9),true,(168993/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(1989/15625)⟩, ⟨areaIndex (2,3,7),true,(172727/1000000)⟩, ⟨areaIndex (4,5,7),true,(3577/25000)⟩,
   ⟨areaIndex (2,3,4),false,(677049/1000000)⟩, ⟨areaIndex (2,4,5),false,(175019/250000)⟩, ⟨areaIndex (3,4,9),true,(7199/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[64, 82, 85, 87, 121, 15, 118],⟨areaIndex (0,7,8),true,(3931/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[65, 83, 86, 88, 13, 99],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[66, 84, 87, 89, 48, 12],⟨areaIndex (2,5,8),false,(602859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[67, 85, 88, 90, 14, 23],⟨areaIndex (3,8,9),true,(103387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 84, 88, 91, 61, 123, 122],⟨areaIndex (0,5,8),true,(93839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[36, 8, 83, 9, 130, 30, 128],⟨areaIndex (0,2,7),true,(15711/125000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 5, 8],⟨areaIndex (0,1,8),true,(324081/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 128, 14],⟨areaIndex (0,2,3),true,(78283/200000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 7, 14],⟨areaIndex (0,2,8),true,(351259/1000000)⟩⟩, .regular ⟨.polynomial 18,[130, 125, 14],⟨areaIndex (0,3,9),true,(354993/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[114, 113, 18],⟨areaIndex (1,4,5),true,(8227/25000)⟩⟩, .regular ⟨.polynomial 20,[9, 105, 98],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(74999/250000)⟩, ⟨areaIndex (1,4,5),true,(8227/25000)⟩, ⟨areaIndex (0,3,9),true,(354993/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(351259/1000000)⟩, ⟨areaIndex (0,2,3),true,(78283/200000)⟩, ⟨areaIndex (0,1,8),true,(324081/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(15711/125000)⟩, ⟨areaIndex (0,5,8),true,(93839/1000000)⟩, ⟨areaIndex (3,8,9),true,(103387/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(602859/1000000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩, ⟨areaIndex (0,7,8),true,(3931/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[107, 104, 20],⟨areaIndex (2,4,5),true,(8227/25000)⟩⟩, .regular ⟨.polynomial 29,[100, 9, 92],⟨areaIndex (3,4,9),true,(289387/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 19, 92],⟨areaIndex (3,5,9),true,(38171/100000)⟩⟩, .regular ⟨.polynomial 23,[19, 93, 18],⟨areaIndex (5,8,9),true,(17211/50000)⟩⟩,
   .regular ⟨.polynomial 24,[130, 1, 123, 113, 62],⟨areaIndex (1,3,9),true,(10289/100000)⟩⟩, .regular ⟨.polynomial 1,[5, 102, 115, 104, 81],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[105, 3, 4, 103, 82],⟨areaIndex (3,8,9),true,(106863/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 137, 108, 13, 6, 140, 65],⟨areaIndex (0,4,7),true,(129779/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[128, 112, 108, 132, 124, 118, 30],⟨areaIndex (1,3,7),true,(13851/100000)⟩⟩, .regular ⟨.polynomial 27,[131, 6, 111, 128, 130, 106, 67],⟨areaIndex (1,8,9),true,(22977/200000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 116, 109],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩, .regular ⟨.polynomial 28,[110, 4, 102],⟨areaIndex (3,4,9),true,(292863/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(292863/1000000)⟩, ⟨areaIndex (2,3,4),true,(300007/1000000)⟩, ⟨areaIndex (1,8,9),true,(22977/200000)⟩,
   ⟨areaIndex (1,3,7),true,(13851/100000)⟩, ⟨areaIndex (0,4,7),true,(129779/1000000)⟩, ⟨areaIndex (3,8,9),true,(106863/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114007/1000000)⟩, ⟨areaIndex (1,3,9),true,(10289/100000)⟩, ⟨areaIndex (5,8,9),true,(17211/50000)⟩,
   ⟨areaIndex (3,5,9),true,(38171/100000)⟩, ⟨areaIndex (3,4,9),true,(289387/1000000)⟩, ⟨areaIndex (2,4,5),true,(8227/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [112, 33] ⟨areaIndex (2,4,7),true,(1887/20000)⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(699993/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13],⟨areaIndex (2,3,4),false,(16773/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[103, 6, 148, 27, 146, 16, 116],⟨areaIndex (4,5,7),true,(144961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[103, 132, 8, 28, 20, 142, 5],⟨areaIndex (2,3,7),true,(44101/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[104, 133, 9, 29, 20, 139, 123],⟨areaIndex (2,7,8),true,(65059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[105, 134, 10, 30, 20, 13, 6],⟨areaIndex (3,7,9),true,(11019/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[104, 0, 147, 152, 26, 116, 15],⟨areaIndex (5,7,8),true,(122869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[101, 4, 135, 136, 10, 111, 16],⟨areaIndex (7,8,9),true,(26657/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 120, 127, 15, 144, 12, 137],⟨areaIndex (1,7,8),true,(24827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[80, 81, 126, 5, 7, 98],⟨areaIndex (3,4,7),false,(281561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[32, 3, 5, 127, 164, 163, 28],⟨areaIndex (0,1,7),true,(128647/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128647/1000000)⟩, ⟨areaIndex (3,4,7),false,(281561/500000)⟩, ⟨areaIndex (1,7,8),true,(24827/250000)⟩,
   ⟨areaIndex (7,8,9),true,(26657/200000)⟩, ⟨areaIndex (5,7,8),true,(122869/1000000)⟩, ⟨areaIndex (3,7,9),true,(11019/62500)⟩,
   ⟨areaIndex (2,7,8),true,(65059/500000)⟩, ⟨areaIndex (2,3,7),true,(44101/250000)⟩, ⟨areaIndex (4,5,7),true,(144961/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(16773/25000)⟩, ⟨areaIndex (2,4,5),false,(699993/1000000)⟩, ⟨areaIndex (2,4,7),true,(1887/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[100, 118, 121, 123, 157, 16, 154],⟨areaIndex (0,7,8),true,(12357/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[101, 119, 122, 124, 14, 135],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[102, 120, 123, 125, 84, 12],⟨areaIndex (2,5,8),false,(301423/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[103, 121, 124, 126, 15, 24],⟨areaIndex (3,8,9),true,(107417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 120, 124, 127, 97, 159, 158],⟨areaIndex (0,5,8),true,(18769/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[72, 8, 119, 9, 166, 32, 164],⟨areaIndex (0,2,7),true,(64189/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 5, 8],⟨areaIndex (0,1,8),true,(326811/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 164, 14],⟨areaIndex (0,2,3),true,(198891/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 7, 14],⟨areaIndex (0,2,8),true,(44669/125000)⟩⟩, .regular ⟨.polynomial 18,[166, 161, 14],⟨areaIndex (0,3,9),true,(5661/15625)⟩⟩,
   .regular ⟨.polynomial 19,[150, 149, 18],⟨areaIndex (1,4,5),true,(330961/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 141, 134],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,4,5),true,(330961/1000000)⟩, ⟨areaIndex (0,3,9),true,(5661/15625)⟩,
   ⟨areaIndex (0,2,8),true,(44669/125000)⟩, ⟨areaIndex (0,2,3),true,(198891/500000)⟩, ⟨areaIndex (0,1,8),true,(326811/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(64189/500000)⟩, ⟨areaIndex (0,5,8),true,(18769/200000)⟩, ⟨areaIndex (3,8,9),true,(107417/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(301423/500000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩, ⟨areaIndex (0,7,8),true,(12357/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[23, 140, 20],⟨areaIndex (2,4,5),true,(332311/1000000)⟩⟩, .regular ⟨.polynomial 29,[136, 9, 128],⟨areaIndex (3,4,9),true,(293417/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 19, 128],⟨areaIndex (3,5,9),true,(389021/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 129, 18],⟨areaIndex (5,8,9),true,(174577/500000)⟩⟩,
   .regular ⟨.polynomial 24,[166, 1, 159, 149, 98],⟨areaIndex (1,3,9),true,(103833/1000000)⟩⟩, .regular ⟨.polynomial 25,[140, 2, 3, 138, 117],⟨areaIndex (3,8,9),true,(108669/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 172, 143, 12, 5, 175, 100],⟨areaIndex (0,4,7),true,(65619/500000)⟩⟩, .regular ⟨.polynomial 7,[163, 147, 143, 167, 159, 153, 29],⟨areaIndex (1,3,7),true,(138527/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[166, 5, 146, 163, 165, 141, 102],⟨areaIndex (1,8,9),true,(28957/250000)⟩⟩, .regular ⟨.polynomial 28,[144, 3, 136],⟨areaIndex (3,4,9),true,(294669/1000000)⟩⟩,
   .support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [146, 31] ⟨areaIndex (2,4,7),true,(96021/1000000)⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (2,4,5),false,(699991/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(699991/1000000)⟩, ⟨areaIndex (2,4,7),true,(96021/1000000)⟩, ⟨areaIndex (3,4,9),true,(294669/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(28957/250000)⟩, ⟨areaIndex (1,3,7),true,(138527/1000000)⟩, ⟨areaIndex (0,4,7),true,(65619/500000)⟩,
   ⟨areaIndex (3,8,9),true,(108669/1000000)⟩, ⟨areaIndex (1,3,9),true,(103833/1000000)⟩, ⟨areaIndex (5,8,9),true,(174577/500000)⟩,
   ⟨areaIndex (3,5,9),true,(389021/1000000)⟩, ⟨areaIndex (3,4,9),true,(293417/1000000)⟩, ⟨areaIndex (2,4,5),true,(332311/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(667689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[137, 5, 182, 25, 180, 14, 150],⟨areaIndex (4,5,7),true,(72793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[137, 166, 7, 26, 18, 176, 14],⟨areaIndex (2,3,7),true,(177961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[138, 167, 8, 27, 18, 173, 157],⟨areaIndex (2,7,8),true,(130993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[139, 168, 9, 28, 18, 11, 6],⟨areaIndex (3,7,9),true,(89461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[138, 0, 181, 186, 24, 150, 13],⟨areaIndex (5,7,8),true,(1929/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[135, 4, 169, 170, 9, 145, 14],⟨areaIndex (7,8,9),true,(134211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 154, 161, 29, 178, 11, 171],⟨areaIndex (1,7,8),true,(99341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[114, 115, 160, 5, 7, 132],⟨areaIndex (3,4,7),false,(280459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[30, 3, 5, 161, 198, 197, 26],⟨areaIndex (0,1,7),true,(129069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[134, 152, 155, 157, 191, 15, 188],⟨areaIndex (0,7,8),true,(6193/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[135, 153, 156, 158, 117, 11],⟨areaIndex (2,5,8),false,(120569/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(120569/200000)⟩, ⟨areaIndex (0,7,8),true,(6193/62500)⟩, ⟨areaIndex (0,1,7),true,(129069/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(280459/500000)⟩, ⟨areaIndex (1,7,8),true,(99341/1000000)⟩, ⟨areaIndex (7,8,9),true,(134211/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1929/15625)⟩, ⟨areaIndex (3,7,9),true,(89461/500000)⟩, ⟨areaIndex (2,7,8),true,(130993/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(177961/1000000)⟩, ⟨areaIndex (4,5,7),true,(72793/500000)⟩, ⟨areaIndex (2,3,4),false,(667689/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[136, 154, 157, 159, 14, 21],⟨areaIndex (3,8,9),true,(27217/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 153, 157, 160, 130, 192, 191],⟨areaIndex (0,5,8),true,(11731/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[105, 7, 152, 8, 199, 29, 197],⟨areaIndex (0,2,7),true,(32303/250000)⟩⟩, .regular ⟨.polynomial 15,[5, 4, 7],⟨areaIndex (0,1,8),true,(163749/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 197, 13],⟨areaIndex (0,2,3),true,(400173/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 6, 13],⟨areaIndex (0,2,8),true,(359293/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[199, 194, 13],⟨areaIndex (0,3,9),true,(182461/500000)⟩⟩, .regular ⟨.polynomial 19,[183, 182, 17],⟨areaIndex (1,4,5),true,(165793/500000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 172, 18],⟨areaIndex (2,4,5),true,(334607/1000000)⟩⟩, .regular ⟨.polynomial 29,[168, 8, 160],⟨areaIndex (3,4,9),true,(73717/250000)⟩⟩,
   .regular ⟨.polynomial 22,[129, 17, 160],⟨areaIndex (3,5,9),true,(391639/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 161, 16],⟨areaIndex (5,8,9),true,(350667/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(350667/1000000)⟩, ⟨areaIndex (3,5,9),true,(391639/1000000)⟩, ⟨areaIndex (3,4,9),true,(73717/250000)⟩,
   ⟨areaIndex (2,4,5),true,(334607/1000000)⟩, ⟨areaIndex (1,4,5),true,(165793/500000)⟩, ⟨areaIndex (0,3,9),true,(182461/500000)⟩,
   ⟨areaIndex (0,2,8),true,(359293/1000000)⟩, ⟨areaIndex (0,2,3),true,(400173/1000000)⟩, ⟨areaIndex (0,1,8),true,(163749/500000)⟩,
   ⟨areaIndex (0,2,7),true,(32303/250000)⟩, ⟨areaIndex (0,5,8),true,(11731/125000)⟩, ⟨areaIndex (3,8,9),true,(27217/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[198, 1, 191, 181, 130],⟨areaIndex (1,3,9),true,(10417/100000)⟩⟩, .regular ⟨.polynomial 25,[172, 2, 3, 170, 149],⟨areaIndex (3,8,9),true,(109317/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 204, 175, 11, 5, 207, 132],⟨areaIndex (0,4,7),true,(131857/1000000)⟩⟩, .regular ⟨.polynomial 27,[197, 4, 177, 194, 196, 172, 133],⟨areaIndex (1,8,9),true,(58083/500000)⟩⟩,
   .regular ⟨.polynomial 28,[175, 2, 167],⟨areaIndex (3,4,9),true,(295317/1000000)⟩⟩, .support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [177, 28] ⟨areaIndex (2,4,7),true,(96903/1000000)⟩,
   .regular ⟨.polynomial 14,[9],⟨areaIndex (2,3,4),false,(665393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[167, 35, 212, 21, 210, 11, 180],⟨areaIndex (4,5,7),true,(72871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[167, 196, 5, 22, 15, 206, 44],⟨areaIndex (2,3,7),true,(178439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[168, 197, 6, 23, 15, 203, 187],⟨areaIndex (2,7,8),true,(16409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[169, 198, 7, 24, 15, 9, 5],⟨areaIndex (3,7,9),true,(179773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[168, 0, 211, 216, 21, 180, 11],⟨areaIndex (5,7,8),true,(30909/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(30909/250000)⟩, ⟨areaIndex (3,7,9),true,(179773/1000000)⟩, ⟨areaIndex (2,7,8),true,(16409/125000)⟩,
   ⟨areaIndex (2,3,7),true,(178439/1000000)⟩, ⟨areaIndex (4,5,7),true,(72871/500000)⟩, ⟨areaIndex (2,3,4),false,(665393/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(96903/1000000)⟩, ⟨areaIndex (3,4,9),true,(295317/1000000)⟩, ⟨areaIndex (1,8,9),true,(58083/500000)⟩,
   ⟨areaIndex (0,4,7),true,(131857/1000000)⟩, ⟨areaIndex (3,8,9),true,(109317/1000000)⟩, ⟨areaIndex (1,3,9),true,(10417/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[165, 4, 199, 200, 8, 175, 12],⟨areaIndex (7,8,9),true,(16813/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 184, 191, 59, 208, 41, 201],⟨areaIndex (1,7,8),true,(99363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[144, 145, 190, 5, 7, 162],⟨areaIndex (3,4,7),false,(559431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 3, 5, 191, 228, 227, 23],⟨areaIndex (0,1,7),true,(5167/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[164, 182, 185, 187, 221, 13, 218],⟨areaIndex (0,7,8),true,(99187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[165, 183, 186, 188, 12, 18],⟨areaIndex (3,8,9),true,(27347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 182, 186, 189, 159, 221, 220],⟨areaIndex (0,5,8),true,(93851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[134, 6, 181, 7, 228, 25, 226],⟨areaIndex (0,2,7),true,(64739/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 3, 6],⟨areaIndex (0,1,8),true,(13109/40000)⟩⟩, .regular ⟨.polynomial 16,[1, 226, 12],⟨areaIndex (0,2,3),true,(400917/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 5, 12],⟨areaIndex (0,2,8),true,(359937/1000000)⟩⟩, .regular ⟨.polynomial 18,[228, 223, 12],⟨areaIndex (0,3,9),true,(365773/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(365773/1000000)⟩, ⟨areaIndex (0,2,8),true,(359937/1000000)⟩, ⟨areaIndex (0,2,3),true,(400917/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(13109/40000)⟩, ⟨areaIndex (0,2,7),true,(64739/500000)⟩, ⟨areaIndex (0,5,8),true,(93851/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(27347/250000)⟩, ⟨areaIndex (0,7,8),true,(99187/1000000)⟩, ⟨areaIndex (0,1,7),true,(5167/40000)⟩,
   ⟨areaIndex (3,4,7),false,(559431/1000000)⟩, ⟨areaIndex (1,7,8),true,(99363/1000000)⟩, ⟨areaIndex (7,8,9),true,(16813/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[212, 211, 16],⟨areaIndex (1,4,5),true,(165871/500000)⟩⟩, .regular ⟨.polynomial 21,[19, 201, 17],⟨areaIndex (2,4,5),true,(67129/200000)⟩⟩,
   .regular ⟨.polynomial 29,[197, 8, 189],⟨areaIndex (3,4,9),true,(73847/250000)⟩⟩, .regular ⟨.polynomial 22,[158, 16, 189],⟨areaIndex (3,5,9),true,(39249/100000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 190, 15],⟨areaIndex (5,8,9),true,(17557/50000)⟩⟩, .regular ⟨.polynomial 24,[227, 1, 220, 210, 159],⟨areaIndex (1,3,9),true,(2607/25000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 2, 3, 199, 178],⟨areaIndex (3,8,9),true,(21907/200000)⟩⟩, .regular ⟨.polynomial 26,[67, 233, 204, 11, 5, 236, 161],⟨areaIndex (0,4,7),true,(66047/500000)⟩⟩,
   .regular ⟨.polynomial 27,[226, 4, 206, 223, 225, 201, 162],⟨areaIndex (1,8,9),true,(29069/250000)⟩⟩, .regular ⟨.polynomial 28,[204, 2, 196],⟨areaIndex (3,4,9),true,(59107/200000)⟩⟩,
   .support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [206, 27] ⟨areaIndex (2,4,7),true,(97529/1000000)⟩, .regular ⟨.polynomial 14,[9],⟨areaIndex (2,3,4),false,(132871/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(132871/200000)⟩, ⟨areaIndex (2,4,7),true,(97529/1000000)⟩, ⟨areaIndex (3,4,9),true,(59107/200000)⟩,
   ⟨areaIndex (1,8,9),true,(29069/250000)⟩, ⟨areaIndex (0,4,7),true,(66047/500000)⟩, ⟨areaIndex (3,8,9),true,(21907/200000)⟩,
   ⟨areaIndex (1,3,9),true,(2607/25000)⟩, ⟨areaIndex (5,8,9),true,(17557/50000)⟩, ⟨areaIndex (3,5,9),true,(39249/100000)⟩,
   ⟨areaIndex (3,4,9),true,(73847/250000)⟩, ⟨areaIndex (2,4,5),true,(67129/200000)⟩, ⟨areaIndex (1,4,5),true,(165871/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[196, 64, 241, 20, 239, 11, 209],⟨areaIndex (4,5,7),true,(145781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[196, 225, 5, 21, 15, 235, 73],⟨areaIndex (2,3,7),true,(8929/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[197, 226, 6, 22, 15, 232, 216],⟨areaIndex (2,7,8),true,(26273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[198, 227, 7, 23, 15, 9, 5],⟨areaIndex (3,7,9),true,(180043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[197, 0, 240, 245, 21, 209, 11],⟨areaIndex (5,7,8),true,(123693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[194, 4, 228, 229, 8, 204, 12],⟨areaIndex (7,8,9),true,(134597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 213, 220, 88, 237, 70, 230],⟨areaIndex (1,7,8),true,(99373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[173, 174, 219, 5, 7, 191],⟨areaIndex (3,4,7),false,(34923/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[56, 3, 5, 220, 257, 256, 23],⟨areaIndex (0,1,7),true,(12921/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[193, 211, 214, 216, 250, 13, 247],⟨areaIndex (0,7,8),true,(3969/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[194, 212, 215, 217, 12, 18],⟨areaIndex (3,8,9),true,(109559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 211, 215, 218, 188, 250, 249],⟨areaIndex (0,5,8),true,(23463/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(23463/250000)⟩, ⟨areaIndex (3,8,9),true,(109559/1000000)⟩, ⟨areaIndex (0,7,8),true,(3969/40000)⟩,
   ⟨areaIndex (0,1,7),true,(12921/100000)⟩, ⟨areaIndex (3,4,7),false,(34923/62500)⟩, ⟨areaIndex (1,7,8),true,(99373/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(134597/1000000)⟩, ⟨areaIndex (5,7,8),true,(123693/1000000)⟩, ⟨areaIndex (3,7,9),true,(180043/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(26273/200000)⟩, ⟨areaIndex (2,3,7),true,(8929/50000)⟩, ⟨areaIndex (4,5,7),true,(145781/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[163, 6, 210, 7, 257, 25, 255],⟨areaIndex (0,2,7),true,(129567/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 3, 6],⟨areaIndex (0,1,8),true,(5122/15625)⟩⟩,
   .regular ⟨.polynomial 16,[1, 255, 12],⟨areaIndex (0,2,3),true,(401147/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 5, 12],⟨areaIndex (0,2,8),true,(360157/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[257, 252, 12],⟨areaIndex (0,3,9),true,(366043/1000000)⟩⟩, .regular ⟨.polynomial 19,[241, 240, 16],⟨areaIndex (1,4,5),true,(331781/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 230, 17],⟨areaIndex (2,4,5),true,(33631/100000)⟩⟩, .regular ⟨.polynomial 29,[226, 8, 218],⟨areaIndex (3,4,9),true,(295559/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[187, 16, 218],⟨areaIndex (3,5,9),true,(9819/25000)⟩⟩, .regular ⟨.polynomial 23,[16, 219, 15],⟨areaIndex (5,8,9),true,(35129/100000)⟩⟩,
   .regular ⟨.polynomial 24,[256, 1, 249, 239, 188],⟨areaIndex (1,3,9),true,(20863/200000)⟩⟩, .regular ⟨.polynomial 25,[230, 2, 3, 228, 207],⟨areaIndex (3,8,9),true,(21921/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(21921/200000)⟩, ⟨areaIndex (1,3,9),true,(20863/200000)⟩, ⟨areaIndex (5,8,9),true,(35129/100000)⟩,
   ⟨areaIndex (3,5,9),true,(9819/25000)⟩, ⟨areaIndex (3,4,9),true,(295559/1000000)⟩, ⟨areaIndex (2,4,5),true,(33631/100000)⟩,
   ⟨areaIndex (1,4,5),true,(331781/1000000)⟩, ⟨areaIndex (0,3,9),true,(366043/1000000)⟩, ⟨areaIndex (0,2,8),true,(360157/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(401147/1000000)⟩, ⟨areaIndex (0,1,8),true,(5122/15625)⟩, ⟨areaIndex (0,2,7),true,(129567/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[96, 262, 233, 11, 5, 265, 190],⟨areaIndex (0,4,7),true,(66107/500000)⟩⟩, .regular ⟨.polynomial 27,[255, 4, 235, 252, 254, 230, 191],⟨areaIndex (1,8,9),true,(116311/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[233, 2, 225],⟨areaIndex (3,4,9),true,(59121/200000)⟩⟩, .support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [235, 27] ⟨areaIndex (2,4,7),true,(24453/250000)⟩,
   .regular ⟨.polynomial 14,[9],⟨areaIndex (2,3,4),false,(66369/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[225, 93, 270, 20, 268, 11, 238],⟨areaIndex (4,5,7),true,(145793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[225, 254, 5, 21, 15, 264, 102],⟨areaIndex (2,3,7),true,(2791/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[226, 255, 6, 22, 15, 261, 245],⟨areaIndex (2,7,8),true,(131397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[227, 256, 7, 23, 15, 9, 5],⟨areaIndex (3,7,9),true,(180129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[226, 0, 269, 274, 21, 238, 11],⟨areaIndex (5,7,8),true,(123711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[223, 4, 257, 258, 8, 233, 12],⟨areaIndex (7,8,9),true,(67313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 242, 249, 117, 266, 99, 259],⟨areaIndex (1,7,8),true,(99379/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(99379/1000000)⟩, ⟨areaIndex (7,8,9),true,(67313/500000)⟩, ⟨areaIndex (5,7,8),true,(123711/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(180129/1000000)⟩, ⟨areaIndex (2,7,8),true,(131397/1000000)⟩, ⟨areaIndex (2,3,7),true,(2791/15625)⟩,
   ⟨areaIndex (4,5,7),true,(145793/1000000)⟩, ⟨areaIndex (2,3,4),false,(66369/100000)⟩, ⟨areaIndex (2,4,7),true,(24453/250000)⟩,
   ⟨areaIndex (3,4,9),true,(59121/200000)⟩, ⟨areaIndex (1,8,9),true,(116311/1000000)⟩, ⟨areaIndex (0,4,7),true,(66107/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[84, 2, 4, 248, 285, 284, 22],⟨areaIndex (0,1,7),true,(129223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[221, 239, 242, 244, 278, 12, 275],⟨areaIndex (0,7,8),true,(24811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[222, 240, 243, 245, 11, 17],⟨areaIndex (3,8,9),true,(109613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[190, 4, 237, 5, 284, 23, 282],⟨areaIndex (0,2,7),true,(129597/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 2, 4],⟨areaIndex (0,1,8),true,(163923/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 282, 10],⟨areaIndex (0,2,3),true,(401221/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 4, 10],⟨areaIndex (0,2,8),true,(180119/500000)⟩⟩, .regular ⟨.polynomial 18,[284, 279, 10],⟨areaIndex (0,3,9),true,(366129/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[268, 267, 14],⟨areaIndex (1,4,5),true,(331793/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 257, 15],⟨areaIndex (2,4,5),true,(67321/200000)⟩⟩,
   .regular ⟨.polynomial 29,[253, 7, 245],⟨areaIndex (3,4,9),true,(295613/1000000)⟩⟩, .regular ⟨.polynomial 22,[214, 14, 245],⟨areaIndex (3,5,9),true,(196423/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(196423/500000)⟩, ⟨areaIndex (3,4,9),true,(295613/1000000)⟩, ⟨areaIndex (2,4,5),true,(67321/200000)⟩,
   ⟨areaIndex (1,4,5),true,(331793/1000000)⟩, ⟨areaIndex (0,3,9),true,(366129/1000000)⟩, ⟨areaIndex (0,2,8),true,(180119/500000)⟩,
   ⟨areaIndex (0,2,3),true,(401221/1000000)⟩, ⟨areaIndex (0,1,8),true,(163923/500000)⟩, ⟨areaIndex (0,2,7),true,(129597/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(109613/1000000)⟩, ⟨areaIndex (0,7,8),true,(24811/250000)⟩, ⟨areaIndex (0,1,7),true,(129223/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[14, 246, 13],⟨areaIndex (5,8,9),true,(351337/1000000)⟩⟩, .regular ⟨.polynomial 24,[283, 1, 276, 266, 215],⟨areaIndex (1,3,9),true,(52163/500000)⟩⟩,
   .regular ⟨.polynomial 25,[257, 2, 3, 255, 234],⟨areaIndex (3,8,9),true,(27407/250000)⟩⟩, .regular ⟨.polynomial 26,[123, 289, 260, 11, 5, 292, 217],⟨areaIndex (0,4,7),true,(16533/125000)⟩⟩,
   .regular ⟨.polynomial 27,[282, 4, 262, 279, 281, 257, 218],⟨areaIndex (1,8,9),true,(58161/500000)⟩⟩, .regular ⟨.polynomial 28,[260, 2, 252],⟨areaIndex (3,4,9),true,(73907/250000)⟩⟩,
   .support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [262, 25] ⟨areaIndex (2,4,7),true,(97993/1000000)⟩, .regular ⟨.polynomial 14,[9],⟨areaIndex (2,3,4),false,(132679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[252, 120, 297, 19, 295, 11, 265],⟨areaIndex (4,5,7),true,(145797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[252, 281, 5, 20, 15, 291, 129],⟨areaIndex (2,3,7),true,(178639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[253, 282, 6, 21, 15, 288, 272],⟨areaIndex (2,7,8),true,(8213/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[254, 283, 7, 22, 15, 9, 5],⟨areaIndex (3,7,9),true,(180157/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(180157/1000000)⟩, ⟨areaIndex (2,7,8),true,(8213/62500)⟩, ⟨areaIndex (2,3,7),true,(178639/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(145797/1000000)⟩, ⟨areaIndex (2,3,4),false,(132679/200000)⟩, ⟨areaIndex (2,4,7),true,(97993/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(73907/250000)⟩, ⟨areaIndex (1,8,9),true,(58161/500000)⟩, ⟨areaIndex (0,4,7),true,(16533/125000)⟩,
   ⟨areaIndex (3,8,9),true,(27407/250000)⟩, ⟨areaIndex (1,3,9),true,(52163/500000)⟩, ⟨areaIndex (5,8,9),true,(351337/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[253, 0, 296, 301, 48, 265, 11],⟨areaIndex (5,7,8),true,(123717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[250, 4, 284, 285, 8, 260, 12],⟨areaIndex (7,8,9),true,(26927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 269, 276, 144, 293, 126, 286],⟨areaIndex (1,7,8),true,(49691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[229, 230, 275, 5, 7, 247],⟨areaIndex (3,4,7),false,(558163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[112, 3, 5, 276, 313, 312, 23],⟨areaIndex (0,1,7),true,(129229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[249, 267, 270, 272, 306, 13, 303],⟨areaIndex (0,7,8),true,(24813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[250, 268, 271, 273, 12, 18],⟨areaIndex (3,8,9),true,(10963/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 267, 271, 274, 244, 306, 305],⟨areaIndex (0,5,8),true,(93853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[219, 6, 266, 7, 313, 25, 311],⟨areaIndex (0,2,7),true,(16201/125000)⟩⟩, .regular ⟨.polynomial 15,[4, 3, 6],⟨areaIndex (0,1,8),true,(327863/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 311, 12],⟨areaIndex (0,2,3),true,(401247/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 5, 12],⟨areaIndex (0,2,8),true,(90067/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(90067/250000)⟩, ⟨areaIndex (0,2,3),true,(401247/1000000)⟩, ⟨areaIndex (0,1,8),true,(327863/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(16201/125000)⟩, ⟨areaIndex (0,5,8),true,(93853/1000000)⟩, ⟨areaIndex (3,8,9),true,(10963/100000)⟩,
   ⟨areaIndex (0,7,8),true,(24813/250000)⟩, ⟨areaIndex (0,1,7),true,(129229/1000000)⟩, ⟨areaIndex (3,4,7),false,(558163/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(49691/500000)⟩, ⟨areaIndex (7,8,9),true,(26927/200000)⟩, ⟨areaIndex (5,7,8),true,(123717/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 18,[313, 308, 12],⟨areaIndex (0,3,9),true,(366157/1000000)⟩⟩, .regular ⟨.polynomial 19,[297, 296, 16],⟨areaIndex (1,4,5),true,(331797/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 286, 17],⟨areaIndex (2,4,5),true,(33679/100000)⟩⟩, .regular ⟨.polynomial 29,[282, 8, 274],⟨areaIndex (3,4,9),true,(29563/100000)⟩⟩,
   .regular ⟨.polynomial 22,[243, 16, 274],⟨areaIndex (3,5,9),true,(196437/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 275, 15],⟨areaIndex (5,8,9),true,(43919/125000)⟩⟩,
   .regular ⟨.polynomial 24,[312, 1, 305, 295, 244],⟨areaIndex (1,3,9),true,(10433/100000)⟩⟩, .regular ⟨.polynomial 25,[286, 2, 3, 284, 263],⟨areaIndex (3,8,9),true,(21927/200000)⟩⟩,
   .regular ⟨.polynomial 26,[152, 318, 289, 11, 5, 321, 246],⟨areaIndex (0,4,7),true,(33073/250000)⟩⟩, .regular ⟨.polynomial 27,[311, 4, 291, 308, 310, 286, 247],⟨areaIndex (1,8,9),true,(4653/40000)⟩⟩,
   .regular ⟨.polynomial 28,[289, 2, 281],⟨areaIndex (3,4,9),true,(59127/200000)⟩⟩, .support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [291, 27] ⟨areaIndex (2,4,7),true,(49037/500000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(49037/500000)⟩, ⟨areaIndex (3,4,9),true,(59127/200000)⟩, ⟨areaIndex (1,8,9),true,(4653/40000)⟩,
   ⟨areaIndex (0,4,7),true,(33073/250000)⟩, ⟨areaIndex (3,8,9),true,(21927/200000)⟩, ⟨areaIndex (1,3,9),true,(10433/100000)⟩,
   ⟨areaIndex (5,8,9),true,(43919/125000)⟩, ⟨areaIndex (3,5,9),true,(196437/500000)⟩, ⟨areaIndex (3,4,9),true,(29563/100000)⟩,
   ⟨areaIndex (2,4,5),true,(33679/100000)⟩, ⟨areaIndex (1,4,5),true,(331797/1000000)⟩, ⟨areaIndex (0,3,9),true,(366157/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 14,[9],⟨areaIndex (2,3,4),false,(66321/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[281, 149, 326, 20, 324, 11, 294],⟨areaIndex (4,5,7),true,(145799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[281, 310, 5, 21, 15, 320, 158],⟨areaIndex (2,3,7),true,(35729/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[282, 311, 6, 22, 15, 317, 301],⟨areaIndex (2,7,8),true,(32853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[283, 312, 7, 23, 15, 9, 5],⟨areaIndex (3,7,9),true,(180167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[282, 0, 325, 330, 21, 294, 11],⟨areaIndex (5,7,8),true,(123719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[279, 4, 313, 314, 8, 289, 12],⟨areaIndex (7,8,9),true,(67319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[139, 1, 3, 303, 340, 339, 21],⟨areaIndex (0,1,7),true,(129231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[276, 294, 297, 299, 333, 11, 330],⟨areaIndex (0,7,8),true,(12407/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[277, 295, 298, 300, 10, 16],⟨areaIndex (3,8,9),true,(27409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[245, 3, 292, 4, 339, 22, 337],⟨areaIndex (0,2,7),true,(32403/250000)⟩⟩, .regular ⟨.polynomial 16,[0, 336, 8],⟨areaIndex (0,2,3),true,(401257/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(401257/1000000)⟩, ⟨areaIndex (0,2,7),true,(32403/250000)⟩, ⟨areaIndex (3,8,9),true,(27409/250000)⟩,
   ⟨areaIndex (0,7,8),true,(12407/125000)⟩, ⟨areaIndex (0,1,7),true,(129231/1000000)⟩, ⟨areaIndex (7,8,9),true,(67319/500000)⟩,
   ⟨areaIndex (5,7,8),true,(123719/1000000)⟩, ⟨areaIndex (3,7,9),true,(180167/1000000)⟩, ⟨areaIndex (2,7,8),true,(32853/250000)⟩,
   ⟨areaIndex (2,3,7),true,(35729/200000)⟩, ⟨areaIndex (4,5,7),true,(145799/1000000)⟩, ⟨areaIndex (2,3,4),false,(66321/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[1, 3, 8],⟨areaIndex (0,2,8),true,(9007/25000)⟩⟩, .regular ⟨.polynomial 18,[338, 333, 8],⟨areaIndex (0,3,9),true,(366167/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 310, 12],⟨areaIndex (2,4,5),true,(336873/1000000)⟩⟩, .regular ⟨.polynomial 29,[306, 5, 298],⟨areaIndex (3,4,9),true,(73909/250000)⟩⟩,
   .regular ⟨.polynomial 22,[267, 11, 298],⟨areaIndex (3,5,9),true,(98221/250000)⟩⟩, .regular ⟨.polynomial 23,[11, 299, 10],⟨areaIndex (5,8,9),true,(351357/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[336, 1, 329, 319, 268],⟨areaIndex (1,3,9),true,(104331/1000000)⟩⟩, .regular ⟨.polynomial 25,[310, 2, 3, 308, 287],⟨areaIndex (3,8,9),true,(109637/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[176, 342, 313, 9, 5, 345, 270],⟨areaIndex (0,4,7),true,(8269/62500)⟩⟩, .regular ⟨.polynomial 31,[338, 4, 318, 332, 334, 314, 271],⟨areaIndex (1,4,9),true,(70159/500000)⟩⟩,
   .regular ⟨.polynomial 27,[336, 5, 316, 333, 335, 311, 272],⟨areaIndex (1,8,9),true,(116327/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 23, 318, 315, 324, 21, 273],⟨areaIndex (4,7,9),true,(21647/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(21647/200000)⟩, ⟨areaIndex (1,8,9),true,(116327/1000000)⟩, ⟨areaIndex (1,4,9),true,(70159/500000)⟩,
   ⟨areaIndex (0,4,7),true,(8269/62500)⟩, ⟨areaIndex (3,8,9),true,(109637/1000000)⟩, ⟨areaIndex (1,3,9),true,(104331/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(351357/1000000)⟩, ⟨areaIndex (3,5,9),true,(98221/250000)⟩, ⟨areaIndex (3,4,9),true,(73909/250000)⟩,
   ⟨areaIndex (2,4,5),true,(336873/1000000)⟩, ⟨areaIndex (0,3,9),true,(366167/1000000)⟩, ⟨areaIndex (0,2,8),true,(9007/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[274, 294, 7],⟨areaIndex (2,5,9),false,(822439/1000000)⟩⟩, .regular ⟨.polynomial 28,[316, 5, 308],⟨areaIndex (3,4,9),true,(295637/1000000)⟩⟩,
   .support 30 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [318, 25] ⟨areaIndex (2,4,7),true,(24531/250000)⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (2,3,4),false,(663127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[307, 336, 7, 20, 16, 346, 184],⟨areaIndex (2,3,7),true,(178647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[308, 337, 8, 21, 16, 343, 327],⟨areaIndex (2,7,8),true,(65707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[309, 338, 9, 22, 16, 11, 4],⟨areaIndex (3,7,9),true,(18017/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[308, 0, 351, 356, 47, 320, 13],⟨areaIndex (5,7,8),true,(3093/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[305, 30, 339, 340, 9, 315, 14],⟨areaIndex (7,8,9),true,(134639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[283, 284, 329, 4, 5, 301],⟨areaIndex (3,4,7),false,(111599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[166, 2, 4, 330, 178, 332],⟨areaIndex (2,4,7),false,(434001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[303, 321, 324, 326, 9, 18],⟨areaIndex (3,8,9),true,(54819/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(54819/500000)⟩, ⟨areaIndex (2,4,7),false,(434001/1000000)⟩, ⟨areaIndex (3,4,7),false,(111599/200000)⟩,
   ⟨areaIndex (7,8,9),true,(134639/1000000)⟩, ⟨areaIndex (5,7,8),true,(3093/25000)⟩, ⟨areaIndex (3,7,9),true,(18017/100000)⟩,
   ⟨areaIndex (2,7,8),true,(65707/500000)⟩, ⟨areaIndex (2,3,7),true,(178647/1000000)⟩, ⟨areaIndex (2,3,4),false,(663127/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(24531/250000)⟩, ⟨areaIndex (3,4,9),true,(295637/1000000)⟩, ⟨areaIndex (2,5,9),false,(822439/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[303, 319, 0, 327, 8, 337],⟨areaIndex (2,3,8),false,(472939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, false⟩,[272, 4, 319, 5, 301, 320],⟨areaIndex (4,7,9),false,(517637/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(517637/1000000)⟩, ⟨areaIndex (2,3,8),false,(472939/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(10948274293/12500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(401257/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347702399/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(138527/1000000)⟩, ⟨areaIndex (1,4,5),false,(6587/10000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(70159/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,9),true,(60338656293/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(190295571297/200000000000)⟩, ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (2,3,4),false,(663127/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(472939/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(24531/250000)⟩,
   ⟨areaIndex (2,4,7),false,(434001/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),false,(822439/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,7),false,(111599/200000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(98221/250000)⟩,
   ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,7,9),true,(18017/100000)⟩, ⟨areaIndex (3,8,9),true,(54819/500000)⟩,
   ⟨areaIndex (4,5,7),true,(145799/1000000)⟩, ⟨areaIndex (4,5,7),false,(899329697/2000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (4,5,9),false,(3895386937/5000000000)⟩, ⟨areaIndex (4,7,9),true,(21647/200000)⟩,
   ⟨areaIndex (4,7,9),false,(517637/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(351357/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmmStage2
