module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(679507/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((110089/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(34989/62500)), ((212863/1000000),(699949/1000000)), ((14699/50000),(907/1000)), ((404557/1000000),(879669/1000000)), ((71/100),(1)), ((119863/1000000),(271819/500000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(155503989759/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,7,9),false,(625987461413/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,7),false,(271538915009/500000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(30795113493/62500000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(396385532237/500000000000)⟩, ⟨areaIndex (0,2,3),false,(880059596461/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(133029265209/200000000000)⟩,
   ⟨areaIndex (0,1,8),false,(367189902917/500000000000)⟩, ⟨areaIndex (0,1,4),false,(325492045353/500000000000)⟩, ⟨areaIndex (0,1,2),false,(263608625087/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(123607720499/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (155503989759/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (625987461413/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (271538915009/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (30795113493/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (396385532237/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (880059596461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (133029265209/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (367189902917/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (325492045353/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (263608625087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (123607720499/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 2 1 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 2 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 2 3 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 3 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 8 2 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 5 0 4 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 7 1 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 8 1 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 8 2 3 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 3 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 1 3 4 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 2 3 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,5,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,4,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,5,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (4,5,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[(1,2,8),(1,2,7)]), ((-1023/1000),[(1,2,8)]), ((-1023/1000),[(2,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 8) (c := 4) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(1,8,9),(1,7,9)]), ((1023/1000),[(1,8,9)]), ((-1023/1000),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 4) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-1156/625),[(1,2,3)]), ((1156/625),[(2,3,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 7) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 7) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(1,3,9),(1,7,9)]), ((1156/625),[(1,3,9)]), ((1156/625),[(3,7,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 7) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 7) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,2,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,4,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,5,9) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,2,3,4,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 4 0 3 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 4 3 5 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 5 1 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 7 2 3 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 7 8 1 3 5 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 9 0 2 3 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,3,5,7)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,5,7,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,5,7,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (5,7,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def terms72 : SignedPoly := [((1),[(1,2,7),(1,2,8)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 4) (d := 8) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms73 : SignedPoly := [((1),[(1,7,9),(1,8,9)]), ((1023/1000),[(1,7,9)]), ((-1023/1000),[(1,7,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 4) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms74 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation75 : Relation := .fan (5,8,9) 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 3 7 1 2 5 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 5 9 2 3 7 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 8 9 2 3 4 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (2,3,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,5,8,9)

def clause80 : Clause := [(relation80.index facts false).getD []]

def terms81 : SignedPoly := [((1),[(1,2,3),(2,3,8)]), ((-20164/15625),[(1,2,3)]), ((20164/15625),[(1,2,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 8)
        (c := 0) (d := 1) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation82 : Relation := .fan (2,3,4) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 1 7 2 3 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 9 2 3 4 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,3,5,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (3,5,8,9)

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (4,5,8,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((1),[(1,3,7),(3,7,9)]), ((-1023/1000),[(1,3,7)]), ((-1023/1000),[(1,7,9)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation90 : Relation := .fan (1,3,5) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (2,3,5) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (2,5,8) 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .fan (3,5,7) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨1,2,3,7,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,1,2,3,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 1 3 4 7 8 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 1 7 2 4 5 8

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 1 7 2 4 5 9

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 2 4 3 5 7 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 2 4 3 7 8 9

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 3 5 1 4 7 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 3 8 1 2 4 7

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 3 8 1 5 7 9

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 3 9 2 4 5 7

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 4 7 1 2 5 9

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 4 8 1 2 3 7

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 4 8 1 2 3 9

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 4 8 1 3 7 9

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 4 9 3 5 7 8

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .six 5 7 1 2 3 9

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .six 5 9 1 3 7 8

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 5 9 1 4 7 8

def clause122 : Clause := [(relation122.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   clause72_holds S hs,
   clause73_holds S hs,
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   clause81_holds S hs,
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hs,
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27],⟨areaIndex (7,8,9),false,(214257/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 27, 20],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 32, 21],⟨areaIndex (3,7,9),false,(442107/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 32, 21],⟨areaIndex (3,8,9),false,(442107/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 45, 48, 46, 9],⟨areaIndex (1,3,7),true,(69943/500000)⟩⟩, .regular ⟨.polynomial 4,[54, 41, 51, 42, 14],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 36, 1, 43, 13],⟨areaIndex (2,3,7),true,(124249/1000000)⟩⟩, .regular ⟨.polynomial 6,[58, 35, 51, 43, 10],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 35, 3, 37, 6],⟨areaIndex (1,3,8),true,(30867/250000)⟩⟩, .regular ⟨.polynomial 8,[4, 37, 1, 39, 16],⟨areaIndex (3,7,9),true,(135719/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[47, 37, 3, 39, 8],⟨areaIndex (2,3,8),true,(121153/1000000)⟩⟩, .regular ⟨.polynomial 10,[40, 1, 39, 38, 9],⟨areaIndex (3,8,9),true,(122851/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(122851/1000000)⟩, ⟨areaIndex (2,3,8),true,(121153/1000000)⟩, ⟨areaIndex (3,7,9),true,(135719/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(30867/250000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (2,3,7),true,(124249/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(69943/500000)⟩, ⟨areaIndex (3,8,9),false,(442107/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(442107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (7,8,9),false,(214257/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[78, 40, 71, 51, 19],⟨areaIndex (0,5,9),true,(100011/1000000)⟩⟩, .regular ⟨.polynomial 12,[62, 41, 57, 7, 16],⟨areaIndex (1,5,9),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 13,[58, 33, 0, 44, 15],⟨areaIndex (1,5,7),true,(32043/250000)⟩⟩, .regular ⟨.polynomial 14,[52, 34, 9, 45, 16],⟨areaIndex (2,5,7),true,(57711/500000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 35, 46, 38, 13],⟨areaIndex (4,5,7),true,(58689/500000)⟩⟩, .regular ⟨.polynomial 16,[74, 35, 69, 46, 13],⟨areaIndex (0,5,8),true,(58689/500000)⟩⟩,
   .regular ⟨.polynomial 17,[64, 46, 4, 54, 24],⟨areaIndex (2,5,9),true,(22107/200000)⟩⟩, .regular ⟨.polynomial 18,[63, 80, 47, 86, 11, 83, 32],⟨areaIndex (1,5,9),true,(80403/500000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 62, 50, 70, 4, 65, 25],⟨areaIndex (2,3,7),true,(188891/1000000)⟩⟩, .regular ⟨.polynomial 20,[49, 71, 2, 66, 57, 64, 24],⟨areaIndex (1,4,9),true,(131349/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 0, 41, 67, 50, 64, 27],⟨areaIndex (3,7,9),true,(193793/1000000)⟩⟩, .regular ⟨.polynomial 22,[51, 70, 4, 14, 59, 63, 26],⟨areaIndex (1,8,9),true,(26967/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(26967/250000)⟩, ⟨areaIndex (3,7,9),true,(193793/1000000)⟩, ⟨areaIndex (1,4,9),true,(131349/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(188891/1000000)⟩, ⟨areaIndex (1,5,9),true,(80403/500000)⟩, ⟨areaIndex (2,5,9),true,(22107/200000)⟩,
   ⟨areaIndex (0,5,8),true,(58689/500000)⟩, ⟨areaIndex (4,5,7),true,(58689/500000)⟩, ⟨areaIndex (2,5,7),true,(57711/500000)⟩,
   ⟨areaIndex (1,5,7),true,(32043/250000)⟩, ⟨areaIndex (1,5,9),true,(35667/250000)⟩, ⟨areaIndex (0,5,9),true,(100011/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[45, 83, 76, 57, 79, 53, 25],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 24,[76, 8, 62, 67, 74, 57, 32],⟨areaIndex (2,4,7),true,(102411/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[54, 68, 6, 58, 18, 9, 33],⟨areaIndex (4,7,9),true,(126343/1000000)⟩⟩, .regular ⟨.polynomial 26,[71, 48, 7, 58, 19, 52, 28],⟨areaIndex (1,4,8),true,(112923/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[65, 49, 9, 59, 64, 53, 29],⟨areaIndex (2,4,8),true,(10253/100000)⟩⟩, .regular ⟨.polynomial 28,[89, 48, 61, 16, 87, 53, 30],⟨areaIndex (0,4,7),true,(98017/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 49, 62, 10, 72, 58, 30],⟨areaIndex (1,3,7),true,(18001/100000)⟩⟩, .regular ⟨.polynomial 30,[34, 30, 12, 58, 67, 51, 59],⟨areaIndex (2,7,8),false,(270773/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[95, 90, 11],⟨areaIndex (0,2,3),true,(374891/1000000)⟩⟩, .regular ⟨.polynomial 32,[90, 8, 64],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 16, 63],⟨areaIndex (0,3,5),true,(151689/500000)⟩⟩, .regular ⟨.polynomial 34,[77, 20, 18],⟨areaIndex (1,4,5),true,(6771/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(6771/20000)⟩, ⟨areaIndex (0,3,5),true,(151689/500000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩,
   ⟨areaIndex (0,2,3),true,(374891/1000000)⟩, ⟨areaIndex (2,7,8),false,(270773/1000000)⟩, ⟨areaIndex (1,3,7),true,(18001/100000)⟩,
   ⟨areaIndex (0,4,7),true,(98017/1000000)⟩, ⟨areaIndex (2,4,8),true,(10253/100000)⟩, ⟨areaIndex (1,4,8),true,(112923/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(126343/1000000)⟩, ⟨areaIndex (2,4,7),true,(102411/1000000)⟩, ⟨areaIndex (0,4,8),true,(19123/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[25, 7, 67],⟨areaIndex (2,3,4),true,(316683/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 39, 65],⟨areaIndex (2,5,9),false,(765727/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 22, 21],⟨areaIndex (2,4,5),true,(335211/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 73, 59],⟨areaIndex (2,5,8),true,(150711/500000)⟩⟩,
   .regular ⟨.polynomial 39,[71, 28, 61],⟨areaIndex (3,4,9),true,(308851/1000000)⟩⟩, .regular ⟨.polynomial 40,[42, 18, 60],⟨areaIndex (3,5,7),false,(263657/500000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 15, 61],⟨areaIndex (4,5,9),true,(336721/1000000)⟩⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,2,7), areaIndex (2,7,8), (1023/1000)⟩ [11, 51] ⟨areaIndex (1,2,8),false,(577179/1000000)⟩,
   .support 43 ⟨areaIndex (1,8,9), areaIndex (1,7,9), areaIndex (7,8,9), (1023/1000)⟩ [43, 48] ⟨areaIndex (1,8,9),false,(276043/500000)⟩, .regular ⟨.polynomial 44,[78],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 44,[83],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 45,[10],⟨areaIndex (2,4,5),false,(683317/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(683317/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,8,9),false,(276043/500000)⟩, ⟨areaIndex (1,2,8),false,(577179/1000000)⟩, ⟨areaIndex (4,5,9),true,(336721/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(263657/500000)⟩, ⟨areaIndex (3,4,9),true,(308851/1000000)⟩, ⟨areaIndex (2,5,8),true,(150711/500000)⟩,
   ⟨areaIndex (2,4,5),true,(335211/1000000)⟩, ⟨areaIndex (2,5,9),false,(765727/1000000)⟩, ⟨areaIndex (2,3,4),true,(316683/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[9],⟨areaIndex (2,3,4),false,(664789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[65, 91, 19, 114, 111, 96, 20],⟨areaIndex (2,7,8),true,(120933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[66, 92, 20, 115, 102, 26, 71],⟨areaIndex (7,8,9),true,(12181/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,2, true⟩,[66, 89, 104, 116, 68, 7],⟨areaIndex (1,2,7),false,(3111/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[67, 90, 105, 117, 108, 16, 77],⟨areaIndex (4,5,7),true,(24819/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,9, true⟩,[65, 3, 106, 116, 67, 99, 8],⟨areaIndex (1,7,9),false,(281473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[61, 84, 39, 23, 100, 90, 35],⟨areaIndex (2,7,9),true,(96187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[60, 2, 40, 97, 106, 18, 92],⟨areaIndex (2,3,7),true,(217391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[61, 3, 41, 98, 103, 27, 16],⟨areaIndex (2,7,8),true,(123309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[62, 4, 42, 99, 49, 16, 85],⟨areaIndex (3,7,9),true,(243379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 89, 29, 47, 106, 27, 100],⟨areaIndex (1,7,8),true,(106419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[13, 89, 43, 3, 10, 12],⟨areaIndex (3,4,7),false,(98839/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(98839/200000)⟩, ⟨areaIndex (1,7,8),true,(106419/1000000)⟩, ⟨areaIndex (3,7,9),true,(243379/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(123309/1000000)⟩, ⟨areaIndex (2,3,7),true,(217391/1000000)⟩, ⟨areaIndex (2,7,9),true,(96187/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(281473/500000)⟩, ⟨areaIndex (4,5,7),true,(24819/200000)⟩, ⟨areaIndex (1,2,7),false,(3111/6250)⟩,
   ⟨areaIndex (7,8,9),true,(12181/100000)⟩, ⟨areaIndex (2,7,8),true,(120933/1000000)⟩, ⟨areaIndex (2,3,4),false,(664789/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 83, 87, 91, 25, 116, 114],⟨areaIndex (0,5,8),true,(132589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[19, 81, 88, 90, 105, 30],⟨areaIndex (1,3,8),true,(30829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[20, 82, 89, 91, 90, 4],⟨areaIndex (3,8,9),true,(165321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[64, 82, 5, 93, 30, 127, 124],⟨areaIndex (0,2,7),true,(125201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,3, true⟩,[65, 83, 6, 94, 71, 56],⟨areaIndex (1,3,7),false,(491897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[66, 84, 7, 95, 19, 101],⟨areaIndex (2,3,7),false,(230341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,4, true⟩,[67, 85, 8, 96, 29, 18, 101],⟨areaIndex (2,4,7),false,(303033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[68, 86, 9, 97, 104, 48],⟨areaIndex (2,5,7),true,(2929/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[69, 87, 10, 98, 69],⟨areaIndex (3,5,7),false,(14929/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[70, 88, 11, 99, 102, 26],⟨areaIndex (4,5,7),true,(6301/50000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1156/625)⟩ [4, 18] ⟨areaIndex (1,2,3),false,(63031/100000)⟩, .support 47 ⟨areaIndex (1,3,9), areaIndex (1,7,9), areaIndex (3,7,9), (1156/625)⟩ [68, 17] ⟨areaIndex (1,3,9),false,(635541/1000000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),false,(635541/1000000)⟩, ⟨areaIndex (1,2,3),false,(63031/100000)⟩, ⟨areaIndex (4,5,7),true,(6301/50000)⟩,
   ⟨areaIndex (3,5,7),false,(14929/31250)⟩, ⟨areaIndex (2,5,7),true,(2929/25000)⟩, ⟨areaIndex (2,4,7),false,(303033/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(230341/500000)⟩, ⟨areaIndex (1,3,7),false,(491897/1000000)⟩, ⟨areaIndex (0,2,7),true,(125201/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(165321/1000000)⟩, ⟨areaIndex (1,3,8),true,(30829/200000)⟩, ⟨areaIndex (0,5,8),true,(132589/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[13, 99],⟨areaIndex (1,3,5),true,(706269/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 100],⟨areaIndex (2,3,5),true,(723159/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[101, 23],⟨areaIndex (3,5,9),true,(36083/50000)⟩⟩, .regular ⟨.polynomial 50,[11, 133, 19],⟨areaIndex (0,2,3),true,(54449/125000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 46, 50],⟨areaIndex (0,2,4),true,(325629/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 130, 20],⟨areaIndex (0,2,8),true,(34151/100000)⟩⟩,
   .regular ⟨.polynomial 53,[135, 17, 107],⟨areaIndex (0,3,5),true,(318589/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 51, 110],⟨areaIndex (1,3,4),true,(90017/250000)⟩⟩,
   .regular ⟨.polynomial 55,[54, 12, 10],⟨areaIndex (2,4,5),true,(345591/1000000)⟩⟩, .regular ⟨.polynomial 56,[112, 18, 102],⟨areaIndex (3,4,9),true,(351321/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 55, 101],⟨areaIndex (4,5,9),true,(345363/1000000)⟩⟩, .regular ⟨.polynomial 4,[132, 119, 129, 9, 45],⟨areaIndex (1,2,3),true,(793/8000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(793/8000)⟩, ⟨areaIndex (4,5,9),true,(345363/1000000)⟩, ⟨areaIndex (3,4,9),true,(351321/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(345591/1000000)⟩, ⟨areaIndex (1,3,4),true,(90017/250000)⟩, ⟨areaIndex (0,3,5),true,(318589/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(34151/100000)⟩, ⟨areaIndex (0,2,4),true,(325629/1000000)⟩, ⟨areaIndex (0,2,3),true,(54449/125000)⟩,
   ⟨areaIndex (3,5,9),true,(36083/50000)⟩, ⟨areaIndex (2,3,5),true,(723159/1000000)⟩, ⟨areaIndex (1,3,5),true,(706269/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[133, 120, 130, 10, 13],⟨areaIndex (2,5,9),true,(120421/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 10, 12, 121, 39],⟨areaIndex (1,3,9),true,(151287/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 113, 55, 115, 17],⟨areaIndex (1,3,8),true,(172533/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 114, 31, 116, 18],⟨areaIndex (2,3,8),true,(91549/500000)⟩⟩,
   .regular ⟨.polynomial 10,[117, 30, 13, 115, 19],⟨areaIndex (3,8,9),true,(37573/200000)⟩⟩, .regular ⟨.polynomial 58,[155, 15, 10, 138, 96],⟨areaIndex (0,2,5),true,(24461/250000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 15, 11, 5, 44],⟨areaIndex (0,5,9),true,(30037/250000)⟩⟩, .regular ⟨.polynomial 12,[140, 16, 18, 6, 45],⟨areaIndex (1,5,9),true,(83883/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 111, 0, 122, 93],⟨areaIndex (1,5,7),true,(5527/40000)⟩⟩, .regular ⟨.polynomial 14,[19, 112, 8, 123, 94],⟨areaIndex (2,5,7),true,(123879/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[29, 27, 136, 38, 126],⟨areaIndex (1,2,7),false,(230903/500000)⟩⟩, .regular ⟨.polynomial 15,[127, 114, 125, 68, 92],⟨areaIndex (4,5,7),true,(6921/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(6921/50000)⟩, ⟨areaIndex (1,2,7),false,(230903/500000)⟩, ⟨areaIndex (2,5,7),true,(123879/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(5527/40000)⟩, ⟨areaIndex (1,5,9),true,(83883/500000)⟩, ⟨areaIndex (0,5,9),true,(30037/250000)⟩,
   ⟨areaIndex (0,2,5),true,(24461/250000)⟩, ⟨areaIndex (3,8,9),true,(37573/200000)⟩, ⟨areaIndex (2,3,8),true,(91549/500000)⟩,
   ⟨areaIndex (1,3,8),true,(172533/1000000)⟩, ⟨areaIndex (1,3,9),true,(151287/1000000)⟩, ⟨areaIndex (2,5,9),true,(120421/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[142, 21, 4, 132, 24],⟨areaIndex (2,5,9),true,(130151/1000000)⟩⟩, .regular ⟨.polynomial 61,[133, 70, 42, 15, 94],⟨areaIndex (2,4,9),true,(25753/250000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 69, 127, 21, 155, 17, 49],⟨areaIndex (0,5,8),true,(28607/200000)⟩⟩, .regular ⟨.polynomial 63,[129, 70, 126, 18, 128, 73, 50],⟨areaIndex (5,7,8),true,(52851/500000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 6, 132, 149, 142, 26, 52],⟨areaIndex (1,3,7),true,(201671/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 5, 27, 143, 150, 133, 108],⟨areaIndex (2,4,7),true,(107983/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 0, 5, 134, 138, 6, 56],⟨areaIndex (4,7,9),true,(28029/200000)⟩⟩, .regular ⟨.polynomial 26,[30, 124, 11, 134, 17, 128, 104],⟨areaIndex (1,4,8),true,(14641/125000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 125, 7, 135, 140, 129, 105],⟨areaIndex (2,4,8),true,(54051/500000)⟩⟩, .regular ⟨.polynomial 28,[71, 124, 137, 14, 163, 22, 106],⟨areaIndex (0,4,7),true,(56399/500000)⟩⟩,
   .regular ⟨.polynomial 66,[113, 105, 14, 133, 20, 6, 31],⟨areaIndex (1,7,8),false,(125099/500000)⟩⟩, .regular ⟨.polynomial 30,[32, 50, 10, 134, 143, 7, 61],⟨areaIndex (7,8,9),true,(61147/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(61147/500000)⟩, ⟨areaIndex (1,7,8),false,(125099/500000)⟩, ⟨areaIndex (0,4,7),true,(56399/500000)⟩,
   ⟨areaIndex (2,4,8),true,(54051/500000)⟩, ⟨areaIndex (1,4,8),true,(14641/125000)⟩, ⟨areaIndex (4,7,9),true,(28029/200000)⟩,
   ⟨areaIndex (2,4,7),true,(107983/1000000)⟩, ⟨areaIndex (1,3,7),true,(201671/1000000)⟩, ⟨areaIndex (5,7,8),true,(52851/500000)⟩,
   ⟨areaIndex (0,5,8),true,(28607/200000)⟩, ⟨areaIndex (2,4,9),true,(25753/250000)⟩, ⟨areaIndex (2,5,9),true,(130151/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[62, 107, 11, 135, 144, 8, 33],⟨areaIndex (2,7,8),false,(23889/100000)⟩⟩, .regular ⟨.polynomial 67,[33, 128, 30, 54, 19, 51, 63],⟨areaIndex (0,7,9),true,(1636/15625)⟩⟩,
   .regular ⟨.polynomial 68,[168, 120, 41],⟨areaIndex (0,3,5),false,(17549/20000)⟩⟩, .regular ⟨.polynomial 33,[168, 12, 140],⟨areaIndex (0,3,5),true,(65807/200000)⟩⟩,
   .regular ⟨.polynomial 69,[19, 53, 12],⟨areaIndex (1,5,8),true,(43787/125000)⟩⟩, .regular ⟨.polynomial 35,[25, 8, 144],⟨areaIndex (2,3,4),true,(1921/5000)⟩⟩,
   .regular ⟨.polynomial 36,[68, 116, 39],⟨areaIndex (2,5,9),false,(679663/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 21, 19],⟨areaIndex (2,4,5),true,(185141/500000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 59, 16],⟨areaIndex (2,5,8),true,(35289/100000)⟩⟩, .regular ⟨.polynomial 39,[148, 28, 138],⟨areaIndex (3,4,9),true,(74773/200000)⟩⟩,
   .regular ⟨.polynomial 70,[147, 145, 18],⟨areaIndex (3,5,7),true,(145851/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 120, 138],⟨areaIndex (3,7,9),false,(85881/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(85881/200000)⟩, ⟨areaIndex (3,5,7),true,(145851/500000)⟩, ⟨areaIndex (3,4,9),true,(74773/200000)⟩,
   ⟨areaIndex (2,5,8),true,(35289/100000)⟩, ⟨areaIndex (2,4,5),true,(185141/500000)⟩, ⟨areaIndex (2,5,9),false,(679663/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1921/5000)⟩, ⟨areaIndex (1,5,8),true,(43787/125000)⟩, ⟨areaIndex (0,3,5),true,(65807/200000)⟩,
   ⟨areaIndex (0,3,5),false,(17549/20000)⟩, ⟨areaIndex (0,7,9),true,(1636/15625)⟩, ⟨areaIndex (2,7,8),false,(23889/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[24, 17, 139],⟨areaIndex (4,5,9),true,(74313/200000)⟩⟩, .regular ⟨.polynomial 71,[21, 140, 13],⟨areaIndex (5,8,9),true,(80249/250000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (1,2,7), areaIndex (2,7,8), (1023/1000)⟩ [13, 27] ⟨areaIndex (1,2,8),false,(435473/1000000)⟩, .support 72 ⟨areaIndex (1,2,7), areaIndex (1,2,8), areaIndex (1,7,8), (1023/1000)⟩ [16, 0] ⟨areaIndex (1,2,7),false,(108911/250000)⟩,
   .support 43 ⟨areaIndex (1,8,9), areaIndex (1,7,9), areaIndex (7,8,9), (1023/1000)⟩ [123, 70] ⟨areaIndex (1,8,9),false,(238217/500000)⟩, .support 73 ⟨areaIndex (1,7,9), areaIndex (1,8,9), areaIndex (1,7,8), (1023/1000)⟩ [18, 0] ⟨areaIndex (1,7,9),false,(468293/1000000)⟩,
   .regular ⟨.polynomial 74,[42],⟨areaIndex (1,2,5),true,(793/8000)⟩⟩, .regular ⟨.polynomial 45,[13],⟨areaIndex (2,4,5),false,(3079/5000)⟩⟩,
   .regular ⟨.polynomial 45,[12],⟨areaIndex (2,3,4),false,(314859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[18, 158, 30, 186, 196, 45, 2],⟨areaIndex (1,2,8),true,(94647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[141, 72, 20, 188, 197, 46, 176],⟨areaIndex (1,2,7),true,(46907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[138, 12, 38, 30, 177, 167, 34],⟨areaIndex (2,7,9),true,(50283/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(50283/500000)⟩, ⟨areaIndex (1,2,7),true,(46907/500000)⟩, ⟨areaIndex (1,2,8),true,(94647/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(314859/500000)⟩, ⟨areaIndex (2,4,5),false,(3079/5000)⟩, ⟨areaIndex (1,2,5),true,(793/8000)⟩,
   ⟨areaIndex (1,7,9),false,(468293/1000000)⟩, ⟨areaIndex (1,8,9),false,(238217/500000)⟩, ⟨areaIndex (1,2,7),false,(108911/250000)⟩,
   ⟨areaIndex (1,2,8),false,(435473/1000000)⟩, ⟨areaIndex (5,8,9),true,(80249/250000)⟩, ⟨areaIndex (4,5,9),true,(74313/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[139, 161, 19, 45, 178, 168, 35],⟨areaIndex (2,8,9),true,(99473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[138, 37, 40, 175, 49, 19, 59],⟨areaIndex (2,3,7),true,(60609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[139, 38, 41, 176, 4, 29, 17],⟨areaIndex (2,7,8),true,(132709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[140, 39, 42, 177, 49, 17, 60],⟨areaIndex (3,7,9),true,(137277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 167, 31, 48, 5, 35, 178],⟨areaIndex (1,7,8),true,(4471/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[9, 41, 43, 35, 4, 158, 15],⟨areaIndex (7,8,9),true,(26887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[69, 38, 165, 167, 65, 37],⟨areaIndex (1,3,8),true,(176749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[70, 39, 166, 168, 64, 3],⟨areaIndex (3,8,9),true,(96967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,3, true⟩,[141, 159, 4, 21, 147, 54],⟨areaIndex (1,3,7),false,(14627/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[142, 160, 5, 22, 95, 177],⟨areaIndex (2,3,7),false,(11127/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,4, true⟩,[143, 161, 6, 23, 28, 14, 44],⟨areaIndex (2,4,7),false,(30501/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[144, 162, 7, 24, 69, 46],⟨areaIndex (2,5,7),true,(32311/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(32311/250000)⟩, ⟨areaIndex (2,4,7),false,(30501/125000)⟩, ⟨areaIndex (2,3,7),false,(11127/25000)⟩,
   ⟨areaIndex (1,3,7),false,(14627/31250)⟩, ⟨areaIndex (3,8,9),true,(96967/500000)⟩, ⟨areaIndex (1,3,8),true,(176749/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(26887/200000)⟩, ⟨areaIndex (1,7,8),true,(4471/40000)⟩, ⟨areaIndex (3,7,9),true,(137277/500000)⟩,
   ⟨areaIndex (2,7,8),true,(132709/1000000)⟩, ⟨areaIndex (2,3,7),true,(60609/250000)⟩, ⟨areaIndex (2,8,9),true,(99473/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[145, 163, 8, 25, 145],⟨areaIndex (3,5,7),false,(446553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[146, 164, 9, 26, 178, 24],⟨areaIndex (4,5,7),true,(143759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[147, 24, 6, 175, 34, 55],⟨areaIndex (0,5,8),true,(143461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[148, 25, 7, 176, 148],⟨areaIndex (5,8,9),false,(527173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[0, 10, 167, 48, 58, 70, 209],⟨areaIndex (0,2,7),true,(5523/40000)⟩⟩, .support 46 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1156/625)⟩ [7, 25] ⟨areaIndex (1,2,3),false,(582211/1000000)⟩,
   .support 47 ⟨areaIndex (1,3,9), areaIndex (1,7,9), areaIndex (3,7,9), (1156/625)⟩ [30, 24] ⟨areaIndex (1,3,9),false,(574983/1000000)⟩, .regular ⟨.polynomial 48,[14, 178],⟨areaIndex (1,3,5),true,(5693/8000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 179],⟨areaIndex (2,3,5),true,(732559/1000000)⟩⟩, .regular ⟨.polynomial 0,[180, 15],⟨areaIndex (3,5,9),true,(146857/200000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 212, 20],⟨areaIndex (0,2,3),true,(473511/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 49, 53],⟨areaIndex (0,2,4),true,(44857/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(44857/125000)⟩, ⟨areaIndex (0,2,3),true,(473511/1000000)⟩, ⟨areaIndex (3,5,9),true,(146857/200000)⟩,
   ⟨areaIndex (2,3,5),true,(732559/1000000)⟩, ⟨areaIndex (1,3,5),true,(5693/8000)⟩, ⟨areaIndex (1,3,9),false,(574983/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(582211/1000000)⟩, ⟨areaIndex (0,2,7),true,(5523/40000)⟩, ⟨areaIndex (5,8,9),false,(527173/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(143461/1000000)⟩, ⟨areaIndex (4,5,7),true,(143759/1000000)⟩, ⟨areaIndex (3,5,7),false,(446553/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[213, 9, 185],⟨areaIndex (0,3,5),true,(329461/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 53, 188],⟨areaIndex (1,3,4),true,(386877/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[56, 14, 12],⟨areaIndex (2,4,5),true,(190493/500000)⟩⟩, .regular ⟨.polynomial 56,[190, 19, 180],⟨areaIndex (3,4,9),true,(189967/500000)⟩⟩,
   .regular ⟨.polynomial 75,[60, 179, 22],⟨areaIndex (5,8,9),true,(333137/1000000)⟩⟩, .regular ⟨.polynomial 4,[34, 197, 207, 8, 46],⟨areaIndex (1,2,3),true,(113801/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 198, 208, 9, 12],⟨areaIndex (2,5,9),true,(132849/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 9, 11, 199, 117],⟨areaIndex (1,3,9),true,(165097/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 191, 63, 193, 19],⟨areaIndex (1,3,8),true,(47551/250000)⟩⟩, .regular ⟨.polynomial 9,[12, 192, 31, 194, 20],⟨areaIndex (2,3,8),true,(101527/500000)⟩⟩,
   .regular ⟨.polynomial 10,[195, 30, 12, 193, 21],⟨areaIndex (3,8,9),true,(105051/500000)⟩⟩, .regular ⟨.polynomial 58,[233, 14, 10, 40, 174],⟨areaIndex (0,2,5),true,(50893/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(50893/500000)⟩, ⟨areaIndex (3,8,9),true,(105051/500000)⟩, ⟨areaIndex (2,3,8),true,(101527/500000)⟩,
   ⟨areaIndex (1,3,8),true,(47551/250000)⟩, ⟨areaIndex (1,3,9),true,(165097/1000000)⟩, ⟨areaIndex (2,5,9),true,(132849/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(113801/1000000)⟩, ⟨areaIndex (5,8,9),true,(333137/1000000)⟩, ⟨areaIndex (3,4,9),true,(189967/500000)⟩,
   ⟨areaIndex (2,4,5),true,(190493/500000)⟩, ⟨areaIndex (1,3,4),true,(386877/1000000)⟩, ⟨areaIndex (0,3,5),true,(329461/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[41, 14, 16, 5, 122],⟨areaIndex (1,5,9),true,(184481/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 188, 0, 50, 170],⟨areaIndex (1,5,7),true,(73697/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 189, 7, 51, 171],⟨areaIndex (2,5,7),true,(26257/200000)⟩⟩, .regular ⟨.polynomial 60,[30, 28, 213, 37, 203],⟨areaIndex (1,2,7),false,(82137/250000)⟩⟩,
   .regular ⟨.polynomial 15,[204, 191, 53, 69, 52],⟨areaIndex (4,5,7),true,(38907/250000)⟩⟩, .regular ⟨.polynomial 17,[219, 19, 4, 209, 22],⟨areaIndex (2,5,9),true,(37151/250000)⟩⟩,
   .regular ⟨.polynomial 61,[210, 71, 42, 14, 54],⟨areaIndex (2,4,9),true,(29833/250000)⟩⟩, .regular ⟨.polynomial 62,[18, 70, 204, 19, 232, 16, 46],⟨areaIndex (0,5,8),true,(165821/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[57, 71, 203, 17, 205, 74, 47],⟨areaIndex (5,7,8),true,(122289/1000000)⟩⟩, .regular ⟨.polynomial 64,[19, 6, 209, 50, 219, 24, 49],⟨areaIndex (1,3,7),true,(238023/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[51, 42, 4, 0, 224, 59, 36],⟨areaIndex (1,5,9),true,(201569/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 6, 26, 221, 52, 211, 186],⟨areaIndex (2,4,7),true,(114621/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(114621/1000000)⟩, ⟨areaIndex (1,5,9),true,(201569/1000000)⟩, ⟨areaIndex (1,3,7),true,(238023/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(122289/1000000)⟩, ⟨areaIndex (0,5,8),true,(165821/1000000)⟩, ⟨areaIndex (2,4,9),true,(29833/250000)⟩,
   ⟨areaIndex (2,5,9),true,(37151/250000)⟩, ⟨areaIndex (4,5,7),true,(38907/250000)⟩, ⟨areaIndex (1,2,7),false,(82137/250000)⟩,
   ⟨areaIndex (2,5,7),true,(26257/200000)⟩, ⟨areaIndex (1,5,7),true,(73697/500000)⟩, ⟨areaIndex (1,5,9),true,(184481/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 65,[26, 0, 6, 212, 216, 7, 134],⟨areaIndex (4,7,9),true,(154463/1000000)⟩⟩, .regular ⟨.polynomial 26,[29, 202, 2, 212, 17, 206, 182],⟨areaIndex (1,4,8),true,(123179/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[29, 203, 8, 213, 218, 207, 183],⟨areaIndex (2,4,8),true,(27821/250000)⟩⟩, .regular ⟨.polynomial 77,[210, 9, 48, 29, 17, 202, 35],⟨areaIndex (2,3,7),true,(246883/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[191, 183, 5, 211, 20, 7, 30],⟨areaIndex (1,7,8),false,(235897/1000000)⟩⟩, .regular ⟨.polynomial 30,[31, 50, 11, 212, 221, 8, 139],⟨areaIndex (7,8,9),true,(67607/500000)⟩⟩,
   .regular ⟨.polynomial 30,[140, 185, 12, 213, 222, 9, 32],⟨areaIndex (2,7,8),false,(28793/125000)⟩⟩, .regular ⟨.polynomial 67,[32, 206, 30, 55, 19, 51, 141],⟨areaIndex (0,7,9),true,(28973/250000)⟩⟩,
   .regular ⟨.polynomial 78,[59, 187, 8, 21, 4, 209, 220],⟨areaIndex (2,8,9),false,(15749/50000)⟩⟩, .regular ⟨.polynomial 68,[247, 199, 44],⟨areaIndex (0,3,5),false,(33851/40000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 53, 13],⟨areaIndex (1,5,8),true,(190729/500000)⟩⟩, .regular ⟨.polynomial 35,[25, 8, 222],⟨areaIndex (2,3,4),true,(203669/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(203669/500000)⟩, ⟨areaIndex (1,5,8),true,(190729/500000)⟩, ⟨areaIndex (0,3,5),false,(33851/40000)⟩,
   ⟨areaIndex (2,8,9),false,(15749/50000)⟩, ⟨areaIndex (0,7,9),true,(28973/250000)⟩, ⟨areaIndex (2,7,8),false,(28793/125000)⟩,
   ⟨areaIndex (7,8,9),true,(67607/500000)⟩, ⟨areaIndex (1,7,8),false,(235897/1000000)⟩, ⟨areaIndex (2,3,7),true,(246883/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(27821/250000)⟩, ⟨areaIndex (1,4,8),true,(123179/1000000)⟩, ⟨areaIndex (4,7,9),true,(154463/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 79,[146, 26, 221],⟨areaIndex (2,5,8),false,(305473/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 22, 20],⟨areaIndex (2,4,5),true,(200767/500000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 59, 17],⟨areaIndex (2,5,8),true,(386283/1000000)⟩⟩, .regular ⟨.polynomial 80,[2, 6, 34],⟨areaIndex (2,5,9),false,(592789/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[227, 29, 217],⟨areaIndex (3,4,9),true,(198051/500000)⟩⟩, .regular ⟨.polynomial 70,[226, 224, 20],⟨areaIndex (3,5,7),true,(308289/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 199, 217],⟨areaIndex (3,7,9),false,(206409/500000)⟩⟩, .regular ⟨.polynomial 41,[26, 18, 218],⟨areaIndex (4,5,9),true,(403091/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[23, 219, 14],⟨areaIndex (5,8,9),true,(350503/1000000)⟩⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,2,7), areaIndex (2,7,8), (1023/1000)⟩ [14, 29] ⟨areaIndex (1,2,8),false,(339321/1000000)⟩,
   .support 43 ⟨areaIndex (1,8,9), areaIndex (1,7,9), areaIndex (7,8,9), (1023/1000)⟩ [201, 76] ⟨areaIndex (1,8,9),false,(395137/1000000)⟩, .support 73 ⟨areaIndex (1,7,9), areaIndex (1,8,9), areaIndex (1,7,8), (1023/1000)⟩ [18, 0] ⟨areaIndex (1,7,9),false,(96089/250000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(96089/250000)⟩, ⟨areaIndex (1,8,9),false,(395137/1000000)⟩, ⟨areaIndex (1,2,8),false,(339321/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(350503/1000000)⟩, ⟨areaIndex (4,5,9),true,(403091/1000000)⟩, ⟨areaIndex (3,7,9),false,(206409/500000)⟩,
   ⟨areaIndex (3,5,7),true,(308289/1000000)⟩, ⟨areaIndex (3,4,9),true,(198051/500000)⟩, ⟨areaIndex (2,5,9),false,(592789/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(386283/1000000)⟩, ⟨areaIndex (2,4,5),true,(200767/500000)⟩, ⟨areaIndex (2,5,8),false,(305473/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 74,[42],⟨areaIndex (1,2,5),true,(113801/1000000)⟩⟩, .regular ⟨.polynomial 44,[52],⟨areaIndex (3,4,5),false,(267441/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14],⟨areaIndex (2,4,5),false,(296331/500000)⟩⟩, .regular ⟨.polynomial 45,[13],⟨areaIndex (2,3,4),false,(299233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[18, 237, 32, 265, 275, 46, 3],⟨areaIndex (1,2,8),true,(99361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[220, 73, 21, 267, 276, 47, 255],⟨areaIndex (1,2,7),true,(48031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[217, 12, 40, 32, 256, 246, 36],⟨areaIndex (2,7,9),true,(53183/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[218, 240, 20, 46, 257, 247, 37],⟨areaIndex (2,8,9),true,(103681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[217, 39, 42, 254, 50, 20, 59],⟨areaIndex (2,3,7),true,(262091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[218, 40, 43, 255, 4, 30, 18],⟨areaIndex (2,7,8),true,(141197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[219, 41, 44, 256, 50, 17, 60],⟨areaIndex (3,7,9),true,(36631/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 246, 32, 49, 5, 37, 257],⟨areaIndex (1,7,8),true,(60221/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(60221/500000)⟩, ⟨areaIndex (3,7,9),true,(36631/125000)⟩, ⟨areaIndex (2,7,8),true,(141197/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(262091/1000000)⟩, ⟨areaIndex (2,8,9),true,(103681/1000000)⟩, ⟨areaIndex (2,7,9),true,(53183/500000)⟩,
   ⟨areaIndex (1,2,7),true,(48031/500000)⟩, ⟨areaIndex (1,2,8),true,(99361/1000000)⟩, ⟨areaIndex (2,3,4),false,(299233/500000)⟩,
   ⟨areaIndex (2,4,5),false,(296331/500000)⟩, ⟨areaIndex (3,4,5),false,(267441/1000000)⟩, ⟨areaIndex (1,2,5),true,(113801/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 247, 33, 50, 8],⟨areaIndex (2,3,8),false,(197091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 44, 46, 37, 9, 11],⟨areaIndex (3,4,7),false,(643/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 45, 47, 38, 11],⟨areaIndex (4,5,7),false,(86689/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[12, 46, 48, 39, 7, 240, 18],⟨areaIndex (7,8,9),true,(29121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[2, 243, 247, 251, 14, 1],⟨areaIndex (4,5,8),false,(248157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[76, 44, 248, 250, 69, 43],⟨areaIndex (1,3,8),true,(7911/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[77, 45, 249, 251, 69, 9],⟨areaIndex (2,3,8),true,(207147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[78, 46, 250, 252, 69, 8],⟨areaIndex (3,8,9),true,(106977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[225, 243, 9, 26, 62, 19, 270],⟨areaIndex (1,2,7),true,(102863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,3, true⟩,[226, 244, 10, 27, 232, 61],⟨areaIndex (1,3,7),false,(439577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[227, 245, 11, 28, 180, 262],⟨areaIndex (2,3,7),false,(84941/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,4, true⟩,[228, 246, 12, 29, 35, 20, 52],⟨areaIndex (2,4,7),false,(104403/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(104403/500000)⟩, ⟨areaIndex (2,3,7),false,(84941/200000)⟩, ⟨areaIndex (1,3,7),false,(439577/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(102863/1000000)⟩, ⟨areaIndex (3,8,9),true,(106977/500000)⟩, ⟨areaIndex (2,3,8),true,(207147/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7911/40000)⟩, ⟨areaIndex (4,5,8),false,(248157/1000000)⟩, ⟨areaIndex (7,8,9),true,(29121/200000)⟩,
   ⟨areaIndex (4,5,7),false,(86689/250000)⟩, ⟨areaIndex (3,4,7),false,(643/1600)⟩, ⟨areaIndex (2,3,8),false,(197091/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[229, 247, 13, 30, 75, 54],⟨areaIndex (2,5,7),true,(69979/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[230, 248, 14, 31, 230],⟨areaIndex (3,5,7),false,(428059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[231, 249, 15, 32, 263, 30],⟨areaIndex (4,5,7),true,(163267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[232, 30, 7, 260, 69, 26, 277],⟨areaIndex (1,2,8),true,(53711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[233, 31, 8, 261, 233],⟨areaIndex (5,8,9),false,(507153/1000000)⟩⟩, .support 81 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [31, 16] ⟨areaIndex (1,2,3),false,(122137/250000)⟩,
   .support 47 ⟨areaIndex (1,3,9), areaIndex (1,7,9), areaIndex (3,7,9), (1156/625)⟩ [35, 30] ⟨areaIndex (1,3,9),false,(521107/1000000)⟩, .regular ⟨.polynomial 48,[19, 262],⟨areaIndex (1,3,5),true,(180073/250000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 263],⟨areaIndex (2,3,5),true,(741047/1000000)⟩⟩, .regular ⟨.polynomial 0,[264, 17],⟨areaIndex (3,5,9),true,(149091/200000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 56, 269],⟨areaIndex (1,3,4),true,(206977/500000)⟩⟩, .regular ⟨.polynomial 82,[16, 56, 270],⟨areaIndex (2,3,4),true,(411431/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(411431/1000000)⟩, ⟨areaIndex (1,3,4),true,(206977/500000)⟩, ⟨areaIndex (3,5,9),true,(149091/200000)⟩,
   ⟨areaIndex (2,3,5),true,(741047/1000000)⟩, ⟨areaIndex (1,3,5),true,(180073/250000)⟩, ⟨areaIndex (1,3,9),false,(521107/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(122137/250000)⟩, ⟨areaIndex (5,8,9),false,(507153/1000000)⟩, ⟨areaIndex (1,2,8),true,(53711/500000)⟩,
   ⟨areaIndex (4,5,7),true,(163267/1000000)⟩, ⟨areaIndex (3,5,7),false,(428059/1000000)⟩, ⟨areaIndex (2,5,7),true,(69979/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[60, 11, 9],⟨areaIndex (2,4,5),true,(208923/500000)⟩⟩, .regular ⟨.polynomial 56,[272, 17, 262],⟨areaIndex (3,4,9),true,(199977/500000)⟩⟩,
   .regular ⟨.polynomial 75,[65, 261, 22],⟨areaIndex (5,8,9),true,(180447/500000)⟩⟩, .regular ⟨.polynomial 4,[38, 279, 289, 6, 47],⟨areaIndex (1,2,3),true,(134113/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 280, 290, 7, 10],⟨areaIndex (2,5,9),true,(20341/125000)⟩⟩, .regular ⟨.polynomial 6,[1, 7, 9, 281, 199],⟨areaIndex (1,3,9),true,(184081/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 273, 68, 275, 16],⟨areaIndex (1,3,8),true,(208203/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 274, 34, 276, 17],⟨areaIndex (2,3,8),true,(217941/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[277, 33, 10, 275, 18],⟨areaIndex (3,8,9),true,(28203/125000)⟩⟩, .regular ⟨.polynomial 12,[44, 11, 13, 4, 203],⟨areaIndex (1,5,9),true,(111381/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 269, 0, 52, 251],⟨areaIndex (1,5,7),true,(166639/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 270, 6, 53, 252],⟨areaIndex (2,5,7),true,(36569/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(36569/250000)⟩, ⟨areaIndex (1,5,7),true,(166639/1000000)⟩, ⟨areaIndex (1,5,9),true,(111381/500000)⟩,
   ⟨areaIndex (3,8,9),true,(28203/125000)⟩, ⟨areaIndex (2,3,8),true,(217941/1000000)⟩, ⟨areaIndex (1,3,8),true,(208203/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(184081/1000000)⟩, ⟨areaIndex (2,5,9),true,(20341/125000)⟩, ⟨areaIndex (1,2,3),true,(134113/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(180447/500000)⟩, ⟨areaIndex (3,4,9),true,(199977/500000)⟩, ⟨areaIndex (2,4,5),true,(208923/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[27, 284, 294, 39, 24],⟨areaIndex (1,3,7),true,(127087/500000)⟩⟩, .regular ⟨.polynomial 60,[28, 285, 295, 40, 27],⟨areaIndex (2,4,7),true,(120737/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[28, 26, 296, 41, 286],⟨areaIndex (1,2,7),false,(12081/50000)⟩⟩, .regular ⟨.polynomial 83,[1, 57, 3, 287, 28],⟨areaIndex (4,5,7),true,(91867/500000)⟩⟩,
   .regular ⟨.polynomial 17,[302, 18, 6, 292, 21],⟨areaIndex (2,5,9),true,(86397/500000)⟩⟩, .regular ⟨.polynomial 61,[293, 76, 46, 15, 58],⟨areaIndex (2,4,9),true,(137849/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[20, 33, 1, 5, 294, 7, 212],⟨areaIndex (1,7,9),true,(150051/1000000)⟩⟩, .regular ⟨.polynomial 85,[19, 0, 291, 305, 5, 13, 32],⟨areaIndex (1,4,9),true,(129393/500000)⟩⟩,
   .regular ⟨.polynomial 63,[62, 77, 287, 19, 289, 6, 52],⟨areaIndex (5,7,8),true,(7051/50000)⟩⟩, .regular ⟨.polynomial 64,[22, 9, 293, 56, 303, 24, 54],⟨areaIndex (1,3,7),true,(10881/40000)⟩⟩,
   .regular ⟨.polynomial 76,[57, 47, 5, 0, 308, 64, 35],⟨areaIndex (1,5,9),true,(51341/200000)⟩⟩, .regular ⟨.polynomial 24,[19, 7, 26, 305, 58, 295, 270],⟨areaIndex (2,4,7),true,(15819/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(15819/125000)⟩, ⟨areaIndex (1,5,9),true,(51341/200000)⟩, ⟨areaIndex (1,3,7),true,(10881/40000)⟩,
   ⟨areaIndex (5,7,8),true,(7051/50000)⟩, ⟨areaIndex (1,4,9),true,(129393/500000)⟩, ⟨areaIndex (1,7,9),true,(150051/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(137849/1000000)⟩, ⟨areaIndex (2,5,9),true,(86397/500000)⟩, ⟨areaIndex (4,5,7),true,(91867/500000)⟩,
   ⟨areaIndex (1,2,7),false,(12081/50000)⟩, ⟨areaIndex (2,4,7),true,(120737/1000000)⟩, ⟨areaIndex (1,3,7),true,(127087/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[26, 306, 1, 296, 18, 8, 271],⟨areaIndex (4,7,9),true,(22063/125000)⟩⟩, .regular ⟨.polynomial 27,[28, 286, 8, 296, 301, 290, 266],⟨areaIndex (2,4,8),true,(115017/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[293, 9, 52, 28, 18, 285, 33],⟨areaIndex (2,3,7),true,(139597/500000)⟩⟩, .regular ⟨.polynomial 66,[274, 266, 4, 294, 21, 6, 29],⟨areaIndex (1,7,8),false,(13609/62500)⟩⟩,
   .regular ⟨.polynomial 30,[30, 54, 11, 295, 304, 7, 222],⟨areaIndex (7,8,9),true,(5929/40000)⟩⟩, .regular ⟨.polynomial 30,[223, 268, 12, 296, 305, 8, 31],⟨areaIndex (2,7,8),false,(110769/500000)⟩⟩,
   .regular ⟨.polynomial 78,[62, 269, 6, 21, 3, 291, 302],⟨areaIndex (2,8,9),false,(33023/125000)⟩⟩, .regular ⟨.polynomial 86,[9, 20, 73],⟨areaIndex (1,3,5),true,(746953/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[21, 56, 11],⟨areaIndex (1,5,8),true,(428101/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 7, 304],⟨areaIndex (2,3,4),true,(212979/500000)⟩⟩,
   .regular ⟨.polynomial 79,[228, 26, 303],⟨areaIndex (2,5,8),false,(596059/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 23, 19],⟨areaIndex (2,4,5),true,(228281/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(228281/500000)⟩, ⟨areaIndex (2,5,8),false,(596059/1000000)⟩, ⟨areaIndex (2,3,4),true,(212979/500000)⟩,
   ⟨areaIndex (1,5,8),true,(428101/1000000)⟩, ⟨areaIndex (1,3,5),true,(746953/1000000)⟩, ⟨areaIndex (2,8,9),false,(33023/125000)⟩,
   ⟨areaIndex (2,7,8),false,(110769/500000)⟩, ⟨areaIndex (7,8,9),true,(5929/40000)⟩, ⟨areaIndex (1,7,8),false,(13609/62500)⟩,
   ⟨areaIndex (2,3,7),true,(139597/500000)⟩, ⟨areaIndex (2,4,8),true,(115017/1000000)⟩, ⟨areaIndex (4,7,9),true,(22063/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 38,[24, 62, 15],⟨areaIndex (2,5,8),true,(428493/1000000)⟩⟩, .regular ⟨.polynomial 80,[2, 6, 34],⟨areaIndex (2,5,9),false,(499349/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[309, 29, 299],⟨areaIndex (3,4,9),true,(51453/125000)⟩⟩, .regular ⟨.polynomial 70,[308, 306, 18],⟨areaIndex (3,5,7),true,(16351/50000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 281, 299],⟨areaIndex (3,7,9),false,(394087/1000000)⟩⟩, .regular ⟨.polynomial 87,[310, 282, 32],⟨areaIndex (5,8,9),false,(495483/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 17, 301],⟨areaIndex (4,5,9),true,(226619/500000)⟩⟩, .regular ⟨.polynomial 88,[62, 304, 1],⟨areaIndex (4,5,9),false,(8133/12500)⟩⟩,
   .regular ⟨.polynomial 71,[23, 303, 15],⟨areaIndex (5,8,9),true,(76449/200000)⟩⟩, .support 89 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [23, 4] ⟨areaIndex (1,7,9),true,(167233/1000000)⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (1,2,7), areaIndex (2,7,8), (1023/1000)⟩ [16, 31] ⟨areaIndex (1,2,8),false,(290043/1000000)⟩, .support 43 ⟨areaIndex (1,8,9), areaIndex (1,7,9), areaIndex (7,8,9), (1023/1000)⟩ [286, 83] ⟨areaIndex (1,8,9),false,(85801/250000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(85801/250000)⟩, ⟨areaIndex (1,2,8),false,(290043/1000000)⟩, ⟨areaIndex (1,7,9),true,(167233/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(76449/200000)⟩, ⟨areaIndex (4,5,9),false,(8133/12500)⟩, ⟨areaIndex (4,5,9),true,(226619/500000)⟩,
   ⟨areaIndex (5,8,9),false,(495483/1000000)⟩, ⟨areaIndex (3,7,9),false,(394087/1000000)⟩, ⟨areaIndex (3,5,7),true,(16351/50000)⟩,
   ⟨areaIndex (3,4,9),true,(51453/125000)⟩, ⟨areaIndex (2,5,9),false,(499349/1000000)⟩, ⟨areaIndex (2,5,8),true,(428493/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 73 ⟨areaIndex (1,7,9), areaIndex (1,8,9), areaIndex (1,7,8), (1023/1000)⟩ [20, 0] ⟨areaIndex (1,7,9),false,(13107/40000)⟩, .regular ⟨.polynomial 74,[45],⟨areaIndex (1,2,5),true,(134113/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[53],⟨areaIndex (3,4,5),false,(258953/1000000)⟩⟩, .regular ⟨.polynomial 45,[17],⟨areaIndex (2,4,5),false,(287021/500000)⟩⟩,
   .regular ⟨.polynomial 45,[16],⟨areaIndex (2,3,4),false,(271719/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[300, 13, 42, 31, 339, 329, 36],⟨areaIndex (2,7,9),true,(114921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[301, 323, 21, 47, 340, 330, 37],⟨areaIndex (2,8,9),true,(54889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[300, 39, 44, 337, 51, 21, 58],⟨areaIndex (2,3,7),true,(7217/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[301, 40, 45, 338, 64, 30, 19],⟨areaIndex (2,7,8),true,(76603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 328, 31, 49, 4],⟨areaIndex (2,3,8),false,(335421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 42, 46, 34, 5, 7],⟨areaIndex (3,4,7),false,(85561/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 43, 47, 35, 335, 20, 61],⟨areaIndex (3,7,9),true,(318029/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(318029/1000000)⟩, ⟨areaIndex (3,4,7),false,(85561/250000)⟩, ⟨areaIndex (2,3,8),false,(335421/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(76603/500000)⟩, ⟨areaIndex (2,3,7),true,(7217/25000)⟩, ⟨areaIndex (2,8,9),true,(54889/500000)⟩,
   ⟨areaIndex (2,7,9),true,(114921/1000000)⟩, ⟨areaIndex (2,3,4),false,(271719/500000)⟩, ⟨areaIndex (2,4,5),false,(287021/500000)⟩,
   ⟨areaIndex (3,4,5),false,(258953/1000000)⟩, ⟨areaIndex (1,2,5),true,(134113/1000000)⟩, ⟨areaIndex (1,7,9),false,(13107/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[8, 44, 48, 36, 5, 321, 15],⟨areaIndex (7,8,9),true,(20267/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 324, 328, 332, 55, 41, 15],⟨areaIndex (1,8,9),true,(196689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[72, 41, 329, 331, 65, 6],⟨areaIndex (2,3,8),true,(111859/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[73, 42, 330, 332, 339, 46, 9],⟨areaIndex (2,8,9),true,(57549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[74, 43, 331, 333, 66, 4],⟨areaIndex (3,8,9),true,(57763/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,7,9, true⟩,[75, 44, 332, 334, 24, 324],⟨areaIndex (7,8,9),false,(50661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[307, 325, 6, 26, 62, 16, 352],⟨areaIndex (1,2,7),true,(113757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,3, true⟩,[308, 326, 7, 27, 314, 61],⟨areaIndex (1,3,7),false,(405371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,5, true⟩,[309, 327, 8, 28, 36, 45],⟨areaIndex (1,5,7),true,(47111/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[310, 328, 9, 29, 263, 345],⟨areaIndex (2,3,7),false,(401697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,4, true⟩,[311, 329, 10, 30, 36, 18, 52],⟨areaIndex (2,4,7),false,(86923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[312, 330, 11, 31, 74, 54],⟨areaIndex (2,5,7),true,(154063/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(154063/1000000)⟩, ⟨areaIndex (2,4,7),false,(86923/500000)⟩, ⟨areaIndex (2,3,7),false,(401697/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(47111/250000)⟩, ⟨areaIndex (1,3,7),false,(405371/1000000)⟩, ⟨areaIndex (1,2,7),true,(113757/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(50661/250000)⟩, ⟨areaIndex (3,8,9),true,(57763/250000)⟩, ⟨areaIndex (2,8,9),true,(57549/500000)⟩,
   ⟨areaIndex (2,3,8),true,(111859/500000)⟩, ⟨areaIndex (1,8,9),true,(196689/1000000)⟩, ⟨areaIndex (7,8,9),true,(20267/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[313, 331, 12, 32, 313],⟨areaIndex (3,5,7),false,(201539/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[314, 332, 13, 33, 346, 30],⟨areaIndex (4,5,7),true,(38537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[315, 29, 9, 343, 315],⟨areaIndex (3,8,9),false,(169431/500000)⟩⟩, .support 81 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [28, 17] ⟨areaIndex (1,2,3),false,(195953/500000)⟩,
   .regular ⟨.polynomial 0,[343, 15],⟨areaIndex (3,5,9),true,(380993/500000)⟩⟩, .regular ⟨.polynomial 90,[55, 8, 37],⟨areaIndex (1,3,5),true,(787489/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[15, 52, 349],⟨areaIndex (2,3,4),true,(86347/200000)⟩⟩, .regular ⟨.polynomial 91,[23, 7, 39],⟨areaIndex (2,3,5),true,(769763/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[56, 8, 6],⟨areaIndex (2,4,5),true,(4733/10000)⟩⟩, .regular ⟨.polynomial 55,[29, 57, 7],⟨areaIndex (2,5,7),false,(50961/200000)⟩⟩,
   .regular ⟨.polynomial 92,[10, 25, 61],⟨areaIndex (2,5,8),true,(448289/1000000)⟩⟩, .regular ⟨.polynomial 56,[354, 18, 344],⟨areaIndex (3,4,9),true,(104263/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(104263/250000)⟩, ⟨areaIndex (2,5,8),true,(448289/1000000)⟩, ⟨areaIndex (2,5,7),false,(50961/200000)⟩,
   ⟨areaIndex (2,4,5),true,(4733/10000)⟩, ⟨areaIndex (2,3,5),true,(769763/1000000)⟩, ⟨areaIndex (2,3,4),true,(86347/200000)⟩,
   ⟨areaIndex (1,3,5),true,(787489/1000000)⟩, ⟨areaIndex (3,5,9),true,(380993/500000)⟩, ⟨areaIndex (1,2,3),false,(195953/500000)⟩,
   ⟨areaIndex (3,8,9),false,(169431/500000)⟩, ⟨areaIndex (4,5,7),true,(38537/200000)⟩, ⟨areaIndex (3,5,7),false,(201539/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 93,[11, 353, 351],⟨areaIndex (5,7,8),false,(108539/500000)⟩⟩, .regular ⟨.polynomial 94,[18, 79, 371, 63, 36],⟨areaIndex (1,2,3),true,(141111/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[0, 62, 19, 7, 16],⟨areaIndex (1,2,4),true,(166719/1000000)⟩⟩, .regular ⟨.polynomial 4,[37, 363, 373, 7, 49],⟨areaIndex (1,2,3),true,(8417/50000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 364, 374, 8, 12],⟨areaIndex (2,5,9),true,(214491/1000000)⟩⟩, .regular ⟨.polynomial 10,[358, 29, 12, 356, 16],⟨areaIndex (3,8,9),true,(124593/500000)⟩⟩,
   .regular ⟨.polynomial 96,[9, 361, 64, 363, 37],⟨areaIndex (4,5,8),true,(2517/25000)⟩⟩, .regular ⟨.polynomial 12,[41, 14, 13, 2, 285],⟨areaIndex (1,5,9),true,(298899/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 351, 3, 52, 333],⟨areaIndex (2,5,7),true,(174093/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 334, 13, 352, 53],⟨areaIndex (2,5,9),false,(20771/50000)⟩⟩,
   .regular ⟨.polynomial 60,[27, 366, 376, 38, 23],⟨areaIndex (1,3,7),true,(84249/250000)⟩⟩, .regular ⟨.polynomial 60,[28, 367, 377, 39, 27],⟨areaIndex (2,4,7),true,(144523/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(144523/1000000)⟩, ⟨areaIndex (1,3,7),true,(84249/250000)⟩, ⟨areaIndex (2,5,9),false,(20771/50000)⟩,
   ⟨areaIndex (2,5,7),true,(174093/1000000)⟩, ⟨areaIndex (1,5,9),true,(298899/1000000)⟩, ⟨areaIndex (4,5,8),true,(2517/25000)⟩,
   ⟨areaIndex (3,8,9),true,(124593/500000)⟩, ⟨areaIndex (2,5,9),true,(214491/1000000)⟩, ⟨areaIndex (1,2,3),true,(8417/50000)⟩,
   ⟨areaIndex (1,2,4),true,(166719/1000000)⟩, ⟨areaIndex (1,2,3),true,(141111/1000000)⟩, ⟨areaIndex (5,7,8),false,(108539/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 97,[29, 56, 1, 3, 26],⟨areaIndex (1,5,7),true,(238661/1000000)⟩⟩, .regular ⟨.polynomial 98,[30, 37, 2, 43, 27],⟨areaIndex (1,7,9),true,(186473/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[31, 361, 380, 41, 27],⟨areaIndex (1,7,8),true,(142813/1000000)⟩⟩, .regular ⟨.polynomial 100,[381, 59, 2, 371, 31],⟨areaIndex (4,5,7),true,(47857/200000)⟩⟩,
   .regular ⟨.polynomial 101,[382, 40, 2, 372, 32],⟨areaIndex (4,7,9),true,(201303/1000000)⟩⟩, .regular ⟨.polynomial 102,[2, 11, 39, 368, 35],⟨areaIndex (1,3,8),true,(6647/25000)⟩⟩,
   .regular ⟨.polynomial 103,[19, 369, 45, 371, 17],⟨areaIndex (2,3,8),true,(25769/100000)⟩⟩, .regular ⟨.polynomial 104,[46, 364, 39, 366, 37],⟨areaIndex (2,4,8),true,(123133/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[390, 27, 12, 380, 10],⟨areaIndex (1,3,9),true,(19/80)⟩⟩, .regular ⟨.polynomial 61,[381, 4, 51, 21, 64],⟨areaIndex (2,4,9),true,(169123/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[22, 365, 29, 5, 65],⟨areaIndex (4,5,9),true,(15239/31250)⟩⟩, .regular ⟨.polynomial 106,[370, 2, 368, 12, 6, 5, 41],⟨areaIndex (1,3,4),true,(21111/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(21111/40000)⟩, ⟨areaIndex (4,5,9),true,(15239/31250)⟩, ⟨areaIndex (2,4,9),true,(169123/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(19/80)⟩, ⟨areaIndex (2,4,8),true,(123133/1000000)⟩, ⟨areaIndex (2,3,8),true,(25769/100000)⟩,
   ⟨areaIndex (1,3,8),true,(6647/25000)⟩, ⟨areaIndex (4,7,9),true,(201303/1000000)⟩, ⟨areaIndex (4,5,7),true,(47857/200000)⟩,
   ⟨areaIndex (1,7,8),true,(142813/1000000)⟩, ⟨areaIndex (1,7,9),true,(186473/1000000)⟩, ⟨areaIndex (1,5,7),true,(238661/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 107,[17, 41, 25, 390, 4, 11, 56],⟨areaIndex (1,7,8),true,(143771/1000000)⟩⟩, .regular ⟨.polynomial 108,[2, 42, 20, 391, 3, 12, 57],⟨areaIndex (1,7,9),true,(201699/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[31, 0, 382, 396, 14, 5, 40],⟨areaIndex (1,4,9),true,(366823/1000000)⟩⟩, .regular ⟨.polynomial 63,[71, 7, 378, 30, 380, 15, 26],⟨areaIndex (2,3,4),true,(450181/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[72, 6, 371, 0, 35, 16, 60],⟨areaIndex (3,7,9),true,(361119/1000000)⟩⟩, .regular ⟨.polynomial 109,[72, 61, 73, 7, 372, 1, 36],⟨areaIndex (2,4,7),false,(169359/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[48, 61, 381, 8, 24, 18, 1],⟨areaIndex (2,4,8),false,(161673/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 22, 387, 65, 397, 35, 63],⟨areaIndex (1,3,7),true,(5468/15625)⟩⟩,
   .regular ⟨.polynomial 111,[398, 39, 6, 389, 5, 76, 363],⟨areaIndex (4,7,9),true,(211661/1000000)⟩⟩, .regular ⟨.polynomial 76,[67, 4, 28, 1, 403, 77, 47],⟨areaIndex (1,5,9),true,(383137/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[31, 385, 400, 15, 51, 389, 4],⟨areaIndex (1,3,8),true,(147761/500000)⟩⟩, .regular ⟨.polynomial 113,[378, 0, 9, 388, 1, 386, 44],⟨areaIndex (1,5,7),true,(60403/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(60403/250000)⟩, ⟨areaIndex (1,3,8),true,(147761/500000)⟩, ⟨areaIndex (1,5,9),true,(383137/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(211661/1000000)⟩, ⟨areaIndex (1,3,7),true,(5468/15625)⟩, ⟨areaIndex (2,4,8),false,(161673/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(169359/1000000)⟩, ⟨areaIndex (3,7,9),true,(361119/1000000)⟩, ⟨areaIndex (2,3,4),true,(450181/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(366823/1000000)⟩, ⟨areaIndex (1,7,9),true,(201699/1000000)⟩, ⟨areaIndex (1,7,8),true,(143771/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 114,[68, 79, 20, 396, 24, 43, 36],⟨areaIndex (2,5,7),false,(225019/1000000)⟩⟩, .regular ⟨.polynomial 114,[69, 80, 21, 397, 25, 44, 28],⟨areaIndex (3,4,9),false,(67381/125000)⟩⟩,
   .regular ⟨.polynomial 115,[72, 5, 33, 404, 408, 22, 8],⟨areaIndex (1,5,9),true,(416793/1000000)⟩⟩, .regular ⟨.polynomial 25,[46, 405, 0, 395, 18, 23, 370],⟨areaIndex (4,7,9),true,(123201/500000)⟩⟩,
   .regular ⟨.polynomial 116,[36, 387, 8, 20, 57, 395, 54],⟨areaIndex (1,4,8),true,(172581/1000000)⟩⟩, .regular ⟨.polynomial 117,[37, 386, 401, 0, 411, 396, 10],⟨areaIndex (1,3,9),true,(124803/500000)⟩⟩,
   .regular ⟨.polynomial 118,[10, 387, 16, 397, 0, 389, 85],⟨areaIndex (1,4,8),true,(189087/1000000)⟩⟩, .regular ⟨.polynomial 119,[87, 388, 394, 20, 396, 3, 5],⟨areaIndex (5,7,8),true,(91531/500000)⟩⟩,
   .regular ⟨.polynomial 120,[40, 387, 404, 8, 414, 88, 7],⟨areaIndex (1,3,9),true,(304589/1000000)⟩⟩, .regular ⟨.polynomial 121,[396, 6, 20, 52, 10, 388, 61],⟨areaIndex (5,8,9),true,(108417/250000)⟩⟩,
   .regular ⟨.polynomial 122,[412, 0, 393, 7, 3, 389, 86],⟨areaIndex (1,7,8),true,(148589/1000000)⟩⟩, .regular ⟨.polynomial 66,[54, 0, 8, 398, 2, 3, 65],⟨areaIndex (1,3,5),true,(1025163/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(1025163/1000000)⟩, ⟨areaIndex (1,7,8),true,(148589/1000000)⟩, ⟨areaIndex (5,8,9),true,(108417/250000)⟩,
   ⟨areaIndex (1,3,9),true,(304589/1000000)⟩, ⟨areaIndex (5,7,8),true,(91531/500000)⟩, ⟨areaIndex (1,4,8),true,(189087/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(124803/500000)⟩, ⟨areaIndex (1,4,8),true,(172581/1000000)⟩, ⟨areaIndex (4,7,9),true,(123201/500000)⟩,
   ⟨areaIndex (1,5,9),true,(416793/1000000)⟩, ⟨areaIndex (3,4,9),false,(67381/125000)⟩, ⟨areaIndex (2,5,7),false,(225019/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 379)
    (index := areaIndex (1,3,5)) (low := (1025163/1000000))
    (high := (198034073/200000000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmmStage0
