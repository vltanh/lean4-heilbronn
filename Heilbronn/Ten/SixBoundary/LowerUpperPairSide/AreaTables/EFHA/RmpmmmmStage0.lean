module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(28711/50000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((7989/25000),(135963/200000)), ((545643/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((466481/1000000),(907/1000)), ((20841/40000),(907/1000)), ((21649/200000),(485183/1000000)), ((198403/500000),(884817/1000000)), ((71/100),(1)), ((119863/1000000),(16769/31250))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(14064237507/25000000000)⟩, ⟨areaIndex (3,4,5),false,(54251404957/100000000000)⟩, ⟨areaIndex (2,3,4),false,(16889077/25000000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,4),false,(32213785811/40000000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(9818933061/12500000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,3),false,(43379559703/50000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(215660928897/500000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(234575761977/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(1964519317/6250000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(205146076103/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(427359879/1250000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(98314629693/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(26265900099/200000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (14064237507/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (54251404957/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (16889077/25000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (32213785811/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (9818933061/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43379559703/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (215660928897/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (234575761977/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (1964519317/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (205146076103/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (427359879/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (98314629693/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (26265900099/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 5 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (3,4,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (5,7,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[(0,2,3),(0,2,8)]), ((-1156/625),[(0,2,3)]), ((1156/625),[(2,3,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation28 : Relation := .fan (0,5,7) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,5,7) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,9) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (4,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (5,7,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 0 3 4 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 7 0 2 4 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 4 7 0 2 3 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 7 1 3 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 7 2 3 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 0 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,3,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,3,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,4,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,3,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 7 0 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 8 9 0 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,5,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[(0,3,9),(0,8,9)]), ((1156/625),[(0,3,9)]), ((1156/625),[(3,8,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 4 8 2 3 5 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 5 9 0 3 4 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def terms69 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 8 2 3 5 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 9 2 3 4 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 3 5 0 2 4 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 3 7 0 4 8 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 4 7 2 3 5 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,3,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((-1),[(1,4,9),(4,8,9)]), ((1023/1000),[(1,4,9)]), ((-1023/1000),[(1,8,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (2,4,5) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 0 8 3 4 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 1 9 0 2 3 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 2 5 0 3 4 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 3 5 0 1 4 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 3 5 0 4 8 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 3 8 0 2 5 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 4 8 0 3 5 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 4 9 0 2 3 5

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 5 9 1 3 4 8

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (1,3,5,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def terms92 : SignedPoly := [((1),[(0,2,7),(0,2,8)]), ((-1023/1000),[(0,2,7)]), ((1023/1000),[(2,7,8)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 4) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms93 : SignedPoly := [((1),[(0,7,9),(0,8,9)]), ((1023/1000),[(0,7,9)]), ((1023/1000),[(7,8,9)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 7) (c := 4) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation94 : Relation := .fan (1,3,5) 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨2,0,5,7,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 1 9 2 3 4 5

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 2 7 0 3 4 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 3 7 2 4 8 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 5 7 1 3 4 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 5 9 2 3 4 8

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 7 9 0 2 3 5

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 7 9 0 3 4 8

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (0,2,3,8)

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .affine (0,4,8,9)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .fan (3,4,8) 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨0,2,3,5,9⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨9,0,2,3,8⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   clause92_holds S hs,
   clause93_holds S hs,
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 24, 21],⟨areaIndex (4,5,7),false,(71303/200000)⟩⟩, .regular ⟨.polynomial 1,[53, 23, 49, 34, 3],⟨areaIndex (0,3,9),true,(667/5000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 23, 40, 26, 3],⟨areaIndex (1,3,7),true,(27349/200000)⟩⟩, .regular ⟨.polynomial 3,[38, 24, 37, 27, 4],⟨areaIndex (2,3,7),true,(60883/500000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 27, 50, 39, 11],⟨areaIndex (2,4,8),true,(154463/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 19, 50, 29, 5],⟨areaIndex (0,4,7),true,(98083/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 28, 51, 29, 13],⟨areaIndex (4,8,9),true,(144673/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 28, 51, 31, 6],⟨areaIndex (0,3,7),true,(19673/200000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 20, 29, 22, 7],⟨areaIndex (3,7,9),true,(97039/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 55, 22, 60, 38, 3, 14],⟨areaIndex (2,7,8),true,(111751/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 55, 21, 58, 29, 56, 15],⟨areaIndex (3,8,9),true,(135587/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 56, 22, 5, 23, 57, 16],⟨areaIndex (7,8,9),true,(107467/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(107467/1000000)⟩, ⟨areaIndex (3,8,9),true,(135587/1000000)⟩, ⟨areaIndex (2,7,8),true,(111751/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(97039/1000000)⟩, ⟨areaIndex (0,3,7),true,(19673/200000)⟩, ⟨areaIndex (4,8,9),true,(144673/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(98083/1000000)⟩, ⟨areaIndex (2,4,8),true,(154463/1000000)⟩, ⟨areaIndex (2,3,7),true,(60883/500000)⟩,
   ⟨areaIndex (1,3,7),true,(27349/200000)⟩, ⟨areaIndex (0,3,9),true,(667/5000)⟩, ⟨areaIndex (4,5,7),false,(71303/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 55, 37, 66, 50, 58, 15],⟨areaIndex (0,3,8),true,(73647/500000)⟩⟩, .regular ⟨.polynomial 13,[0, 56, 33],⟨areaIndex (0,3,5),true,(166647/500000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 46, 38],⟨areaIndex (2,3,4),true,(153883/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 44, 31],⟨areaIndex (2,4,5),true,(340463/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 6, 29],⟨areaIndex (2,5,7),true,(297751/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 8, 31],⟨areaIndex (3,4,9),true,(283039/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 7, 29],⟨areaIndex (3,5,9),true,(321587/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 12, 30],⟨areaIndex (4,5,9),true,(330673/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 31, 8],⟨areaIndex (5,7,9),true,(293467/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (3,4,9),false,(68683/125000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(298549/500000)⟩⟩, .regular ⟨.polynomial 22,[48],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(298549/500000)⟩, ⟨areaIndex (3,4,9),false,(68683/125000)⟩,
   ⟨areaIndex (5,7,9),true,(293467/1000000)⟩, ⟨areaIndex (4,5,9),true,(330673/1000000)⟩, ⟨areaIndex (3,5,9),true,(321587/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(283039/1000000)⟩, ⟨areaIndex (2,5,7),true,(297751/1000000)⟩, ⟨areaIndex (2,4,5),true,(340463/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(153883/500000)⟩, ⟨areaIndex (0,3,5),true,(166647/500000)⟩, ⟨areaIndex (0,3,8),true,(73647/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [62, 0] ⟨areaIndex (1,5,9),true,(193467/1000000)⟩, .regular ⟨.polynomial 24,[72],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 25,[51],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,4,5),false,(346117/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(659537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[36, 53, 23, 21, 3, 2, 1],⟨areaIndex (2,5,7),false,(119801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[35, 46, 73, 76, 85, 67, 66],⟨areaIndex (1,7,8),true,(7671/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[36, 47, 74, 77, 83, 16, 65],⟨areaIndex (2,3,8),true,(68347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[37, 48, 75, 78, 82, 64, 15],⟨areaIndex (2,7,8),true,(8891/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[38, 49, 76, 79, 31, 15, 14],⟨areaIndex (3,8,9),true,(185909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[5, 58, 66, 30, 44, 43],⟨areaIndex (0,2,7),false,(185843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 55, 64, 3, 94, 93, 91],⟨areaIndex (0,1,8),true,(100501/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (0,2,7),false,(185843/250000)⟩, ⟨areaIndex (3,8,9),true,(185909/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(8891/62500)⟩, ⟨areaIndex (2,3,8),true,(68347/250000)⟩, ⟨areaIndex (1,7,8),true,(7671/62500)⟩,
   ⟨areaIndex (2,5,7),false,(119801/200000)⟩, ⟨areaIndex (2,3,4),false,(659537/1000000)⟩, ⟨areaIndex (2,4,5),false,(346117/500000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(193467/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[9, 56, 65, 4, 7, 37],⟨areaIndex (3,4,8),false,(530093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 53, 66, 32, 64, 51, 16],⟨areaIndex (7,8,9),true,(137731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[8, 51, 5, 67, 46, 3],⟨areaIndex (0,2,8),false,(81299/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[40, 56, 60, 63, 91, 90, 13],⟨areaIndex (0,2,7),true,(64397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[41, 57, 61, 64, 25, 74],⟨areaIndex (2,3,7),true,(126697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[42, 58, 62, 65, 14, 13],⟨areaIndex (2,5,7),false,(592473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[43, 59, 63, 66, 24, 23],⟨areaIndex (3,7,9),true,(103647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[44, 60, 64, 67, 19, 20],⟨areaIndex (5,7,9),false,(124349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[7, 59, 62, 68, 102, 101, 8],⟨areaIndex (0,1,7),true,(114797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[23, 59, 2, 69, 32, 91, 87],⟨areaIndex (0,7,8),true,(102189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[24, 60, 3, 70, 24],⟨areaIndex (3,7,9),false,(45433/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, false⟩,[25, 61, 4, 71, 72, 27],⟨areaIndex (4,5,7),true,(10319/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(10319/100000)⟩, ⟨areaIndex (3,7,9),false,(45433/125000)⟩, ⟨areaIndex (0,7,8),true,(102189/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(114797/1000000)⟩, ⟨areaIndex (5,7,9),false,(124349/250000)⟩, ⟨areaIndex (3,7,9),true,(103647/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(592473/1000000)⟩, ⟨areaIndex (2,3,7),true,(126697/1000000)⟩, ⟨areaIndex (0,2,7),true,(64397/250000)⟩,
   ⟨areaIndex (0,2,8),false,(81299/125000)⟩, ⟨areaIndex (7,8,9),true,(137731/1000000)⟩, ⟨areaIndex (3,4,8),false,(530093/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[24, 59, 14, 68, 106, 104, 101],⟨areaIndex (0,1,8),true,(101997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[25, 60, 15, 69, 87, 24],⟨areaIndex (1,5,8),true,(102511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[26, 61, 16, 70, 23, 83],⟨areaIndex (2,3,8),false,(241763/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[27, 62, 17, 71, 27],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[28, 63, 18, 72, 77, 32],⟨areaIndex (4,5,8),true,(1179/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[30, 64, 46, 0, 104, 27, 102],⟨areaIndex (0,2,8),true,(176831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[31, 65, 47, 1, 55, 32],⟨areaIndex (3,4,8),false,(2311/5000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[11, 17, 66, 68, 27, 87, 86],⟨areaIndex (2,4,8),false,(199299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[12, 18, 67, 69, 33, 70],⟨areaIndex (4,8,9),false,(356427/1000000)⟩⟩, .support 27 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [6, 18] ⟨areaIndex (0,2,3),false,(745767/1000000)⟩,
   .regular ⟨.polynomial 28,[101, 12, 71],⟨areaIndex (0,5,7),true,(288189/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 28, 72],⟨areaIndex (1,5,7),true,(318247/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(318247/1000000)⟩, ⟨areaIndex (0,5,7),true,(288189/1000000)⟩, ⟨areaIndex (0,2,3),false,(745767/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(356427/1000000)⟩, ⟨areaIndex (2,4,8),false,(199299/500000)⟩, ⟨areaIndex (3,4,8),false,(2311/5000)⟩,
   ⟨areaIndex (0,2,8),true,(176831/1000000)⟩, ⟨areaIndex (4,5,8),true,(1179/12500)⟩, ⟨areaIndex (3,8,9),false,(415137/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(241763/500000)⟩, ⟨areaIndex (1,5,8),true,(102511/1000000)⟩, ⟨areaIndex (0,1,8),true,(101997/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 30,[19, 92, 84],⟨areaIndex (2,3,4),true,(312697/1000000)⟩⟩, .regular ⟨.polynomial 31,[29, 90, 81],⟨areaIndex (2,3,5),true,(114847/250000)⟩⟩,
   .regular ⟨.polynomial 32,[91, 29, 75],⟨areaIndex (2,5,7),true,(5129/15625)⟩⟩, .regular ⟨.polynomial 0,[87, 84, 15],⟨areaIndex (3,4,5),true,(28919/100000)⟩⟩,
   .regular ⟨.polynomial 33,[88, 21, 78],⟨areaIndex (3,4,9),true,(289647/1000000)⟩⟩, .regular ⟨.polynomial 34,[85, 31, 76],⟨areaIndex (3,5,9),true,(371909/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 59, 77],⟨areaIndex (4,5,9),true,(331993/1000000)⟩⟩, .regular ⟨.polynomial 36,[80, 78, 29],⟨areaIndex (5,7,9),true,(323731/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[120, 2, 54, 101, 41],⟨areaIndex (0,3,9),true,(40409/250000)⟩⟩, .regular ⟨.polynomial 38,[110, 3, 107, 102, 42],⟨areaIndex (1,3,9),true,(54243/500000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 91, 8, 94, 71],⟨areaIndex (2,3,7),true,(66177/500000)⟩⟩, .regular ⟨.polynomial 39,[95, 5, 6, 92, 72],⟨areaIndex (3,7,9),true,(56703/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(56703/500000)⟩, ⟨areaIndex (2,3,7),true,(66177/500000)⟩, ⟨areaIndex (1,3,9),true,(54243/500000)⟩,
   ⟨areaIndex (0,3,9),true,(40409/250000)⟩, ⟨areaIndex (5,7,9),true,(323731/1000000)⟩, ⟨areaIndex (4,5,9),true,(331993/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(371909/1000000)⟩, ⟨areaIndex (3,4,9),true,(289647/1000000)⟩, ⟨areaIndex (3,4,5),true,(28919/100000)⟩,
   ⟨areaIndex (2,5,7),true,(5129/15625)⟩, ⟨areaIndex (2,3,5),true,(114847/250000)⟩, ⟨areaIndex (2,3,4),true,(312697/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[118, 7, 117, 95, 15],⟨areaIndex (0,3,4),true,(321617/1000000)⟩⟩, .regular ⟨.polynomial 6,[119, 8, 118, 96, 80],⟨areaIndex (4,8,9),true,(72967/500000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 6, 15, 102, 32],⟨areaIndex (0,5,9),true,(49421/250000)⟩⟩, .regular ⟨.polynomial 41,[11, 86, 95, 8, 51],⟨areaIndex (4,5,8),true,(96101/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[100, 8, 97, 90, 29],⟨areaIndex (4,5,7),true,(106629/1000000)⟩⟩, .regular ⟨.polynomial 42,[110, 3, 103, 12, 25],⟨areaIndex (2,4,9),true,(97579/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 107, 101, 52, 124, 16, 50],⟨areaIndex (0,3,8),true,(1739/8000)⟩⟩, .regular ⟨.polynomial 44,[130, 97, 125, 8, 25, 103, 23],⟨areaIndex (0,3,7),true,(75953/500000)⟩⟩,
   .regular ⟨.polynomial 45,[132, 95, 1, 112, 26, 104, 29],⟨areaIndex (0,4,7),true,(6003/50000)⟩⟩, .regular ⟨.polynomial 46,[119, 95, 56, 105, 11, 4, 57],⟨areaIndex (1,4,7),true,(60877/500000)⟩⟩,
   .regular ⟨.polynomial 47,[50, 96, 108, 106, 115, 97, 30],⟨areaIndex (2,4,7),true,(102913/1000000)⟩⟩, .regular ⟨.polynomial 48,[135, 7, 21, 129, 57, 106, 89],⟨areaIndex (2,4,8),true,(81049/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(81049/500000)⟩, ⟨areaIndex (2,4,7),true,(102913/1000000)⟩, ⟨areaIndex (1,4,7),true,(60877/500000)⟩,
   ⟨areaIndex (0,4,7),true,(6003/50000)⟩, ⟨areaIndex (0,3,7),true,(75953/500000)⟩, ⟨areaIndex (0,3,8),true,(1739/8000)⟩,
   ⟨areaIndex (2,4,9),true,(97579/1000000)⟩, ⟨areaIndex (4,5,7),true,(106629/1000000)⟩, ⟨areaIndex (4,5,8),true,(96101/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(49421/250000)⟩, ⟨areaIndex (4,8,9),true,(72967/500000)⟩, ⟨areaIndex (0,3,4),true,(321617/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[4, 3, 108],⟨areaIndex (0,3,4),true,(182483/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 128, 105],⟨areaIndex (0,3,5),true,(3227/8000)⟩⟩,
   .regular ⟨.polynomial 50,[132, 129, 10],⟨areaIndex (0,4,5),true,(282101/1000000)⟩⟩, .regular ⟨.polynomial 51,[84, 5, 111],⟨areaIndex (1,3,4),true,(351499/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 5, 112],⟨areaIndex (2,3,4),true,(328267/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 118, 13],⟨areaIndex (2,4,5),true,(351199/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[114, 111, 13],⟨areaIndex (3,4,5),true,(292629/1000000)⟩⟩, .regular ⟨.polynomial 17,[115, 19, 105],⟨areaIndex (3,4,9),true,(149703/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 18, 103],⟨areaIndex (4,5,9),true,(67007/200000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(272551/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(580731/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(146877/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(146877/250000)⟩, ⟨areaIndex (4,5,9),false,(580731/1000000)⟩, ⟨areaIndex (3,4,9),false,(272551/500000)⟩,
   ⟨areaIndex (4,5,9),true,(67007/200000)⟩, ⟨areaIndex (3,4,9),true,(149703/500000)⟩, ⟨areaIndex (3,4,5),true,(292629/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351199/1000000)⟩, ⟨areaIndex (2,3,4),true,(328267/1000000)⟩, ⟨areaIndex (1,3,4),true,(351499/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(282101/1000000)⟩, ⟨areaIndex (0,3,5),true,(3227/8000)⟩, ⟨areaIndex (0,3,4),true,(182483/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[30],⟨areaIndex (3,4,5),false,(127057/250000)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [135, 1] ⟨areaIndex (1,5,9),true,(99859/500000)⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (0,2,5),true,(282101/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,5),false,(707371/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(671733/1000000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(648801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[109, 126, 21, 22, 3, 2, 1],⟨areaIndex (2,5,7),false,(145833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[110, 127, 22, 23, 152, 136, 25],⟨areaIndex (2,7,9),true,(18777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[109, 28, 147, 150, 59, 22, 44],⟨areaIndex (1,7,8),true,(147501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[110, 29, 148, 151, 157, 16, 43],⟨areaIndex (2,3,8),true,(280937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[111, 30, 149, 152, 66, 23, 43],⟨areaIndex (2,7,8),true,(162781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[112, 31, 150, 153, 156, 29, 135],⟨areaIndex (2,8,9),true,(93711/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(93711/1000000)⟩, ⟨areaIndex (2,7,8),true,(162781/1000000)⟩, ⟨areaIndex (2,3,8),true,(280937/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(147501/1000000)⟩, ⟨areaIndex (2,7,9),true,(18777/200000)⟩, ⟨areaIndex (2,5,7),false,(145833/250000)⟩,
   ⟨areaIndex (2,3,4),false,(648801/1000000)⟩, ⟨areaIndex (2,4,5),false,(671733/1000000)⟩, ⟨areaIndex (2,3,5),false,(707371/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(282101/1000000)⟩, ⟨areaIndex (1,5,9),true,(99859/500000)⟩, ⟨areaIndex (3,4,5),false,(127057/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[113, 32, 151, 154, 39, 16, 42],⟨areaIndex (3,8,9),true,(215733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[7, 133, 26, 38, 51, 118],⟨areaIndex (0,2,7),false,(179197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 134, 27, 39, 11, 24, 23],⟨areaIndex (0,5,7),true,(301337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 135, 28, 40, 57, 32, 157],⟨areaIndex (0,7,8),true,(15593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 36, 141, 28, 8, 126, 44],⟨areaIndex (7,8,9),true,(29761/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[10, 126, 6, 142, 121, 3],⟨areaIndex (0,2,8),false,(642781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[17, 37, 135, 138, 166, 165, 15],⟨areaIndex (0,2,7),true,(16251/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[18, 38, 136, 139, 27, 153],⟨areaIndex (1,3,7),true,(150169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[19, 39, 137, 140, 27, 54],⟨areaIndex (2,3,7),true,(144131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[20, 40, 138, 141, 17, 16],⟨areaIndex (2,5,7),false,(571409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[21, 41, 139, 142, 26, 52],⟨areaIndex (3,7,9),true,(122843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[22, 42, 140, 143, 23, 24],⟨areaIndex (5,7,9),false,(478761/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(478761/1000000)⟩, ⟨areaIndex (3,7,9),true,(122843/1000000)⟩, ⟨areaIndex (2,5,7),false,(571409/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(144131/1000000)⟩, ⟨areaIndex (1,3,7),true,(150169/1000000)⟩, ⟨areaIndex (0,2,7),true,(16251/62500)⟩,
   ⟨areaIndex (0,2,8),false,(642781/1000000)⟩, ⟨areaIndex (7,8,9),true,(29761/200000)⟩, ⟨areaIndex (0,7,8),true,(15593/125000)⟩,
   ⟨areaIndex (0,5,7),true,(301337/1000000)⟩, ⟨areaIndex (0,2,7),false,(179197/250000)⟩, ⟨areaIndex (3,8,9),true,(215733/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[65, 135, 138, 144, 178, 177, 71],⟨areaIndex (0,1,7),true,(117791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[27, 135, 2, 145, 27],⟨areaIndex (3,7,9),false,(179551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, false⟩,[28, 136, 3, 146, 31, 29],⟨areaIndex (4,5,7),true,(21417/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[27, 134, 14, 143, 181, 179, 176],⟨areaIndex (0,1,8),true,(51103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[28, 135, 15, 144, 130, 55],⟨areaIndex (0,3,8),false,(575907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[29, 136, 16, 145, 163, 27],⟨areaIndex (1,5,8),true,(105879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[30, 137, 17, 146, 26, 159],⟨areaIndex (2,3,8),false,(234351/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[31, 138, 18, 147, 30, 33],⟨areaIndex (3,4,8),false,(17811/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[32, 139, 19, 148, 32],⟨areaIndex (3,8,9),false,(100377/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[33, 140, 20, 149, 38, 36],⟨areaIndex (4,5,8),true,(24839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,2, false⟩,[10, 17, 141, 143, 31, 15, 179],⟨areaIndex (0,2,8),true,(92109/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[11, 18, 142, 144, 20, 56],⟨areaIndex (0,5,8),true,(19387/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19387/200000)⟩, ⟨areaIndex (0,2,8),true,(92109/500000)⟩, ⟨areaIndex (4,5,8),true,(24839/250000)⟩,
   ⟨areaIndex (3,8,9),false,(100377/250000)⟩, ⟨areaIndex (3,4,8),false,(17811/40000)⟩, ⟨areaIndex (2,3,8),false,(234351/500000)⟩,
   ⟨areaIndex (1,5,8),true,(105879/1000000)⟩, ⟨areaIndex (0,3,8),false,(575907/1000000)⟩, ⟨areaIndex (0,1,8),true,(51103/500000)⟩,
   ⟨areaIndex (4,5,7),true,(21417/200000)⟩, ⟨areaIndex (3,7,9),false,(179551/500000)⟩, ⟨areaIndex (0,1,7),true,(117791/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[12, 19, 143, 145, 31, 49, 54],⟨areaIndex (2,4,8),false,(371817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[13, 20, 144, 146, 38, 147],⟨areaIndex (4,8,9),false,(6741/20000)⟩⟩,
   .support 27 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [7, 20] ⟨areaIndex (0,2,3),false,(143669/200000)⟩, .regular ⟨.polynomial 53,[56, 3, 155],⟨areaIndex (0,3,5),true,(40731/100000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 24, 149],⟨areaIndex (0,5,7),true,(314679/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 55, 161],⟨areaIndex (1,3,4),true,(364923/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 33, 151],⟨areaIndex (1,5,7),true,(17319/50000)⟩⟩, .regular ⟨.polynomial 30,[22, 56, 163],⟨areaIndex (2,3,4),true,(85011/250000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 169, 160],⟨areaIndex (2,3,5),true,(466937/1000000)⟩⟩, .regular ⟨.polynomial 32,[170, 34, 154],⟨areaIndex (2,5,7),true,(348781/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[166, 163, 19],⟨areaIndex (3,4,5),true,(58617/200000)⟩⟩, .regular ⟨.polynomial 33,[167, 24, 157],⟨areaIndex (3,4,9),true,(308843/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(308843/1000000)⟩, ⟨areaIndex (3,4,5),true,(58617/200000)⟩, ⟨areaIndex (2,5,7),true,(348781/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(466937/1000000)⟩, ⟨areaIndex (2,3,4),true,(85011/250000)⟩, ⟨areaIndex (1,5,7),true,(17319/50000)⟩,
   ⟨areaIndex (1,3,4),true,(364923/1000000)⟩, ⟨areaIndex (0,5,7),true,(314679/1000000)⟩, ⟨areaIndex (0,3,5),true,(40731/100000)⟩,
   ⟨areaIndex (0,2,3),false,(143669/200000)⟩, ⟨areaIndex (4,8,9),false,(6741/20000)⟩, ⟨areaIndex (2,4,8),false,(371817/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[164, 35, 155],⟨areaIndex (3,5,9),true,(401733/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 71, 156],⟨areaIndex (4,5,9),true,(33829/100000)⟩⟩,
   .regular ⟨.polynomial 36,[159, 157, 33],⟨areaIndex (5,7,9),true,(66961/200000)⟩⟩, .regular ⟨.polynomial 55,[48, 180, 196, 6, 12],⟨areaIndex (2,5,9),true,(96973/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[200, 3, 12, 181, 48],⟨areaIndex (0,3,9),true,(9209/50000)⟩⟩, .regular ⟨.polynomial 38,[190, 4, 187, 182, 49],⟨areaIndex (1,3,9),true,(114497/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 171, 188, 174, 53],⟨areaIndex (1,3,7),true,(76313/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 172, 10, 175, 54],⟨areaIndex (2,3,7),true,(36917/250000)⟩⟩,
   .regular ⟨.polynomial 39,[176, 7, 8, 173, 55],⟨areaIndex (3,7,9),true,(130027/1000000)⟩⟩, .regular ⟨.polynomial 6,[199, 9, 198, 176, 160],⟨areaIndex (4,8,9),true,(74103/500000)⟩⟩,
   .regular ⟨.polynomial 40,[55, 7, 17, 6, 36],⟨areaIndex (0,5,9),true,(109347/500000)⟩⟩, .regular ⟨.polynomial 56,[18, 166, 0, 168, 35],⟨areaIndex (0,5,8),true,(12951/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12951/125000)⟩, ⟨areaIndex (0,5,9),true,(109347/500000)⟩, ⟨areaIndex (4,8,9),true,(74103/500000)⟩,
   ⟨areaIndex (3,7,9),true,(130027/1000000)⟩, ⟨areaIndex (2,3,7),true,(36917/250000)⟩, ⟨areaIndex (1,3,7),true,(76313/500000)⟩,
   ⟨areaIndex (1,3,9),true,(114497/1000000)⟩, ⟨areaIndex (0,3,9),true,(9209/50000)⟩, ⟨areaIndex (2,5,9),true,(96973/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(66961/200000)⟩, ⟨areaIndex (4,5,9),true,(33829/100000)⟩, ⟨areaIndex (3,5,9),true,(401733/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 57,[17, 167, 58, 169, 36],⟨areaIndex (1,5,8),true,(663/6250)⟩⟩, .regular ⟨.polynomial 41,[14, 168, 177, 11, 61],⟨areaIndex (4,5,8),true,(99943/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[182, 11, 179, 172, 36],⟨areaIndex (4,5,7),true,(13849/125000)⟩⟩, .regular ⟨.polynomial 58,[34, 25, 205, 50, 182],⟨areaIndex (0,8,9),false,(311911/500000)⟩⟩,
   .regular ⟨.polynomial 42,[193, 6, 52, 16, 31],⟨areaIndex (2,4,9),true,(106411/1000000)⟩⟩, .regular ⟨.polynomial 43,[76, 190, 184, 62, 207, 20, 60],⟨areaIndex (0,3,8),true,(29043/125000)⟩⟩,
   .regular ⟨.polynomial 44,[213, 180, 208, 10, 31, 186, 29],⟨areaIndex (0,3,7),true,(84263/500000)⟩⟩, .regular ⟨.polynomial 59,[27, 177, 8, 187, 14, 4, 67],⟨areaIndex (0,4,7),true,(66913/500000)⟩⟩,
   .regular ⟨.polynomial 46,[202, 178, 66, 188, 14, 5, 68],⟨areaIndex (1,4,7),true,(12747/100000)⟩⟩, .regular ⟨.polynomial 47,[59, 179, 57, 189, 198, 180, 36],⟨areaIndex (2,4,7),true,(108319/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[218, 8, 25, 212, 67, 189, 172],⟨areaIndex (2,4,8),true,(82441/500000)⟩⟩, .regular ⟨.polynomial 60,[219, 178, 31, 59, 68, 58, 67],⟨areaIndex (0,8,9),true,(85117/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(85117/500000)⟩, ⟨areaIndex (2,4,8),true,(82441/500000)⟩, ⟨areaIndex (2,4,7),true,(108319/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(12747/100000)⟩, ⟨areaIndex (0,4,7),true,(66913/500000)⟩, ⟨areaIndex (0,3,7),true,(84263/500000)⟩,
   ⟨areaIndex (0,3,8),true,(29043/125000)⟩, ⟨areaIndex (2,4,9),true,(106411/1000000)⟩, ⟨areaIndex (0,8,9),false,(311911/500000)⟩,
   ⟨areaIndex (4,5,7),true,(13849/125000)⟩, ⟨areaIndex (4,5,8),true,(99943/1000000)⟩, ⟨areaIndex (1,5,8),true,(663/6250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[5, 4, 192],⟨areaIndex (0,3,4),true,(49419/125000)⟩⟩, .regular ⟨.polynomial 50,[215, 13, 11],⟨areaIndex (0,4,5),true,(296551/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 58, 183],⟨areaIndex (0,5,7),true,(40169/125000)⟩⟩, .regular ⟨.polynomial 51,[20, 6, 195],⟨areaIndex (1,3,4),true,(46637/125000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 67, 185],⟨areaIndex (1,5,7),true,(346581/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 7, 197],⟨areaIndex (2,3,4),true,(348987/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 203, 16],⟨areaIndex (2,4,5),true,(14313/40000)⟩⟩, .regular ⟨.polynomial 52,[199, 196, 16],⟨areaIndex (3,4,5),true,(37099/125000)⟩⟩,
   .regular ⟨.polynomial 17,[200, 23, 190],⟨areaIndex (3,4,9),true,(316027/1000000)⟩⟩, .regular ⟨.polynomial 19,[19, 23, 188],⟨areaIndex (4,5,9),true,(341149/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(134747/250000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(56411/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(56411/100000)⟩, ⟨areaIndex (3,4,9),false,(134747/250000)⟩, ⟨areaIndex (4,5,9),true,(341149/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(316027/1000000)⟩, ⟨areaIndex (3,4,5),true,(37099/125000)⟩, ⟨areaIndex (2,4,5),true,(14313/40000)⟩,
   ⟨areaIndex (2,3,4),true,(348987/1000000)⟩, ⟨areaIndex (1,5,7),true,(346581/1000000)⟩, ⟨areaIndex (1,3,4),true,(46637/125000)⟩,
   ⟨areaIndex (0,5,7),true,(40169/125000)⟩, ⟨areaIndex (0,4,5),true,(296551/1000000)⟩, ⟨areaIndex (0,3,4),true,(49419/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(116669/200000)⟩⟩, .regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(119601/250000)⟩⟩,
   .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [220, 1] ⟨areaIndex (1,5,9),true,(201627/1000000)⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (0,2,5),true,(296551/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,5),false,(87901/125000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(651013/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(25687/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[194, 211, 23, 24, 236, 220, 26],⟨areaIndex (2,7,9),true,(95877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[193, 30, 32, 234, 246, 16, 226],⟨areaIndex (1,3,8),true,(29877/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[194, 31, 33, 235, 68, 24, 16],⟨areaIndex (1,7,8),true,(38757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[195, 32, 34, 236, 242, 16, 49],⟨areaIndex (2,3,8),true,(3593/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[196, 33, 35, 237, 76, 25, 49],⟨areaIndex (2,7,8),true,(171033/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(171033/1000000)⟩, ⟨areaIndex (2,3,8),true,(3593/12500)⟩, ⟨areaIndex (1,7,8),true,(38757/250000)⟩,
   ⟨areaIndex (1,3,8),true,(29877/125000)⟩, ⟨areaIndex (2,7,9),true,(95877/1000000)⟩, ⟨areaIndex (2,3,4),false,(25687/40000)⟩,
   ⟨areaIndex (2,4,5),false,(651013/1000000)⟩, ⟨areaIndex (2,3,5),false,(87901/125000)⟩, ⟨areaIndex (0,2,5),true,(296551/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(201627/1000000)⟩, ⟨areaIndex (3,4,5),false,(119601/250000)⟩, ⟨areaIndex (3,5,9),false,(116669/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[197, 34, 36, 238, 241, 31, 44],⟨areaIndex (2,8,9),true,(95939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[198, 35, 37, 239, 44, 16, 48],⟨areaIndex (3,8,9),true,(9633/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[7, 218, 28, 42, 59, 203],⟨areaIndex (0,2,7),false,(177443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 37, 224, 28, 7, 209, 48],⟨areaIndex (7,8,9),true,(154683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[78, 209, 4, 225, 204, 1],⟨areaIndex (0,2,8),false,(319431/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 38, 218, 221, 249, 248, 13],⟨areaIndex (0,2,7),true,(52939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[16, 39, 219, 222, 26, 236],⟨areaIndex (1,3,7),true,(163729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[17, 40, 220, 223, 25, 58],⟨areaIndex (2,3,7),true,(39653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[18, 41, 221, 224, 23, 55],⟨areaIndex (3,7,9),true,(139529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[19, 42, 222, 225, 20, 21],⟨areaIndex (5,7,9),false,(233103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[74, 217, 220, 226, 260, 259, 78],⟨areaIndex (0,1,7),true,(118513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[24, 217, 2, 227, 41, 249, 35],⟨areaIndex (0,7,8),true,(130369/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(130369/1000000)⟩, ⟨areaIndex (0,1,7),true,(118513/1000000)⟩, ⟨areaIndex (5,7,9),false,(233103/500000)⟩,
   ⟨areaIndex (3,7,9),true,(139529/1000000)⟩, ⟨areaIndex (2,3,7),true,(39653/250000)⟩, ⟨areaIndex (1,3,7),true,(163729/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(52939/200000)⟩, ⟨areaIndex (0,2,8),false,(319431/500000)⟩, ⟨areaIndex (7,8,9),true,(154683/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(177443/250000)⟩, ⟨areaIndex (3,8,9),true,(9633/40000)⟩, ⟨areaIndex (2,8,9),true,(95939/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[25, 218, 3, 228, 25],⟨areaIndex (3,7,9),false,(88247/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[24, 216, 11, 225, 263, 261, 258],⟨areaIndex (0,1,8),true,(1598/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[25, 217, 12, 226, 258, 22, 255],⟨areaIndex (0,2,8),true,(49719/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[26, 218, 13, 227, 213, 58],⟨areaIndex (0,3,8),false,(285071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[27, 219, 14, 228, 23, 241],⟨areaIndex (2,3,8),false,(116041/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[28, 220, 15, 229, 27, 30],⟨areaIndex (3,4,8),false,(428049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[29, 221, 16, 230, 29],⟨areaIndex (3,8,9),false,(79469/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[30, 222, 17, 231, 35, 33],⟨areaIndex (4,5,8),true,(101703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[10, 16, 223, 225, 41, 57],⟨areaIndex (0,5,8),true,(107729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[11, 17, 224, 226, 40, 30],⟨areaIndex (1,5,8),true,(109357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[12, 18, 225, 227, 28, 48, 53],⟨areaIndex (2,4,8),false,(348447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[13, 19, 226, 228, 35, 229],⟨areaIndex (4,8,9),false,(160249/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(160249/500000)⟩, ⟨areaIndex (2,4,8),false,(348447/1000000)⟩, ⟨areaIndex (1,5,8),true,(109357/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(107729/1000000)⟩, ⟨areaIndex (4,5,8),true,(101703/1000000)⟩, ⟨areaIndex (3,8,9),false,(79469/200000)⟩,
   ⟨areaIndex (3,4,8),false,(428049/1000000)⟩, ⟨areaIndex (2,3,8),false,(116041/250000)⟩, ⟨areaIndex (0,3,8),false,(285071/500000)⟩,
   ⟨areaIndex (0,2,8),true,(49719/250000)⟩, ⟨areaIndex (0,1,8),true,(1598/15625)⟩, ⟨areaIndex (3,7,9),false,(88247/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 27 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [7, 19] ⟨areaIndex (0,2,3),false,(709087/1000000)⟩, .support 63 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (1156/625)⟩ [6, 57] ⟨areaIndex (0,3,9),false,(299781/500000)⟩,
   .regular ⟨.polynomial 53,[56, 5, 238],⟨areaIndex (0,3,5),true,(433073/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 15, 232],⟨areaIndex (0,5,7),true,(165549/500000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 55, 244],⟨areaIndex (1,3,4),true,(384199/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 31, 234],⟨areaIndex (1,5,7),true,(71477/200000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 56, 246],⟨areaIndex (2,3,4),true,(359931/1000000)⟩⟩, .regular ⟨.polynomial 31,[32, 252, 243],⟨areaIndex (2,3,5),true,(2959/6250)⟩⟩,
   .regular ⟨.polynomial 32,[253, 32, 237],⟨areaIndex (2,5,7),true,(357033/1000000)⟩⟩, .regular ⟨.polynomial 33,[249, 24, 239],⟨areaIndex (3,4,9),true,(325529/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[246, 32, 237],⟨areaIndex (3,5,9),true,(17073/40000)⟩⟩, .regular ⟨.polynomial 35,[15, 73, 238],⟨areaIndex (4,5,9),true,(342909/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(342909/1000000)⟩, ⟨areaIndex (3,5,9),true,(17073/40000)⟩, ⟨areaIndex (3,4,9),true,(325529/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(357033/1000000)⟩, ⟨areaIndex (2,3,5),true,(2959/6250)⟩, ⟨areaIndex (2,3,4),true,(359931/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(71477/200000)⟩, ⟨areaIndex (1,3,4),true,(384199/1000000)⟩, ⟨areaIndex (0,5,7),true,(165549/500000)⟩,
   ⟨areaIndex (0,3,5),true,(433073/1000000)⟩, ⟨areaIndex (0,3,9),false,(299781/500000)⟩, ⟨areaIndex (0,2,3),false,(709087/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[241, 239, 32],⟨areaIndex (5,7,9),true,(340683/1000000)⟩⟩, .regular ⟨.polynomial 55,[45, 262, 278, 5, 12],⟨areaIndex (2,5,9),true,(100987/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[282, 3, 11, 263, 45],⟨areaIndex (0,3,9),true,(49221/250000)⟩⟩, .regular ⟨.polynomial 38,[272, 4, 269, 264, 46],⟨areaIndex (1,3,9),true,(118493/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 253, 270, 256, 50],⟨areaIndex (1,3,7),true,(2592/15625)⟩⟩, .regular ⟨.polynomial 3,[10, 254, 9, 257, 51],⟨areaIndex (2,3,7),true,(40501/250000)⟩⟩,
   .regular ⟨.polynomial 39,[258, 7, 8, 255, 52],⟨areaIndex (3,7,9),true,(73127/500000)⟩⟩, .regular ⟨.polynomial 6,[281, 9, 280, 258, 242],⟨areaIndex (4,8,9),true,(75091/500000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 9, 17, 6, 51],⟨areaIndex (0,5,9),true,(24219/100000)⟩⟩, .regular ⟨.polynomial 56,[17, 248, 0, 250, 35],⟨areaIndex (0,5,8),true,(2859/25000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 249, 55, 251, 36],⟨areaIndex (1,5,8),true,(111513/1000000)⟩⟩, .regular ⟨.polynomial 41,[63, 250, 259, 11, 58],⟨areaIndex (4,5,8),true,(3187/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(3187/31250)⟩, ⟨areaIndex (1,5,8),true,(111513/1000000)⟩, ⟨areaIndex (0,5,8),true,(2859/25000)⟩,
   ⟨areaIndex (0,5,9),true,(24219/100000)⟩, ⟨areaIndex (4,8,9),true,(75091/500000)⟩, ⟨areaIndex (3,7,9),true,(73127/500000)⟩,
   ⟨areaIndex (2,3,7),true,(40501/250000)⟩, ⟨areaIndex (1,3,7),true,(2592/15625)⟩, ⟨areaIndex (1,3,9),true,(118493/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(49221/250000)⟩, ⟨areaIndex (2,5,9),true,(100987/1000000)⟩, ⟨areaIndex (5,7,9),true,(340683/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 8,[264, 11, 261, 254, 35],⟨areaIndex (4,5,7),true,(5713/50000)⟩⟩, .regular ⟨.polynomial 65,[33, 26, 287, 50, 264],⟨areaIndex (0,2,8),false,(123249/200000)⟩⟩,
   .regular ⟨.polynomial 58,[34, 26, 288, 48, 265],⟨areaIndex (0,8,9),false,(574669/1000000)⟩⟩, .regular ⟨.polynomial 66,[292, 16, 6, 276, 25],⟨areaIndex (2,5,9),true,(103773/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[277, 8, 51, 18, 33],⟨areaIndex (2,4,9),true,(113749/1000000)⟩⟩, .regular ⟨.polynomial 44,[296, 263, 291, 11, 38, 269, 30],⟨areaIndex (0,3,7),true,(187567/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[27, 260, 9, 270, 15, 5, 65],⟨areaIndex (0,4,7),true,(146217/1000000)⟩⟩, .regular ⟨.polynomial 46,[285, 261, 64, 271, 15, 6, 66],⟨areaIndex (1,4,7),true,(32537/250000)⟩⟩,
   .regular ⟨.polynomial 47,[57, 262, 55, 272, 281, 263, 37],⟨areaIndex (2,4,7),true,(55749/500000)⟩⟩, .regular ⟨.polynomial 48,[301, 9, 25, 295, 65, 272, 255],⟨areaIndex (2,4,8),true,(170683/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[23, 0, 6, 273, 283, 10, 65],⟨areaIndex (4,8,9),true,(79129/500000)⟩⟩, .regular ⟨.polynomial 67,[66, 35, 24, 1, 284, 11, 274],⟨areaIndex (2,5,9),false,(51269/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(51269/100000)⟩, ⟨areaIndex (4,8,9),true,(79129/500000)⟩, ⟨areaIndex (2,4,8),true,(170683/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(55749/500000)⟩, ⟨areaIndex (1,4,7),true,(32537/250000)⟩, ⟨areaIndex (0,4,7),true,(146217/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(187567/1000000)⟩, ⟨areaIndex (2,4,9),true,(113749/1000000)⟩, ⟨areaIndex (2,5,9),true,(103773/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(574669/1000000)⟩, ⟨areaIndex (0,2,8),false,(123249/200000)⟩, ⟨areaIndex (4,5,7),true,(5713/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 68,[83, 263, 275, 15, 298, 25, 72],⟨areaIndex (0,3,8),true,(7979/31250)⟩⟩, .regular ⟨.polynomial 60,[305, 264, 34, 60, 69, 59, 68],⟨areaIndex (0,8,9),true,(95531/500000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 7, 278],⟨areaIndex (0,3,4),true,(13337/31250)⟩⟩, .regular ⟨.polynomial 50,[301, 17, 15],⟨areaIndex (0,4,5),true,(9667/31250)⟩⟩,
   .regular ⟨.polynomial 61,[18, 52, 269],⟨areaIndex (0,5,7),true,(337729/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 9, 281],⟨areaIndex (1,3,4),true,(97259/250000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 68, 271],⟨areaIndex (1,5,7),true,(359541/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 10, 283],⟨areaIndex (2,3,4),true,(183251/500000)⟩⟩,
   .regular ⟨.polynomial 52,[284, 281, 19],⟨areaIndex (3,4,5),true,(15013/50000)⟩⟩, .regular ⟨.polynomial 17,[285, 26, 275],⟨areaIndex (3,4,9),true,(166127/500000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 11, 273],⟨areaIndex (4,5,9),true,(176621/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(105379/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(105379/200000)⟩, ⟨areaIndex (4,5,9),true,(176621/500000)⟩, ⟨areaIndex (3,4,9),true,(166127/500000)⟩,
   ⟨areaIndex (3,4,5),true,(15013/50000)⟩, ⟨areaIndex (2,3,4),true,(183251/500000)⟩, ⟨areaIndex (1,5,7),true,(359541/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(97259/250000)⟩, ⟨areaIndex (0,5,7),true,(337729/1000000)⟩, ⟨areaIndex (0,4,5),true,(9667/31250)⟩,
   ⟨areaIndex (0,3,4),true,(13337/31250)⟩, ⟨areaIndex (0,8,9),true,(95531/500000)⟩, ⟨areaIndex (0,3,8),true,(7979/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(547883/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(579877/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[39],⟨areaIndex (3,4,5),false,(7083/15625)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [305, 1] ⟨areaIndex (1,5,9),true,(203217/1000000)⟩,
   .support 69 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [79, 57] ⟨areaIndex (1,8,9),true,(146179/1000000)⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (0,2,5),true,(9667/31250)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(34987/50000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(316749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[279, 296, 25, 26, 321, 305, 27],⟨areaIndex (2,7,9),true,(48977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[278, 33, 35, 319, 70, 25, 14],⟨areaIndex (1,7,8),true,(791/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[279, 34, 36, 320, 326, 14, 50],⟨areaIndex (2,3,8),true,(18371/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[280, 35, 37, 321, 77, 26, 50],⟨areaIndex (2,7,8),true,(87887/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(87887/500000)⟩, ⟨areaIndex (2,3,8),true,(18371/62500)⟩, ⟨areaIndex (1,7,8),true,(791/5000)⟩,
   ⟨areaIndex (2,7,9),true,(48977/500000)⟩, ⟨areaIndex (2,4,5),false,(316749/500000)⟩, ⟨areaIndex (2,3,5),false,(34987/50000)⟩,
   ⟨areaIndex (0,2,5),true,(9667/31250)⟩, ⟨areaIndex (1,8,9),true,(146179/1000000)⟩, ⟨areaIndex (1,5,9),true,(203217/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(7083/15625)⟩, ⟨areaIndex (3,5,9),false,(579877/1000000)⟩, ⟨areaIndex (4,5,9),false,(547883/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[281, 36, 38, 322, 325, 31, 32],⟨areaIndex (2,8,9),true,(1233/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[282, 37, 39, 323, 46, 15, 50],⟨areaIndex (3,8,9),true,(258497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 38, 307, 28, 5, 292, 49],⟨areaIndex (7,8,9),true,(16053/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[12, 38, 300, 303, 331, 330, 9],⟨areaIndex (0,2,7),true,(6731/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[13, 39, 301, 304, 22, 318],⟨areaIndex (1,3,7),true,(88031/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[14, 40, 302, 305, 21, 57],⟨areaIndex (2,3,7),true,(172319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[15, 41, 303, 306, 20, 55],⟨areaIndex (3,7,9),true,(15573/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[16, 42, 304, 307, 17, 18],⟨areaIndex (5,7,9),false,(113587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[74, 299, 302, 308, 342, 341, 78],⟨areaIndex (0,1,7),true,(59603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[21, 299, 2, 309, 32, 331, 31],⟨areaIndex (0,7,8),true,(1737/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[22, 300, 3, 310, 22],⟨areaIndex (3,7,9),false,(68179/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, false⟩,[23, 301, 4, 311, 26, 24],⟨areaIndex (4,5,7),true,(57673/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(57673/500000)⟩, ⟨areaIndex (3,7,9),false,(68179/200000)⟩, ⟨areaIndex (0,7,8),true,(1737/12500)⟩,
   ⟨areaIndex (0,1,7),true,(59603/500000)⟩, ⟨areaIndex (5,7,9),false,(113587/250000)⟩, ⟨areaIndex (3,7,9),true,(15573/100000)⟩,
   ⟨areaIndex (2,3,7),true,(172319/1000000)⟩, ⟨areaIndex (1,3,7),true,(88031/500000)⟩, ⟨areaIndex (0,2,7),true,(6731/25000)⟩,
   ⟨areaIndex (7,8,9),true,(16053/100000)⟩, ⟨areaIndex (3,8,9),true,(258497/1000000)⟩, ⟨areaIndex (2,8,9),true,(1233/12500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[22, 299, 10, 308, 346, 344, 341],⟨areaIndex (0,1,8),true,(102327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[23, 300, 11, 309, 341, 19, 338],⟨areaIndex (0,2,8),true,(42283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[24, 301, 12, 310, 296, 59],⟨areaIndex (0,3,8),false,(566251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[25, 302, 13, 311, 20, 324],⟨areaIndex (2,3,8),false,(230189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[26, 303, 14, 312, 25, 28],⟨areaIndex (3,4,8),false,(409591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[27, 304, 15, 313, 27],⟨areaIndex (3,8,9),false,(393877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[28, 305, 16, 314, 33, 31],⟨areaIndex (4,5,8),true,(104807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[11, 16, 306, 308, 38, 58],⟨areaIndex (0,5,8),true,(59351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[12, 17, 307, 309, 37, 28],⟨areaIndex (1,5,8),true,(11519/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[13, 18, 308, 310, 25, 48, 52],⟨areaIndex (2,4,8),false,(328053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,5, true⟩,[14, 19, 309, 311, 73, 54],⟨areaIndex (2,5,8),true,(94321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[15, 20, 310, 312, 34, 313],⟨areaIndex (4,8,9),false,(76139/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(76139/250000)⟩, ⟨areaIndex (2,5,8),true,(94321/1000000)⟩, ⟨areaIndex (2,4,8),false,(328053/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11519/100000)⟩, ⟨areaIndex (0,5,8),true,(59351/500000)⟩, ⟨areaIndex (4,5,8),true,(104807/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(393877/1000000)⟩, ⟨areaIndex (3,4,8),false,(409591/1000000)⟩, ⟨areaIndex (2,3,8),false,(230189/500000)⟩,
   ⟨areaIndex (0,3,8),false,(566251/1000000)⟩, ⟨areaIndex (0,2,8),true,(42283/200000)⟩, ⟨areaIndex (0,1,8),true,(102327/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.support 27 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [8, 58] ⟨areaIndex (0,2,3),false,(345203/500000)⟩, .support 63 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (1156/625)⟩ [7, 58] ⟨areaIndex (0,3,9),false,(71427/125000)⟩,
   .regular ⟨.polynomial 53,[49, 6, 322],⟨areaIndex (0,3,5),true,(46703/100000)⟩⟩, .regular ⟨.polynomial 28,[7, 17, 316],⟨areaIndex (0,5,7),true,(175331/500000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 56, 328],⟨areaIndex (1,3,4),true,(39921/100000)⟩⟩, .regular ⟨.polynomial 29,[8, 31, 318],⟨areaIndex (1,5,7),true,(36639/100000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 57, 330],⟨areaIndex (2,3,4),true,(376817/1000000)⟩⟩, .regular ⟨.polynomial 31,[32, 8, 327],⟨areaIndex (2,3,5),true,(481257/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 32, 321],⟨areaIndex (2,5,7),true,(72619/200000)⟩⟩, .regular ⟨.polynomial 0,[333, 330, 21],⟨areaIndex (3,4,5),true,(150673/500000)⟩⟩,
   .regular ⟨.polynomial 33,[334, 27, 324],⟨areaIndex (3,4,9),true,(34173/100000)⟩⟩, .regular ⟨.polynomial 34,[331, 33, 322],⟨areaIndex (3,5,9),true,(444497/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(444497/1000000)⟩, ⟨areaIndex (3,4,9),true,(34173/100000)⟩, ⟨areaIndex (3,4,5),true,(150673/500000)⟩,
   ⟨areaIndex (2,5,7),true,(72619/200000)⟩, ⟨areaIndex (2,3,5),true,(481257/1000000)⟩, ⟨areaIndex (2,3,4),true,(376817/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(36639/100000)⟩, ⟨areaIndex (1,3,4),true,(39921/100000)⟩, ⟨areaIndex (0,5,7),true,(175331/500000)⟩,
   ⟨areaIndex (0,3,5),true,(46703/100000)⟩, ⟨areaIndex (0,3,9),false,(71427/125000)⟩, ⟨areaIndex (0,2,3),false,(345203/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[17, 61, 323],⟨areaIndex (4,5,9),true,(71213/200000)⟩⟩, .regular ⟨.polynomial 36,[326, 324, 34],⟨areaIndex (5,7,9),true,(34653/100000)⟩⟩,
   .regular ⟨.polynomial 70,[373, 6, 44, 355, 13],⟨areaIndex (1,2,5),true,(1664/15625)⟩⟩, .regular ⟨.polynomial 55,[45, 348, 364, 7, 14],⟨areaIndex (2,5,9),true,(1664/15625)⟩⟩,
   .regular ⟨.polynomial 71,[1, 349, 356, 8, 64],⟨areaIndex (1,2,3),true,(13327/125000)⟩⟩, .regular ⟨.polynomial 37,[369, 5, 14, 350, 46],⟨areaIndex (0,3,9),true,(104091/500000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 6, 356, 351, 47],⟨areaIndex (1,3,9),true,(130079/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 340, 357, 343, 52],⟨areaIndex (1,3,7),true,(3563/20000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 341, 12, 344, 53],⟨areaIndex (2,3,7),true,(176039/1000000)⟩⟩, .regular ⟨.polynomial 39,[345, 9, 10, 342, 54],⟨areaIndex (3,7,9),true,(161299/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 10, 19, 6, 51],⟨areaIndex (0,5,9),true,(4181/15625)⟩⟩, .regular ⟨.polynomial 56,[19, 334, 0, 336, 39],⟨areaIndex (0,5,8),true,(31637/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(31637/250000)⟩, ⟨areaIndex (0,5,9),true,(4181/15625)⟩, ⟨areaIndex (3,7,9),true,(161299/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(176039/1000000)⟩, ⟨areaIndex (1,3,7),true,(3563/20000)⟩, ⟨areaIndex (1,3,9),true,(130079/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(104091/500000)⟩, ⟨areaIndex (1,2,3),true,(13327/125000)⟩, ⟨areaIndex (2,5,9),true,(1664/15625)⟩,
   ⟨areaIndex (1,2,5),true,(1664/15625)⟩, ⟨areaIndex (5,7,9),true,(34653/100000)⟩, ⟨areaIndex (4,5,9),true,(71213/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 57,[18, 335, 56, 337, 40],⟨areaIndex (1,5,8),true,(7287/62500)⟩⟩, .regular ⟨.polynomial 72,[16, 336, 9, 338, 41],⟨areaIndex (2,5,8),true,(2403/25000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 337, 346, 13, 60],⟨areaIndex (4,5,8),true,(52717/500000)⟩⟩, .regular ⟨.polynomial 8,[351, 13, 348, 341, 40],⟨areaIndex (4,5,7),true,(29977/250000)⟩⟩,
   .regular ⟨.polynomial 65,[38, 351, 374, 53, 30],⟨areaIndex (0,3,8),true,(26313/100000)⟩⟩, .regular ⟨.polynomial 65,[38, 31, 375, 54, 352],⟨areaIndex (0,2,8),false,(56783/100000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 30, 376, 52, 353],⟨areaIndex (0,8,9),false,(265977/500000)⟩⟩, .regular ⟨.polynomial 66,[380, 19, 8, 364, 29],⟨areaIndex (2,5,9),true,(115893/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[365, 19, 0, 21, 66],⟨areaIndex (2,4,9),true,(62701/500000)⟩⟩, .regular ⟨.polynomial 74,[21, 43, 1, 4, 366, 9, 62],⟨areaIndex (0,8,9),true,(24337/125000)⟩⟩,
   .regular ⟨.polynomial 75,[27, 65, 357, 374, 84, 15, 42],⟨areaIndex (1,4,9),true,(224233/1000000)⟩⟩, .regular ⟨.polynomial 76,[386, 23, 2, 32, 384, 25, 64],⟨areaIndex (0,4,9),true,(170463/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(170463/500000)⟩, ⟨areaIndex (1,4,9),true,(224233/1000000)⟩, ⟨areaIndex (0,8,9),true,(24337/125000)⟩,
   ⟨areaIndex (2,4,9),true,(62701/500000)⟩, ⟨areaIndex (2,5,9),true,(115893/1000000)⟩, ⟨areaIndex (0,8,9),false,(265977/500000)⟩,
   ⟨areaIndex (0,2,8),false,(56783/100000)⟩, ⟨areaIndex (0,3,8),true,(26313/100000)⟩, ⟨areaIndex (4,5,7),true,(29977/250000)⟩,
   ⟨areaIndex (4,5,8),true,(52717/500000)⟩, ⟨areaIndex (2,5,8),true,(2403/25000)⟩, ⟨areaIndex (1,5,8),true,(7287/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 77,[382, 14, 2, 360, 0, 354, 36],⟨areaIndex (0,3,7),true,(212813/1000000)⟩⟩, .regular ⟨.polynomial 59,[34, 351, 14, 361, 19, 9, 71],⟨areaIndex (0,4,7),true,(5027/31250)⟩⟩,
   .regular ⟨.polynomial 46,[376, 352, 70, 362, 19, 10, 72],⟨areaIndex (1,4,7),true,(134731/1000000)⟩⟩, .regular ⟨.polynomial 78,[31, 353, 7, 363, 372, 11, 73],⟨areaIndex (2,4,7),true,(23/200)⟩⟩,
   .regular ⟨.polynomial 48,[392, 13, 32, 386, 70, 363, 42],⟨areaIndex (0,3,5),true,(94689/200000)⟩⟩, .regular ⟨.polynomial 48,[393, 14, 33, 387, 71, 364, 347],⟨areaIndex (2,4,8),true,(88233/500000)⟩⟩,
   .regular ⟨.polynomial 67,[30, 0, 10, 365, 375, 15, 71],⟨areaIndex (4,8,9),true,(86159/500000)⟩⟩, .regular ⟨.polynomial 67,[72, 43, 31, 1, 376, 16, 366],⟨areaIndex (2,5,9),false,(447549/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[89, 355, 367, 21, 390, 32, 79],⟨areaIndex (0,3,8),true,(284157/1000000)⟩⟩, .regular ⟨.polynomial 60,[397, 356, 4, 68, 75, 67, 74],⟨areaIndex (0,8,9),true,(211587/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 8, 370],⟨areaIndex (0,3,4),true,(466677/1000000)⟩⟩, .regular ⟨.polynomial 50,[393, 23, 20],⟨areaIndex (0,4,5),true,(162491/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(162491/500000)⟩, ⟨areaIndex (0,3,4),true,(466677/1000000)⟩, ⟨areaIndex (0,8,9),true,(211587/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(284157/1000000)⟩, ⟨areaIndex (2,5,9),false,(447549/1000000)⟩, ⟨areaIndex (4,8,9),true,(86159/500000)⟩,
   ⟨areaIndex (2,4,8),true,(88233/500000)⟩, ⟨areaIndex (0,3,5),true,(94689/200000)⟩, ⟨areaIndex (2,4,7),true,(23/200)⟩,
   ⟨areaIndex (1,4,7),true,(134731/1000000)⟩, ⟨areaIndex (0,4,7),true,(5027/31250)⟩, ⟨areaIndex (0,3,7),true,(212813/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 61,[24, 62, 361],⟨areaIndex (0,5,7),true,(89627/250000)⟩⟩, .regular ⟨.polynomial 51,[29, 10, 373],⟨areaIndex (1,3,4),true,(405881/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[25, 76, 363],⟨areaIndex (1,5,7),true,(22987/62500)⟩⟩, .regular ⟨.polynomial 14,[30, 11, 375],⟨areaIndex (2,3,4),true,(384039/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[77, 26, 372],⟨areaIndex (2,3,5),true,(30191/62500)⟩⟩, .regular ⟨.polynomial 16,[27, 77, 366],⟨areaIndex (2,5,7),true,(182447/500000)⟩⟩,
   .regular ⟨.polynomial 52,[378, 375, 26],⟨areaIndex (3,4,5),true,(76477/250000)⟩⟩, .regular ⟨.polynomial 17,[379, 33, 369],⟨areaIndex (3,4,9),true,(347299/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 13, 367],⟨areaIndex (4,5,9),true,(5793/15625)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(101877/200000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(266419/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(574229/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(574229/1000000)⟩, ⟨areaIndex (4,5,9),false,(266419/500000)⟩, ⟨areaIndex (3,4,9),false,(101877/200000)⟩,
   ⟨areaIndex (4,5,9),true,(5793/15625)⟩, ⟨areaIndex (3,4,9),true,(347299/1000000)⟩, ⟨areaIndex (3,4,5),true,(76477/250000)⟩,
   ⟨areaIndex (2,5,7),true,(182447/500000)⟩, ⟨areaIndex (2,3,5),true,(30191/62500)⟩, ⟨areaIndex (2,3,4),true,(384039/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22987/62500)⟩, ⟨areaIndex (1,3,4),true,(405881/1000000)⟩, ⟨areaIndex (0,5,7),true,(89627/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[48],⟨areaIndex (3,4,5),false,(10891/25000)⟩⟩, .support 80 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [26, 61] ⟨areaIndex (1,8,9),true,(39369/250000)⟩,
   .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [400, 2] ⟨areaIndex (1,5,9),true,(12863/62500)⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (0,2,5),true,(162491/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(173523/250000)⟩⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (2,4,5),false,(615961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[373, 390, 28, 29, 415, 399, 33],⟨areaIndex (2,7,9),true,(50889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[372, 40, 43, 413, 82, 28, 16],⟨areaIndex (1,7,8),true,(161127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[373, 41, 44, 414, 420, 16, 15],⟨areaIndex (2,3,8),true,(1887/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[374, 42, 45, 415, 89, 29, 15],⟨areaIndex (2,7,8),true,(9051/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[375, 43, 46, 416, 419, 37, 38],⟨areaIndex (2,8,9),true,(103411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[376, 44, 47, 417, 53, 15, 59],⟨areaIndex (3,8,9),true,(8573/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(8573/31250)⟩, ⟨areaIndex (2,8,9),true,(103411/1000000)⟩, ⟨areaIndex (2,7,8),true,(9051/50000)⟩,
   ⟨areaIndex (2,3,8),true,(1887/6250)⟩, ⟨areaIndex (1,7,8),true,(161127/1000000)⟩, ⟨areaIndex (2,7,9),true,(50889/500000)⟩,
   ⟨areaIndex (2,4,5),false,(615961/1000000)⟩, ⟨areaIndex (2,3,5),false,(173523/250000)⟩, ⟨areaIndex (0,2,5),true,(162491/500000)⟩,
   ⟨areaIndex (1,5,9),true,(12863/62500)⟩, ⟨areaIndex (1,8,9),true,(39369/250000)⟩, ⟨areaIndex (3,4,5),false,(10891/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 45, 46, 30, 5, 386, 58],⟨areaIndex (7,8,9),true,(5223/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[12, 45, 394, 397, 425, 424, 9],⟨areaIndex (0,2,7),true,(274169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[13, 46, 395, 398, 24, 412],⟨areaIndex (1,3,7),true,(186801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[14, 47, 396, 399, 23, 22],⟨areaIndex (2,3,7),true,(92553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 48, 397, 400, 11, 10],⟨areaIndex (2,5,7),false,(529239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[16, 49, 398, 401, 410, 44, 45],⟨areaIndex (2,7,9),true,(26201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[17, 50, 399, 402, 22, 66],⟨areaIndex (3,7,9),true,(169031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[18, 51, 400, 403, 19, 20],⟨areaIndex (5,7,9),false,(55351/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[87, 395, 398, 404, 438, 437, 91],⟨areaIndex (0,1,7),true,(119999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[23, 395, 2, 405, 36, 427, 35],⟨areaIndex (0,7,8),true,(2991/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[24, 396, 3, 406, 24],⟨areaIndex (3,7,9),false,(64677/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, false⟩,[25, 397, 4, 407, 28, 26],⟨areaIndex (4,5,7),true,(123539/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(123539/1000000)⟩, ⟨areaIndex (3,7,9),false,(64677/200000)⟩, ⟨areaIndex (0,7,8),true,(2991/20000)⟩,
   ⟨areaIndex (0,1,7),true,(119999/1000000)⟩, ⟨areaIndex (5,7,9),false,(55351/125000)⟩, ⟨areaIndex (3,7,9),true,(169031/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(26201/250000)⟩, ⟨areaIndex (2,5,7),false,(529239/1000000)⟩, ⟨areaIndex (2,3,7),true,(92553/500000)⟩,
   ⟨areaIndex (1,3,7),true,(186801/1000000)⟩, ⟨areaIndex (0,2,7),true,(274169/1000000)⟩, ⟨areaIndex (7,8,9),true,(5223/31250)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[24, 395, 12, 404, 442, 440, 437],⟨areaIndex (0,1,8),true,(102419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[25, 396, 13, 405, 437, 21, 434],⟨areaIndex (0,2,8),true,(113009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[26, 397, 14, 406, 392, 68],⟨areaIndex (0,3,8),false,(280667/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[27, 398, 15, 407, 22, 420],⟨areaIndex (2,3,8),false,(90841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[28, 399, 16, 408, 28],⟨areaIndex (3,8,9),false,(388229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[29, 400, 17, 409, 34, 32],⟨areaIndex (4,5,8),true,(109589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[10, 17, 401, 403, 41, 67],⟨areaIndex (0,5,8),true,(131493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[11, 18, 402, 404, 40, 28],⟨areaIndex (1,5,8),true,(120469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[12, 19, 403, 405, 26, 52, 59],⟨areaIndex (2,4,8),false,(306739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,5, true⟩,[13, 20, 404, 406, 39, 61],⟨areaIndex (2,5,8),true,(6311/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,7, true⟩,[14, 21, 405, 407, 17, 16],⟨areaIndex (2,7,8),false,(284923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[15, 22, 406, 408, 36, 409],⟨areaIndex (4,8,9),false,(28949/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(28949/100000)⟩, ⟨areaIndex (2,7,8),false,(284923/1000000)⟩, ⟨areaIndex (2,5,8),true,(6311/62500)⟩,
   ⟨areaIndex (2,4,8),false,(306739/1000000)⟩, ⟨areaIndex (1,5,8),true,(120469/1000000)⟩, ⟨areaIndex (0,5,8),true,(131493/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(109589/1000000)⟩, ⟨areaIndex (3,8,9),false,(388229/1000000)⟩, ⟨areaIndex (2,3,8),false,(90841/200000)⟩,
   ⟨areaIndex (0,3,8),false,(280667/500000)⟩, ⟨areaIndex (0,2,8),true,(113009/500000)⟩, ⟨areaIndex (0,1,8),true,(102419/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,7,9, false⟩,[16, 23, 407, 409, 16],⟨areaIndex (7,8,9),false,(32101/125000)⟩⟩, .support 27 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [9, 67] ⟨areaIndex (0,2,3),false,(32771/50000)⟩,
   .support 63 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (1156/625)⟩ [9, 67] ⟨areaIndex (0,3,9),false,(136241/250000)⟩, .regular ⟨.polynomial 53,[54, 8, 419],⟨areaIndex (0,3,5),true,(10173/20000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 18, 413],⟨areaIndex (0,5,7),true,(374043/1000000)⟩⟩, .regular ⟨.polynomial 54,[26, 62, 425],⟨areaIndex (1,3,4),true,(103633/250000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 34, 415],⟨areaIndex (1,5,7),true,(93649/250000)⟩⟩, .regular ⟨.polynomial 30,[27, 63, 427],⟨areaIndex (2,3,4),true,(196553/500000)⟩⟩,
   .regular ⟨.polynomial 31,[35, 10, 424],⟨areaIndex (2,3,5),true,(61987/125000)⟩⟩, .regular ⟨.polynomial 81,[63, 11, 15],⟨areaIndex (2,4,5),true,(387031/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 36, 419],⟨areaIndex (2,5,7),true,(93749/250000)⟩⟩, .regular ⟨.polynomial 0,[431, 428, 23],⟨areaIndex (3,4,5),true,(309539/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(309539/1000000)⟩, ⟨areaIndex (2,5,7),true,(93749/250000)⟩, ⟨areaIndex (2,4,5),true,(387031/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(61987/125000)⟩, ⟨areaIndex (2,3,4),true,(196553/500000)⟩, ⟨areaIndex (1,5,7),true,(93649/250000)⟩,
   ⟨areaIndex (1,3,4),true,(103633/250000)⟩, ⟨areaIndex (0,5,7),true,(374043/1000000)⟩, ⟨areaIndex (0,3,5),true,(10173/20000)⟩,
   ⟨areaIndex (0,3,9),false,(136241/250000)⟩, ⟨areaIndex (0,2,3),false,(32771/50000)⟩, ⟨areaIndex (7,8,9),false,(32101/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 33,[432, 29, 422],⟨areaIndex (3,4,9),true,(355031/1000000)⟩⟩, .regular ⟨.polynomial 34,[429, 37, 420],⟨areaIndex (3,5,9),true,(28771/62500)⟩⟩,
   .regular ⟨.polynomial 35,[20, 67, 421],⟨areaIndex (4,5,9),true,(374907/1000000)⟩⟩, .regular ⟨.polynomial 36,[424, 422, 38],⟨areaIndex (5,7,9),true,(22071/62500)⟩⟩,
   .regular ⟨.polynomial 70,[471, 7, 48, 95, 14],⟨areaIndex (1,2,5),true,(30807/250000)⟩⟩, .regular ⟨.polynomial 55,[49, 446, 462, 8, 15],⟨areaIndex (2,5,9),true,(116477/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[1, 447, 454, 9, 70],⟨areaIndex (1,2,3),true,(128653/1000000)⟩⟩, .regular ⟨.polynomial 37,[467, 5, 15, 448, 50],⟨areaIndex (0,3,9),true,(110351/500000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 6, 454, 449, 51],⟨areaIndex (1,3,9),true,(29637/200000)⟩⟩, .regular ⟨.polynomial 3,[13, 438, 12, 441, 56],⟨areaIndex (2,3,7),true,(189783/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[442, 8, 9, 439, 57],⟨areaIndex (3,7,9),true,(174063/1000000)⟩⟩, .regular ⟨.polynomial 64,[55, 9, 19, 5, 54],⟨areaIndex (0,5,9),true,(75223/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(75223/250000)⟩, ⟨areaIndex (3,7,9),true,(174063/1000000)⟩, ⟨areaIndex (2,3,7),true,(189783/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(29637/200000)⟩, ⟨areaIndex (0,3,9),true,(110351/500000)⟩, ⟨areaIndex (1,2,3),true,(128653/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(116477/1000000)⟩, ⟨areaIndex (1,2,5),true,(30807/250000)⟩, ⟨areaIndex (5,7,9),true,(22071/62500)⟩,
   ⟨areaIndex (4,5,9),true,(374907/1000000)⟩, ⟨areaIndex (3,5,9),true,(28771/62500)⟩, ⟨areaIndex (3,4,9),true,(355031/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 56,[19, 431, 0, 433, 40],⟨areaIndex (0,5,8),true,(17719/125000)⟩⟩, .regular ⟨.polynomial 57,[18, 432, 58, 434, 41],⟨areaIndex (1,5,8),true,(60949/500000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 433, 8, 435, 42],⟨areaIndex (2,5,8),true,(5161/50000)⟩⟩, .regular ⟨.polynomial 41,[15, 434, 443, 12, 63],⟨areaIndex (4,5,8),true,(2217/20000)⟩⟩,
   .regular ⟨.polynomial 8,[448, 12, 445, 438, 41],⟨areaIndex (4,5,7),true,(128301/1000000)⟩⟩, .regular ⟨.polynomial 65,[39, 448, 471, 56, 32],⟨areaIndex (0,3,8),true,(297117/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[39, 33, 472, 57, 449],⟨areaIndex (0,2,8),false,(64563/125000)⟩⟩, .regular ⟨.polynomial 58,[40, 31, 473, 55, 450],⟨areaIndex (0,8,9),false,(98199/200000)⟩⟩,
   .regular ⟨.polynomial 66,[477, 18, 8, 461, 29],⟨areaIndex (2,5,9),true,(64953/500000)⟩⟩, .regular ⟨.polynomial 73,[462, 18, 0, 20, 69],⟨areaIndex (2,4,9),true,(35259/250000)⟩⟩,
   .regular ⟨.polynomial 74,[20, 44, 1, 4, 463, 9, 65],⟨areaIndex (0,8,9),true,(224501/1000000)⟩⟩, .regular ⟨.polynomial 82,[23, 0, 21, 477, 22, 10, 72],⟨areaIndex (0,3,8),true,(305213/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(305213/1000000)⟩, ⟨areaIndex (0,8,9),true,(224501/1000000)⟩, ⟨areaIndex (2,4,9),true,(35259/250000)⟩,
   ⟨areaIndex (2,5,9),true,(64953/500000)⟩, ⟨areaIndex (0,8,9),false,(98199/200000)⟩, ⟨areaIndex (0,2,8),false,(64563/125000)⟩,
   ⟨areaIndex (0,3,8),true,(297117/1000000)⟩, ⟨areaIndex (4,5,7),true,(128301/1000000)⟩, ⟨areaIndex (4,5,8),true,(2217/20000)⟩,
   ⟨areaIndex (2,5,8),true,(5161/50000)⟩, ⟨areaIndex (1,5,8),true,(60949/500000)⟩, ⟨areaIndex (0,5,8),true,(17719/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 83,[27, 485, 32, 472, 68, 15, 34],⟨areaIndex (1,5,9),true,(108007/500000)⟩⟩, .regular ⟨.polynomial 75,[29, 71, 456, 473, 91, 16, 45],⟨areaIndex (1,4,9),true,(250991/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[87, 5, 25, 70, 18, 28, 69],⟨areaIndex (0,4,9),true,(376637/1000000)⟩⟩, .regular ⟨.polynomial 85,[492, 455, 481, 473, 50, 27, 441],⟨areaIndex (1,4,8),true,(9947/100000)⟩⟩,
   .regular ⟨.polynomial 86,[482, 26, 5, 28, 1, 456, 40],⟨areaIndex (0,3,5),true,(50893/100000)⟩⟩, .regular ⟨.polynomial 77,[483, 18, 6, 461, 2, 455, 41],⟨areaIndex (0,3,7),true,(62259/250000)⟩⟩,
   .regular ⟨.polynomial 87,[74, 66, 9, 6, 487, 458, 50],⟨areaIndex (0,5,9),true,(302621/1000000)⟩⟩, .regular ⟨.polynomial 59,[2, 453, 0, 463, 23, 14, 79],⟨areaIndex (0,4,7),true,(180747/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[478, 454, 7, 464, 23, 15, 80],⟨areaIndex (1,4,7),true,(36019/250000)⟩⟩, .regular ⟨.polynomial 78,[36, 455, 12, 465, 474, 16, 81],⟨areaIndex (2,4,7),true,(122131/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[494, 18, 37, 488, 78, 465, 49],⟨areaIndex (0,3,5),true,(264533/500000)⟩⟩, .regular ⟨.polynomial 48,[495, 19, 38, 489, 79, 466, 449],⟨areaIndex (2,4,8),true,(92193/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(92193/500000)⟩, ⟨areaIndex (0,3,5),true,(264533/500000)⟩, ⟨areaIndex (2,4,7),true,(122131/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(36019/250000)⟩, ⟨areaIndex (0,4,7),true,(180747/1000000)⟩, ⟨areaIndex (0,5,9),true,(302621/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(62259/250000)⟩, ⟨areaIndex (0,3,5),true,(50893/100000)⟩, ⟨areaIndex (1,4,8),true,(9947/100000)⟩,
   ⟨areaIndex (0,4,9),true,(376637/1000000)⟩, ⟨areaIndex (1,4,9),true,(250991/1000000)⟩, ⟨areaIndex (1,5,9),true,(108007/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 88,[450, 48, 34, 490, 28, 20, 467],⟨areaIndex (0,5,9),false,(672097/1000000)⟩⟩, .regular ⟨.polynomial 67,[35, 1, 16, 468, 478, 21, 80],⟨areaIndex (4,8,9),true,(94679/500000)⟩⟩,
   .regular ⟨.polynomial 67,[81, 50, 36, 2, 479, 22, 469],⟨areaIndex (2,5,9),false,(94753/250000)⟩⟩, .regular ⟨.polynomial 89,[499, 36, 4, 17, 83, 38, 82],⟨areaIndex (0,4,9),true,(99493/250000)⟩⟩,
   .regular ⟨.polynomial 68,[101, 459, 471, 9, 494, 38, 89],⟨areaIndex (0,3,8),true,(320253/1000000)⟩⟩, .regular ⟨.polynomial 90,[47, 460, 472, 16, 13, 39, 90],⟨areaIndex (1,3,8),true,(271393/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[502, 461, 7, 79, 86, 78, 85],⟨areaIndex (0,8,9),true,(23809/100000)⟩⟩, .regular ⟨.polynomial 13,[2, 30, 471],⟨areaIndex (0,3,5),true,(111001/200000)⟩⟩,
   .regular ⟨.polynomial 50,[498, 31, 28],⟨areaIndex (0,4,5),true,(172801/500000)⟩⟩, .regular ⟨.polynomial 91,[3, 31, 473],⟨areaIndex (1,3,5),true,(486291/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 86, 467],⟨areaIndex (1,5,7),true,(15041/40000)⟩⟩, .regular ⟨.polynomial 14,[37, 13, 479],⟨areaIndex (2,3,4),true,(202457/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(202457/500000)⟩, ⟨areaIndex (1,5,7),true,(15041/40000)⟩, ⟨areaIndex (1,3,5),true,(486291/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(172801/500000)⟩, ⟨areaIndex (0,3,5),true,(111001/200000)⟩, ⟨areaIndex (0,8,9),true,(23809/100000)⟩,
   ⟨areaIndex (1,3,8),true,(271393/1000000)⟩, ⟨areaIndex (0,3,8),true,(320253/1000000)⟩, ⟨areaIndex (0,4,9),true,(99493/250000)⟩,
   ⟨areaIndex (2,5,9),false,(94753/250000)⟩, ⟨areaIndex (4,8,9),true,(94679/500000)⟩, ⟨areaIndex (0,5,9),false,(672097/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 79,[87, 33, 476],⟨areaIndex (2,3,5),true,(24907/50000)⟩⟩, .regular ⟨.polynomial 15,[13, 34, 33],⟨areaIndex (2,4,5),true,(49807/125000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 88, 471],⟨areaIndex (2,5,7),true,(9431/25000)⟩⟩, .regular ⟨.polynomial 52,[483, 480, 34],⟨areaIndex (3,4,5),true,(314301/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[484, 41, 474],⟨areaIndex (3,4,9),true,(360063/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 15, 472],⟨areaIndex (4,5,9),true,(49151/125000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(486929/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(260037/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(141459/250000)⟩⟩, .regular ⟨.polynomial 22,[55],⟨areaIndex (3,4,5),false,(419801/1000000)⟩⟩,
   .support 80 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [32, 70] ⟨areaIndex (1,8,9),true,(35993/200000)⟩, .support 92 ⟨areaIndex (0,2,7), areaIndex (0,2,8), areaIndex (2,7,8), (1023/1000)⟩ [72, 40] ⟨areaIndex (0,2,7),false,(143869/250000)⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(143869/250000)⟩, ⟨areaIndex (1,8,9),true,(35993/200000)⟩, ⟨areaIndex (3,4,5),false,(419801/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(141459/250000)⟩, ⟨areaIndex (4,5,9),false,(260037/500000)⟩, ⟨areaIndex (3,4,9),false,(486929/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(49151/125000)⟩, ⟨areaIndex (3,4,9),true,(360063/1000000)⟩, ⟨areaIndex (3,4,5),true,(314301/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9431/25000)⟩, ⟨areaIndex (2,4,5),true,(49807/125000)⟩, ⟨areaIndex (2,3,5),true,(24907/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.support 93 ⟨areaIndex (0,7,9), areaIndex (0,8,9), areaIndex (7,8,9), (1023/1000)⟩ [71, 40] ⟨areaIndex (0,7,9),false,(24691/50000)⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [15, 4] ⟨areaIndex (1,5,9),true,(54329/250000)⟩,
   .regular ⟨.polynomial 24,[17],⟨areaIndex (0,2,5),true,(172801/500000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (2,3,5),false,(685699/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16],⟨areaIndex (2,4,5),false,(297543/500000)⟩⟩, .regular ⟨.polynomial 26,[15],⟨areaIndex (2,3,4),false,(75193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[481, 498, 34, 36, 523, 507, 44],⟨areaIndex (2,7,9),true,(108229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[480, 51, 54, 521, 94, 34, 20],⟨areaIndex (1,7,8),true,(165497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[481, 52, 55, 522, 528, 20, 19],⟨areaIndex (2,3,8),true,(78281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[482, 53, 56, 523, 103, 35, 18],⟨areaIndex (2,7,8),true,(3799/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[483, 54, 57, 524, 527, 48, 49],⟨areaIndex (2,8,9),true,(27529/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[484, 55, 58, 525, 63, 18, 69],⟨areaIndex (3,8,9),true,(58193/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(58193/200000)⟩, ⟨areaIndex (2,8,9),true,(27529/250000)⟩, ⟨areaIndex (2,7,8),true,(3799/20000)⟩,
   ⟨areaIndex (2,3,8),true,(78281/250000)⟩, ⟨areaIndex (1,7,8),true,(165497/1000000)⟩, ⟨areaIndex (2,7,9),true,(108229/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(75193/125000)⟩, ⟨areaIndex (2,4,5),false,(297543/500000)⟩, ⟨areaIndex (2,3,5),false,(685699/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(172801/500000)⟩, ⟨areaIndex (1,5,9),true,(54329/250000)⟩, ⟨areaIndex (0,7,9),false,(24691/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 504, 38, 62, 9, 28, 27],⟨areaIndex (0,5,7),true,(97029/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 57, 58, 37, 6, 495, 69],⟨areaIndex (7,8,9),true,(176439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[16, 57, 503, 506, 534, 533, 11],⟨areaIndex (0,2,7),true,(280403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[17, 58, 504, 507, 27, 26],⟨areaIndex (2,3,7),true,(25007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[18, 59, 505, 508, 12, 11],⟨areaIndex (2,5,7),false,(12843/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[19, 60, 506, 509, 518, 55, 56],⟨areaIndex (2,7,9),true,(111817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[20, 61, 507, 510, 25, 76],⟨areaIndex (3,7,9),true,(36349/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[21, 62, 508, 511, 22, 23],⟨areaIndex (5,7,9),false,(430347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,3, true⟩,[25, 502, 1, 512, 495, 72],⟨areaIndex (0,3,7),false,(443307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[26, 503, 2, 513, 40, 535, 38],⟨areaIndex (0,7,8),true,(82057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[27, 504, 3, 514, 27],⟨areaIndex (3,7,9),false,(300929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, false⟩,[28, 505, 4, 515, 31, 29],⟨areaIndex (4,5,7),true,(135129/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(135129/1000000)⟩, ⟨areaIndex (3,7,9),false,(300929/1000000)⟩, ⟨areaIndex (0,7,8),true,(82057/500000)⟩,
   ⟨areaIndex (0,3,7),false,(443307/1000000)⟩, ⟨areaIndex (5,7,9),false,(430347/1000000)⟩, ⟨areaIndex (3,7,9),true,(36349/200000)⟩,
   ⟨areaIndex (2,7,9),true,(111817/1000000)⟩, ⟨areaIndex (2,5,7),false,(12843/25000)⟩, ⟨areaIndex (2,3,7),true,(25007/125000)⟩,
   ⟨areaIndex (0,2,7),true,(280403/1000000)⟩, ⟨areaIndex (7,8,9),true,(176439/1000000)⟩, ⟨areaIndex (0,5,7),true,(97029/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[27, 503, 12, 512, 550, 548, 545],⟨areaIndex (0,1,8),true,(102559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[28, 504, 13, 513, 545, 22, 542],⟨areaIndex (0,2,8),true,(61353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[29, 505, 14, 514, 22, 527],⟨areaIndex (2,3,8),false,(445013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[30, 506, 15, 515, 30],⟨areaIndex (3,8,9),false,(94959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[31, 507, 16, 516, 36, 34],⟨areaIndex (4,5,8),true,(23257/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[9, 15, 508, 510, 503, 8, 81],⟨areaIndex (0,3,8),false,(1712/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[10, 16, 509, 511, 17, 59],⟨areaIndex (0,5,8),true,(149271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,9, true⟩,[11, 17, 510, 512, 54, 30],⟨areaIndex (0,8,9),false,(61041/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[12, 18, 511, 513, 45, 30],⟨areaIndex (1,5,8),true,(128223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[13, 19, 512, 514, 28, 59, 71],⟨areaIndex (2,4,8),false,(281013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,5, true⟩,[14, 20, 513, 515, 43, 73],⟨areaIndex (2,5,8),true,(27399/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,7, true⟩,[15, 21, 514, 516, 18, 17],⟨areaIndex (2,7,8),false,(133761/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(133761/500000)⟩, ⟨areaIndex (2,5,8),true,(27399/250000)⟩, ⟨areaIndex (2,4,8),false,(281013/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(128223/1000000)⟩, ⟨areaIndex (0,8,9),false,(61041/125000)⟩, ⟨areaIndex (0,5,8),true,(149271/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(1712/3125)⟩, ⟨areaIndex (4,5,8),true,(23257/200000)⟩, ⟨areaIndex (3,8,9),false,(94959/250000)⟩,
   ⟨areaIndex (2,3,8),false,(445013/1000000)⟩, ⟨areaIndex (0,2,8),true,(61353/250000)⟩, ⟨areaIndex (0,1,8),true,(102559/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[16, 22, 515, 517, 40, 518],⟨areaIndex (4,8,9),false,(68799/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,7,9, false⟩,[17, 23, 516, 518, 17],⟨areaIndex (7,8,9),false,(244347/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [11, 79] ⟨areaIndex (0,2,3),false,(77179/125000)⟩, .support 63 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (1156/625)⟩ [11, 7] ⟨areaIndex (0,3,9),false,(103219/200000)⟩,
   .regular ⟨.polynomial 53,[59, 9, 528],⟨areaIndex (0,3,5),true,(140631/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 19, 522],⟨areaIndex (0,5,7),true,(81277/200000)⟩⟩,
   .regular ⟨.polynomial 94,[60, 9, 530],⟨areaIndex (1,3,5),true,(61577/125000)⟩⟩, .regular ⟨.polynomial 29,[10, 35, 524],⟨areaIndex (1,5,7),true,(2417/6250)⟩⟩,
   .regular ⟨.polynomial 30,[28, 70, 536],⟨areaIndex (2,3,4),true,(415187/1000000)⟩⟩, .regular ⟨.polynomial 31,[36, 10, 533],⟨areaIndex (2,3,5),true,(12893/25000)⟩⟩,
   .regular ⟨.polynomial 81,[70, 11, 17],⟨areaIndex (2,4,5),true,(410267/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 37, 528],⟨areaIndex (2,5,7),true,(196273/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(196273/500000)⟩, ⟨areaIndex (2,4,5),true,(410267/1000000)⟩, ⟨areaIndex (2,3,5),true,(12893/25000)⟩,
   ⟨areaIndex (2,3,4),true,(415187/1000000)⟩, ⟨areaIndex (1,5,7),true,(2417/6250)⟩, ⟨areaIndex (1,3,5),true,(61577/125000)⟩,
   ⟨areaIndex (0,5,7),true,(81277/200000)⟩, ⟨areaIndex (0,3,5),true,(140631/250000)⟩, ⟨areaIndex (0,3,9),false,(103219/200000)⟩,
   ⟨areaIndex (0,2,3),false,(77179/125000)⟩, ⟨areaIndex (7,8,9),false,(244347/1000000)⟩, ⟨areaIndex (4,8,9),false,(68799/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 0,[540, 537, 24],⟨areaIndex (3,4,5),true,(321129/1000000)⟩⟩, .regular ⟨.polynomial 33,[541, 30, 531],⟨areaIndex (3,4,9),true,(73549/200000)⟩⟩,
   .regular ⟨.polynomial 34,[538, 38, 529],⟨areaIndex (3,5,9),true,(95393/200000)⟩⟩, .regular ⟨.polynomial 35,[22, 73, 530],⟨areaIndex (4,5,9),true,(398643/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[533, 531, 38],⟨areaIndex (5,7,9),true,(362439/1000000)⟩⟩, .regular ⟨.polynomial 70,[580, 7, 50, 106, 14],⟨areaIndex (1,2,5),true,(37423/250000)⟩⟩,
   .regular ⟨.polynomial 95,[51, 36, 571, 6, 54],⟨areaIndex (2,5,9),true,(130589/1000000)⟩⟩, .regular ⟨.polynomial 71,[1, 556, 563, 9, 76],⟨areaIndex (1,2,3),true,(6531/40000)⟩⟩,
   .regular ⟨.polynomial 37,[576, 5, 15, 557, 52],⟨areaIndex (0,3,9),true,(3692/15625)⟩⟩, .regular ⟨.polynomial 38,[1, 6, 14, 558, 53],⟨areaIndex (1,3,9),true,(5637/31250)⟩⟩,
   .regular ⟨.polynomial 3,[13, 547, 12, 550, 60],⟨areaIndex (2,3,7),true,(206227/1000000)⟩⟩, .regular ⟨.polynomial 39,[551, 8, 9, 548, 61],⟨areaIndex (3,7,9),true,(187131/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(187131/1000000)⟩, ⟨areaIndex (2,3,7),true,(206227/1000000)⟩, ⟨areaIndex (1,3,9),true,(5637/31250)⟩,
   ⟨areaIndex (0,3,9),true,(3692/15625)⟩, ⟨areaIndex (1,2,3),true,(6531/40000)⟩, ⟨areaIndex (2,5,9),true,(130589/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(37423/250000)⟩, ⟨areaIndex (5,7,9),true,(362439/1000000)⟩, ⟨areaIndex (4,5,9),true,(398643/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(95393/200000)⟩, ⟨areaIndex (3,4,9),true,(73549/200000)⟩, ⟨areaIndex (3,4,5),true,(321129/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 6,[574, 10, 80, 551, 23],⟨areaIndex (0,3,4),true,(527749/1000000)⟩⟩, .regular ⟨.polynomial 64,[58, 10, 20, 6, 57],⟨areaIndex (0,5,9),true,(347527/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 541, 0, 543, 42],⟨areaIndex (0,5,8),true,(162923/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 542, 551, 11, 66],⟨areaIndex (4,5,8),true,(1183/10000)⟩⟩,
   .regular ⟨.polynomial 8,[556, 11, 553, 546, 41],⟨areaIndex (4,5,7),true,(563/4000)⟩⟩, .regular ⟨.polynomial 65,[39, 556, 579, 56, 31],⟨areaIndex (0,3,8),true,(347281/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[36, 32, 580, 57, 557],⟨areaIndex (0,2,8),false,(447419/1000000)⟩⟩, .regular ⟨.polynomial 96,[41, 55, 1, 56, 40],⟨areaIndex (0,8,9),true,(246391/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[582, 56, 0, 559, 31],⟨areaIndex (0,3,8),true,(557/1600)⟩⟩, .regular ⟨.polynomial 97,[61, 548, 70, 550, 31],⟨areaIndex (1,5,8),true,(26297/200000)⟩⟩,
   .regular ⟨.polynomial 98,[60, 549, 59, 551, 32],⟨areaIndex (2,5,8),true,(114207/1000000)⟩⟩, .regular ⟨.polynomial 66,[588, 20, 9, 572, 31],⟨areaIndex (2,5,9),true,(37143/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(37143/250000)⟩, ⟨areaIndex (2,5,8),true,(114207/1000000)⟩, ⟨areaIndex (1,5,8),true,(26297/200000)⟩,
   ⟨areaIndex (0,3,8),true,(557/1600)⟩, ⟨areaIndex (0,8,9),true,(246391/1000000)⟩, ⟨areaIndex (0,2,8),false,(447419/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(347281/1000000)⟩, ⟨areaIndex (4,5,7),true,(563/4000)⟩, ⟨areaIndex (4,5,8),true,(1183/10000)⟩,
   ⟨areaIndex (0,5,8),true,(162923/1000000)⟩, ⟨areaIndex (0,5,9),true,(347527/1000000)⟩, ⟨areaIndex (0,3,4),true,(527749/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 73,[573, 20, 0, 22, 75],⟨areaIndex (2,4,9),true,(162079/1000000)⟩⟩, .regular ⟨.polynomial 74,[22, 47, 1, 4, 574, 10, 69],⟨areaIndex (0,8,9),true,(268231/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[25, 0, 23, 588, 24, 11, 78],⟨areaIndex (0,3,8),true,(183059/500000)⟩⟩, .regular ⟨.polynomial 83,[29, 596, 34, 583, 72, 17, 36],⟨areaIndex (1,5,9),true,(263377/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[31, 0, 27, 584, 29, 18, 72],⟨areaIndex (1,4,9),true,(155477/500000)⟩⟩, .regular ⟨.polynomial 84,[16, 5, 27, 74, 20, 30, 73],⟨areaIndex (0,4,9),true,(27567/62500)⟩⟩,
   .regular ⟨.polynomial 100,[569, 63, 592, 19, 3, 104, 42],⟨areaIndex (0,3,4),true,(132817/250000)⟩⟩, .regular ⟨.polynomial 85,[604, 567, 593, 36, 54, 30, 553],⟨areaIndex (1,4,8),true,(103349/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[594, 29, 6, 31, 2, 568, 43],⟨areaIndex (0,3,5),true,(623243/1000000)⟩⟩, .regular ⟨.polynomial 77,[595, 21, 7, 573, 3, 567, 44],⟨areaIndex (0,3,7),true,(302941/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[106, 22, 71, 574, 9, 568, 45],⟨areaIndex (2,3,7),true,(108683/500000)⟩⟩, .regular ⟨.polynomial 87,[80, 71, 11, 8, 600, 571, 56],⟨areaIndex (0,5,9),true,(183817/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(183817/500000)⟩, ⟨areaIndex (2,3,7),true,(108683/500000)⟩, ⟨areaIndex (0,3,7),true,(302941/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(623243/1000000)⟩, ⟨areaIndex (1,4,8),true,(103349/1000000)⟩, ⟨areaIndex (0,3,4),true,(132817/250000)⟩,
   ⟨areaIndex (0,4,9),true,(27567/62500)⟩, ⟨areaIndex (1,4,9),true,(155477/500000)⟩, ⟨areaIndex (1,5,9),true,(263377/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(183059/500000)⟩, ⟨areaIndex (0,8,9),true,(268231/1000000)⟩, ⟨areaIndex (2,4,9),true,(162079/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 59,[3, 566, 0, 576, 27, 19, 87],⟨areaIndex (0,4,7),true,(44327/200000)⟩⟩, .regular ⟨.polynomial 78,[39, 567, 13, 577, 586, 20, 88],⟨areaIndex (2,4,7),true,(26463/200000)⟩⟩,
   .regular ⟨.polynomial 48,[606, 22, 40, 600, 83, 577, 560],⟨areaIndex (2,4,8),true,(48741/250000)⟩⟩, .regular ⟨.polynomial 88,[36, 601, 3, 578, 30, 23, 50],⟨areaIndex (0,3,5),true,(158869/250000)⟩⟩,
   .regular ⟨.polynomial 88,[562, 51, 37, 602, 31, 24, 579],⟨areaIndex (0,5,9),false,(1903/3125)⟩⟩, .regular ⟨.polynomial 67,[38, 2, 17, 580, 590, 25, 85],⟨areaIndex (4,8,9),true,(212111/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[86, 53, 39, 3, 591, 26, 581],⟨areaIndex (2,5,9),false,(4744/15625)⟩⟩, .regular ⟨.polynomial 89,[611, 39, 3, 18, 88, 41, 87],⟨areaIndex (0,4,9),true,(234639/500000)⟩⟩,
   .regular ⟨.polynomial 102,[42, 48, 15, 581, 34, 27, 72],⟨areaIndex (1,3,4),true,(456659/1000000)⟩⟩, .regular ⟨.polynomial 68,[14, 572, 584, 9, 607, 42, 97],⟨areaIndex (0,3,8),true,(188757/500000)⟩⟩,
   .regular ⟨.polynomial 90,[1, 573, 585, 18, 14, 43, 98],⟨areaIndex (1,3,8),true,(158867/500000)⟩⟩, .regular ⟨.polynomial 103,[50, 574, 586, 23, 8, 44, 99],⟨areaIndex (2,3,8),true,(1331/4000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(1331/4000)⟩, ⟨areaIndex (1,3,8),true,(158867/500000)⟩, ⟨areaIndex (0,3,8),true,(188757/500000)⟩,
   ⟨areaIndex (1,3,4),true,(456659/1000000)⟩, ⟨areaIndex (0,4,9),true,(234639/500000)⟩, ⟨areaIndex (2,5,9),false,(4744/15625)⟩,
   ⟨areaIndex (4,8,9),true,(212111/1000000)⟩, ⟨areaIndex (0,5,9),false,(1903/3125)⟩, ⟨areaIndex (0,3,5),true,(158869/250000)⟩,
   ⟨areaIndex (2,4,8),true,(48741/250000)⟩, ⟨areaIndex (2,4,7),true,(26463/200000)⟩, ⟨areaIndex (0,4,7),true,(44327/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 104,[616, 43, 8, 78, 93, 36, 92],⟨areaIndex (0,7,9),true,(319521/1000000)⟩⟩, .regular ⟨.polynomial 105,[588, 0, 611, 37, 3, 579, 572],⟨areaIndex (7,8,9),true,(90169/500000)⟩⟩,
   .regular ⟨.polynomial 106,[31, 4, 71],⟨areaIndex (0,2,3),false,(257459/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 14, 591],⟨areaIndex (0,3,4),true,(77197/125000)⟩⟩,
   .regular ⟨.polynomial 50,[614, 37, 36],⟨areaIndex (0,4,5),true,(374223/1000000)⟩⟩, .regular ⟨.polynomial 107,[615, 9, 64],⟨areaIndex (0,8,9),true,(143541/500000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 94, 583],⟨areaIndex (1,5,7),true,(194991/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 17, 595],⟨areaIndex (2,3,4),true,(442681/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[8, 33, 592],⟨areaIndex (2,3,5),true,(539957/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 34, 41],⟨areaIndex (2,4,5),true,(427471/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 96, 587],⟨areaIndex (2,5,7),true,(397157/1000000)⟩⟩, .regular ⟨.polynomial 52,[599, 596, 42],⟨areaIndex (3,4,5),true,(1307/4000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(1307/4000)⟩, ⟨areaIndex (2,5,7),true,(397157/1000000)⟩, ⟨areaIndex (2,4,5),true,(427471/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(539957/1000000)⟩, ⟨areaIndex (2,3,4),true,(442681/1000000)⟩, ⟨areaIndex (1,5,7),true,(194991/500000)⟩,
   ⟨areaIndex (0,8,9),true,(143541/500000)⟩, ⟨areaIndex (0,4,5),true,(374223/1000000)⟩, ⟨areaIndex (0,3,4),true,(77197/125000)⟩,
   ⟨areaIndex (0,2,3),false,(257459/500000)⟩, ⟨areaIndex (7,8,9),true,(90169/500000)⟩, ⟨areaIndex (0,7,9),true,(319521/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 17,[600, 48, 590],⟨areaIndex (3,4,9),true,(373131/1000000)⟩⟩, .regular ⟨.polynomial 19,[45, 19, 588],⟨areaIndex (4,5,9),true,(423411/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[591, 589, 12],⟨areaIndex (5,7,9),true,(183169/500000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (3,4,9),false,(228363/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(253503/500000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(553387/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[63],⟨areaIndex (3,4,5),false,(100793/250000)⟩⟩, .support 92 ⟨areaIndex (0,2,7), areaIndex (0,2,8), areaIndex (2,7,8), (1023/1000)⟩ [79, 48] ⟨areaIndex (0,2,7),false,(475477/1000000)⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (0,2,5),true,(374223/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(2693/4000)⟩⟩,
   .regular ⟨.polynomial 26,[14],⟨areaIndex (2,4,5),false,(557319/1000000)⟩⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (2,3,4),false,(572529/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(572529/1000000)⟩, ⟨areaIndex (2,4,5),false,(557319/1000000)⟩, ⟨areaIndex (2,3,5),false,(2693/4000)⟩,
   ⟨areaIndex (0,2,5),true,(374223/1000000)⟩, ⟨areaIndex (0,2,7),false,(475477/1000000)⟩, ⟨areaIndex (3,4,5),false,(100793/250000)⟩,
   ⟨areaIndex (3,5,9),false,(553387/1000000)⟩, ⟨areaIndex (4,5,9),false,(253503/500000)⟩, ⟨areaIndex (3,4,9),false,(228363/500000)⟩,
   ⟨areaIndex (5,7,9),true,(183169/500000)⟩, ⟨areaIndex (4,5,9),true,(423411/1000000)⟩, ⟨areaIndex (3,4,9),true,(373131/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[595, 612, 35, 38, 637, 621, 47],⟨areaIndex (2,7,9),true,(2991/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[594, 57, 58, 635, 641, 17, 16],⟨areaIndex (2,3,8),true,(336097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[595, 58, 59, 636, 107, 36, 15],⟨areaIndex (2,7,8),true,(202759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[596, 59, 60, 637, 640, 50, 51],⟨areaIndex (2,8,9),true,(120447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[597, 60, 61, 638, 67, 15, 73],⟨areaIndex (3,8,9),true,(155479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 617, 39, 42, 8, 37, 24],⟨areaIndex (0,5,7),true,(2173/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[6, 618, 40, 43, 20, 18],⟨areaIndex (4,5,7),true,(144951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 615, 56, 5, 654, 653, 651],⟨areaIndex (0,1,8),true,(20573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 64, 57, 41, 7, 610, 17],⟨areaIndex (7,8,9),true,(7771/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[14, 2, 618, 621, 25, 24],⟨areaIndex (2,3,7),true,(45333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 3, 619, 622, 12, 11],⟨areaIndex (2,5,7),false,(49121/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[16, 4, 620, 623, 632, 58, 59],⟨areaIndex (2,7,9),true,(121753/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(121753/1000000)⟩, ⟨areaIndex (2,5,7),false,(49121/100000)⟩, ⟨areaIndex (2,3,7),true,(45333/200000)⟩,
   ⟨areaIndex (7,8,9),true,(7771/40000)⟩, ⟨areaIndex (0,1,8),true,(20573/200000)⟩, ⟨areaIndex (4,5,7),true,(144951/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(2173/5000)⟩, ⟨areaIndex (3,8,9),true,(155479/500000)⟩, ⟨areaIndex (2,8,9),true,(120447/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(202759/1000000)⟩, ⟨areaIndex (2,3,8),true,(336097/1000000)⟩, ⟨areaIndex (2,7,9),true,(2991/25000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[17, 5, 621, 624, 23, 81],⟨areaIndex (3,7,9),true,(49023/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[18, 6, 622, 625, 19, 20],⟨areaIndex (5,7,9),false,(415039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,3, true⟩,[22, 616, 1, 626, 609, 77],⟨areaIndex (0,3,7),false,(417503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[23, 617, 2, 627, 41, 649, 33],⟨areaIndex (0,7,8),true,(190453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[24, 618, 3, 628, 16, 637],⟨areaIndex (2,3,7),false,(20027/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, false⟩,[25, 619, 4, 629, 29, 27],⟨areaIndex (4,5,7),true,(611/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,4,8, false⟩,[26, 620, 5, 630, 629, 48],⟨areaIndex (4,7,8),true,(100001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[25, 618, 14, 627, 659, 22, 656],⟨areaIndex (0,2,8),true,(5481/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[6, 11, 619, 621, 614, 5, 83],⟨areaIndex (0,3,8),false,(526309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[7, 12, 620, 622, 15, 57],⟨areaIndex (0,5,8),true,(2247/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[8, 13, 621, 623, 39, 66],⟨areaIndex (1,5,8),true,(146401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[9, 14, 622, 624, 25, 6, 644],⟨areaIndex (2,3,8),false,(84499/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(84499/200000)⟩, ⟨areaIndex (1,5,8),true,(146401/1000000)⟩, ⟨areaIndex (0,5,8),true,(2247/12500)⟩,
   ⟨areaIndex (0,3,8),false,(526309/1000000)⟩, ⟨areaIndex (0,2,8),true,(5481/20000)⟩, ⟨areaIndex (4,7,8),true,(100001/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(611/4000)⟩, ⟨areaIndex (2,3,7),false,(20027/62500)⟩, ⟨areaIndex (0,7,8),true,(190453/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(417503/1000000)⟩, ⟨areaIndex (5,7,9),false,(415039/1000000)⟩, ⟨areaIndex (3,7,9),true,(49023/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[10, 15, 623, 625, 25, 58, 71],⟨areaIndex (2,4,8),false,(24159/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,5, true⟩,[11, 16, 624, 626, 38, 73],⟨areaIndex (2,5,8),true,(30571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[12, 17, 625, 627, 8, 36],⟨areaIndex (4,5,8),true,(129103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[13, 18, 626, 628, 34, 629],⟨areaIndex (4,8,9),false,(32369/125000)⟩⟩,
   .regular ⟨.polynomial 53,[54, 6, 636],⟨areaIndex (0,3,5),true,(325137/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 13, 630],⟨areaIndex (0,5,7),true,(463213/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[55, 7, 638],⟨areaIndex (1,3,5),true,(111427/200000)⟩⟩, .regular ⟨.polynomial 30,[21, 65, 643],⟨areaIndex (2,3,4),true,(22599/50000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 6, 640],⟨areaIndex (2,3,5),true,(551381/1000000)⟩⟩, .regular ⟨.polynomial 81,[66, 7, 6],⟨areaIndex (2,4,5),true,(446351/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 31, 635],⟨areaIndex (2,5,7),true,(418043/1000000)⟩⟩, .regular ⟨.polynomial 0,[647, 644, 17],⟨areaIndex (3,4,5),true,(271/800)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(271/800)⟩, ⟨areaIndex (2,5,7),true,(418043/1000000)⟩, ⟨areaIndex (2,4,5),true,(446351/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(551381/1000000)⟩, ⟨areaIndex (2,3,4),true,(22599/50000)⟩, ⟨areaIndex (1,3,5),true,(111427/200000)⟩,
   ⟨areaIndex (0,5,7),true,(463213/1000000)⟩, ⟨areaIndex (0,3,5),true,(325137/500000)⟩, ⟨areaIndex (4,8,9),false,(32369/125000)⟩,
   ⟨areaIndex (4,5,8),true,(129103/1000000)⟩, ⟨areaIndex (2,5,8),true,(30571/250000)⟩, ⟨areaIndex (2,4,8),false,(24159/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 108,[648, 642, 17],⟨areaIndex (3,4,8),true,(286001/1000000)⟩⟩, .regular ⟨.polynomial 33,[649, 24, 639],⟨areaIndex (3,4,9),true,(95523/250000)⟩⟩,
   .regular ⟨.polynomial 34,[646, 33, 637],⟨areaIndex (3,5,9),true,(248479/500000)⟩⟩, .regular ⟨.polynomial 35,[12, 69, 638],⟨areaIndex (4,5,9),true,(217107/500000)⟩⟩,
   .regular ⟨.polynomial 36,[641, 639, 31],⟨areaIndex (5,7,9),true,(15211/40000)⟩⟩, .regular ⟨.polynomial 109,[687, 675, 33, 61, 20],⟨areaIndex (0,1,4),true,(147413/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[45, 105, 679, 13, 73],⟨areaIndex (0,2,3),true,(48903/200000)⟩⟩, .regular ⟨.polynomial 70,[690, 10, 46, 107, 64],⟨areaIndex (1,2,5),true,(218247/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[1, 10, 47, 12, 46],⟨areaIndex (0,2,4),true,(413339/1000000)⟩⟩, .regular ⟨.polynomial 95,[48, 33, 682, 10, 49],⟨areaIndex (2,5,9),true,(177591/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[2, 667, 674, 13, 75],⟨areaIndex (1,2,3),true,(235743/1000000)⟩⟩, .regular ⟨.polynomial 112,[15, 1, 668, 13, 49],⟨areaIndex (2,4,9),true,(180881/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(180881/1000000)⟩, ⟨areaIndex (1,2,3),true,(235743/1000000)⟩, ⟨areaIndex (2,5,9),true,(177591/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(413339/1000000)⟩, ⟨areaIndex (1,2,5),true,(218247/1000000)⟩, ⟨areaIndex (0,2,3),true,(48903/200000)⟩,
   ⟨areaIndex (0,1,4),true,(147413/1000000)⟩, ⟨areaIndex (5,7,9),true,(15211/40000)⟩, ⟨areaIndex (4,5,9),true,(217107/500000)⟩,
   ⟨areaIndex (3,5,9),true,(248479/500000)⟩, ⟨areaIndex (3,4,9),true,(95523/250000)⟩, ⟨areaIndex (3,4,8),true,(286001/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 38,[1, 9, 17, 669, 50],⟨areaIndex (1,3,9),true,(250973/1000000)⟩⟩, .regular ⟨.polynomial 113,[18, 11, 0, 13, 55],⟨areaIndex (1,3,4),true,(53831/100000)⟩⟩,
   .regular ⟨.polynomial 114,[8, 13, 684, 0, 645],⟨areaIndex (1,4,8),true,(29351/250000)⟩⟩, .regular ⟨.polynomial 4,[6, 14, 685, 19, 26],⟨areaIndex (0,3,4),true,(663311/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[7, 14, 0, 4, 52],⟨areaIndex (0,4,9),true,(242707/500000)⟩⟩, .regular ⟨.polynomial 6,[648, 25, 687, 15, 16],⟨areaIndex (0,4,9),false,(293489/500000)⟩⟩,
   .regular ⟨.polynomial 116,[646, 26, 3, 16, 17],⟨areaIndex (1,4,9),false,(572329/1000000)⟩⟩, .regular ⟨.polynomial 40,[58, 14, 25, 9, 44],⟨areaIndex (0,5,9),true,(457177/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[36, 19, 690, 54, 31],⟨areaIndex (0,3,8),true,(28363/62500)⟩⟩, .regular ⟨.polynomial 65,[37, 20, 691, 55, 36],⟨areaIndex (2,4,8),true,(20831/100000)⟩⟩,
   .regular ⟨.polynomial 96,[38, 53, 1, 54, 34],⟨areaIndex (0,8,9),true,(13243/40000)⟩⟩, .regular ⟨.polynomial 117,[35, 31, 1, 54, 22],⟨areaIndex (2,8,9),false,(3121/20000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(3121/20000)⟩, ⟨areaIndex (0,8,9),true,(13243/40000)⟩, ⟨areaIndex (2,4,8),true,(20831/100000)⟩,
   ⟨areaIndex (0,3,8),true,(28363/62500)⟩, ⟨areaIndex (0,5,9),true,(457177/1000000)⟩, ⟨areaIndex (1,4,9),false,(572329/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(293489/500000)⟩, ⟨areaIndex (0,4,9),true,(242707/500000)⟩, ⟨areaIndex (0,3,4),true,(663311/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(29351/250000)⟩, ⟨areaIndex (1,3,4),true,(53831/100000)⟩, ⟨areaIndex (1,3,9),true,(250973/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 118,[701, 12, 7, 688, 5],⟨areaIndex (0,2,9),true,(27067/250000)⟩⟩, .regular ⟨.polynomial 119,[0, 56, 2, 682, 1],⟨areaIndex (0,3,9),true,(103263/250000)⟩⟩,
   .regular ⟨.polynomial 120,[0, 22, 6, 24, 68],⟨areaIndex (0,4,9),true,(639763/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(639763/1000000)⟩, ⟨areaIndex (0,3,9),true,(103263/250000)⟩, ⟨areaIndex (0,2,9),true,(27067/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 0) (u := 9)
    (index := areaIndex (0,4,9)) (low := (639763/1000000))
    (high := (293489/500000)) hb55
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmmStage0
