module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(117919/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(135963/200000)), ((132567/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((5239/10000),(907/1000)), ((47523/250000),(386637/500000)), ((21133/200000),(502317/1000000)), ((565851/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(51331/100000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,4,5),false,(109487378789/200000000000)⟩, ⟨areaIndex (2,4,5),false,(96823633473/125000000000)⟩,
   ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(173882389537/200000000000)⟩, ⟨areaIndex (0,1,4),false,(64289578701/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(155363712217/200000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(429501104169/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(26882003583/200000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(462845575329/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(15778479493/50000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(16978495831/50000000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (109487378789/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (96823633473/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98284231301/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (173882389537/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (64289578701/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (155363712217/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (429501104169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (26882003583/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (462845575329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (15778479493/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (16978495831/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 2 1 3 4 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 2 3 4 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 7 0 1 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 9 0 1 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 8 0 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-1023/1000),[(1,3,4)]), ((-1023/1000),[(1,4,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,5,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 8 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 8 0 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 0 2 3 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .six 4 8 0 1 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 48, 37],⟨areaIndex (0,1,7),false,(590819/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 46, 19],⟨areaIndex (0,5,8),false,(412331/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 22, 20],⟨areaIndex (3,4,8),false,(361437/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 27, 49, 35, 5],⟨areaIndex (0,3,4),true,(222803/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 22, 49, 32, 12],⟨areaIndex (2,4,8),true,(102051/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 23, 40, 25, 6],⟨areaIndex (1,5,8),true,(63013/500000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 24, 34, 26, 7],⟨areaIndex (2,5,8),true,(3963/31250)⟩⟩, .regular ⟨.polynomial 7,[46, 56, 28, 63, 43, 57, 20],⟨areaIndex (1,4,9),true,(1583/15625)⟩⟩,
   .regular ⟨.polynomial 8,[31, 57, 25, 59, 27, 58, 8],⟨areaIndex (0,2,7),true,(117211/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 57, 55, 46, 62, 32, 23],⟨areaIndex (3,5,7),true,(23543/250000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 27, 47, 54, 58, 2, 10],⟨areaIndex (0,1,7),true,(57313/500000)⟩⟩, .regular ⟨.polynomial 11,[32, 54, 55, 31, 58, 29, 22],⟨areaIndex (5,8,9),true,(4133/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(4133/40000)⟩, ⟨areaIndex (0,1,7),true,(57313/500000)⟩, ⟨areaIndex (3,5,7),true,(23543/250000)⟩,
   ⟨areaIndex (0,2,7),true,(117211/1000000)⟩, ⟨areaIndex (1,4,9),true,(1583/15625)⟩, ⟨areaIndex (2,5,8),true,(3963/31250)⟩,
   ⟨areaIndex (1,5,8),true,(63013/500000)⟩, ⟨areaIndex (2,4,8),true,(102051/1000000)⟩, ⟨areaIndex (0,3,4),true,(222803/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(361437/1000000)⟩, ⟨areaIndex (0,5,8),false,(412331/1000000)⟩, ⟨areaIndex (0,1,7),false,(590819/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 29, 8, 38, 62, 31, 15],⟨areaIndex (0,7,9),true,(28857/250000)⟩⟩, .regular ⟨.polynomial 13,[37, 39, 41, 32, 44, 30, 16],⟨areaIndex (5,7,9),true,(8793/62500)⟩⟩,
   .regular ⟨.polynomial 14,[3, 62, 51],⟨areaIndex (0,1,3),true,(150313/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 63, 45],⟨areaIndex (0,2,3),true,(303211/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 3, 35],⟨areaIndex (0,3,9),true,(75357/250000)⟩⟩, .regular ⟨.polynomial 17,[51, 11, 35],⟨areaIndex (1,4,5),true,(156013/500000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 11, 36],⟨areaIndex (2,4,5),true,(321867/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 38, 5],⟨areaIndex (3,5,9),true,(16393/50000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 36, 8],⟨areaIndex (4,5,9),true,(11573/40000)⟩⟩, .support 21 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (1023/1000)⟩ [60, 21] ⟨areaIndex (1,4,9),true,(5889/40000)⟩,
   .regular ⟨.polynomial 22,[68],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[47],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(5889/40000)⟩,
   ⟨areaIndex (4,5,9),true,(11573/40000)⟩, ⟨areaIndex (3,5,9),true,(16393/50000)⟩, ⟨areaIndex (2,4,5),true,(321867/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(156013/500000)⟩, ⟨areaIndex (0,3,9),true,(75357/250000)⟩, ⟨areaIndex (0,2,3),true,(303211/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(150313/500000)⟩, ⟨areaIndex (5,7,9),true,(8793/62500)⟩, ⟨areaIndex (0,7,9),true,(28857/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[40, 62, 73, 14, 77, 34],⟨areaIndex (0,7,9),false,(587533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[34, 44, 69, 71, 79, 31],⟨areaIndex (1,5,8),false,(45403/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[35, 45, 70, 72, 11, 59, 58],⟨areaIndex (2,3,8),true,(61231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[36, 46, 71, 73, 78, 9],⟨areaIndex (2,4,8),true,(12851/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[37, 47, 72, 74, 77, 52, 19],⟨areaIndex (3,7,8),true,(46591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[38, 48, 73, 75, 74, 9],⟨areaIndex (4,8,9),true,(4701/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[39, 49, 74, 76, 18, 48, 17],⟨areaIndex (7,8,9),true,(51949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[33, 50, 52, 54, 16, 82, 9],⟨areaIndex (0,2,8),true,(146701/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[34, 51, 53, 55, 72, 38],⟨areaIndex (1,4,8),false,(393023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[35, 52, 54, 56, 72, 16],⟨areaIndex (1,5,8),true,(131637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[36, 53, 55, 57, 38, 11],⟨areaIndex (2,3,8),false,(591191/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(591191/1000000)⟩, ⟨areaIndex (1,5,8),true,(131637/1000000)⟩, ⟨areaIndex (1,4,8),false,(393023/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(146701/500000)⟩, ⟨areaIndex (7,8,9),true,(51949/500000)⟩, ⟨areaIndex (4,8,9),true,(4701/50000)⟩,
   ⟨areaIndex (3,7,8),true,(46591/500000)⟩, ⟨areaIndex (2,4,8),true,(12851/125000)⟩, ⟨areaIndex (2,3,8),true,(61231/200000)⟩,
   ⟨areaIndex (1,5,8),false,(45403/100000)⟩, ⟨areaIndex (0,7,9),false,(587533/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[37, 54, 56, 58, 68, 11],⟨areaIndex (2,4,8),false,(428633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[38, 55, 57, 59, 68, 18],⟨areaIndex (2,5,8),true,(31911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[39, 56, 58, 60, 18, 17],⟨areaIndex (5,8,9),true,(6553/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[39, 56, 58, 62, 24, 93, 91],⟨areaIndex (0,1,7),true,(133463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[40, 57, 59, 63, 24, 90, 89],⟨areaIndex (0,2,7),true,(168241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[41, 58, 60, 64, 72, 22, 68],⟨areaIndex (2,5,7),true,(11633/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[42, 59, 61, 65, 14, 13, 67],⟨areaIndex (2,7,8),true,(64863/500000)⟩⟩, .regular ⟨.polynomial 0,[3, 91, 80],⟨areaIndex (0,1,3),true,(319463/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 92, 74],⟨areaIndex (0,2,3),true,(354241/1000000)⟩⟩, .regular ⟨.polynomial 26,[79, 10, 63],⟨areaIndex (1,4,5),true,(317637/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[76, 3, 16],⟨areaIndex (2,3,8),true,(78977/250000)⟩⟩, .regular ⟨.polynomial 28,[18, 9, 65],⟨areaIndex (2,4,5),true,(80863/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(80863/250000)⟩, ⟨areaIndex (2,3,8),true,(78977/250000)⟩, ⟨areaIndex (1,4,5),true,(317637/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354241/1000000)⟩, ⟨areaIndex (0,1,3),true,(319463/1000000)⟩, ⟨areaIndex (2,7,8),true,(64863/500000)⟩,
   ⟨areaIndex (2,5,7),true,(11633/62500)⟩, ⟨areaIndex (0,2,7),true,(168241/1000000)⟩, ⟨areaIndex (0,1,7),true,(133463/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(6553/62500)⟩, ⟨areaIndex (2,5,8),true,(31911/250000)⟩, ⟨areaIndex (2,4,8),false,(428633/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[66, 17, 9],⟨areaIndex (4,5,9),true,(72967/250000)⟩⟩, .regular ⟨.polynomial 30,[94, 0, 93, 67, 57],⟨areaIndex (4,8,9),true,(18883/200000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 74, 96, 81, 25],⟨areaIndex (0,3,5),true,(274163/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 69, 97, 71, 52],⟨areaIndex (0,5,8),true,(23493/250000)⟩⟩,
   .regular ⟨.polynomial 5,[90, 70, 6, 72, 53],⟨areaIndex (1,5,8),true,(13259/100000)⟩⟩, .regular ⟨.polynomial 6,[84, 71, 5, 73, 54],⟨areaIndex (2,5,8),true,(127913/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[86, 2, 78, 21, 85, 99, 29],⟨areaIndex (0,3,8),true,(205299/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 103, 101, 92, 108, 78, 69],⟨areaIndex (3,5,7),true,(99761/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 74, 87, 101, 33, 78, 66],⟨areaIndex (2,4,8),true,(22459/200000)⟩⟩, .regular ⟨.polynomial 11,[78, 5, 101, 77, 40, 75, 68],⟨areaIndex (5,8,9),true,(53161/500000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 26, 3, 84, 25, 77, 22],⟨areaIndex (0,7,9),true,(70353/500000)⟩⟩, .regular ⟨.polynomial 13,[83, 85, 11, 78, 90, 76, 62],⟨areaIndex (5,7,9),true,(70787/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(70787/500000)⟩, ⟨areaIndex (0,7,9),true,(70353/500000)⟩, ⟨areaIndex (5,8,9),true,(53161/500000)⟩,
   ⟨areaIndex (2,4,8),true,(22459/200000)⟩, ⟨areaIndex (3,5,7),true,(99761/1000000)⟩, ⟨areaIndex (0,3,8),true,(205299/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127913/1000000)⟩, ⟨areaIndex (1,5,8),true,(13259/100000)⟩, ⟨areaIndex (0,5,8),true,(23493/250000)⟩,
   ⟨areaIndex (0,3,5),true,(274163/1000000)⟩, ⟨areaIndex (4,8,9),true,(18883/200000)⟩, ⟨areaIndex (4,5,9),true,(72967/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[108, 1, 79],⟨areaIndex (0,3,9),true,(163353/500000)⟩⟩, .regular ⟨.polynomial 36,[106, 9, 79],⟨areaIndex (0,4,5),true,(69993/250000)⟩⟩,
   .regular ⟨.polynomial 17,[96, 9, 80],⟨areaIndex (1,4,5),true,(31859/100000)⟩⟩, .regular ⟨.polynomial 18,[6, 9, 81],⟨areaIndex (2,4,5),true,(41651/125000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 83, 4],⟨areaIndex (3,5,9),true,(66867/200000)⟩⟩, .regular ⟨.polynomial 20,[83, 15, 7],⟨areaIndex (4,5,9),true,(293737/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,2,5),true,(69993/250000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(83349/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[76, 86, 16, 113, 116, 91, 12],⟨areaIndex (3,7,8),true,(1881/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[77, 87, 17, 114, 113, 3],⟨areaIndex (4,8,9),true,(47353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[78, 88, 18, 115, 11, 87, 10],⟨areaIndex (7,8,9),true,(21593/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[47, 15, 29, 101, 127, 27, 124],⟨areaIndex (0,1,7),true,(75731/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(75731/500000)⟩, ⟨areaIndex (7,8,9),true,(21593/200000)⟩, ⟨areaIndex (4,8,9),true,(47353/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1881/20000)⟩, ⟨areaIndex (2,3,4),false,(83349/125000)⟩, ⟨areaIndex (0,2,5),true,(69993/250000)⟩,
   ⟨areaIndex (4,5,9),true,(293737/1000000)⟩, ⟨areaIndex (3,5,9),true,(66867/200000)⟩, ⟨areaIndex (2,4,5),true,(41651/125000)⟩,
   ⟨areaIndex (1,4,5),true,(31859/100000)⟩, ⟨areaIndex (0,4,5),true,(69993/250000)⟩, ⟨areaIndex (0,3,9),true,(163353/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[73, 90, 92, 94, 27, 122, 5],⟨areaIndex (0,2,8),true,(302713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[74, 91, 93, 95, 22, 11],⟨areaIndex (0,5,8),true,(94137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[75, 92, 94, 96, 112, 11],⟨areaIndex (1,5,8),true,(8297/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[76, 93, 95, 97, 7, 51],⟨areaIndex (2,3,8),false,(294653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[77, 94, 96, 98, 107, 12],⟨areaIndex (2,5,8),true,(129571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[78, 95, 97, 99, 12, 11],⟨areaIndex (5,8,9),true,(53349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[78, 95, 97, 101, 33, 128, 127],⟨areaIndex (0,2,7),true,(176647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[79, 96, 98, 102, 110, 15, 106],⟨areaIndex (2,5,7),true,(46999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[80, 97, 99, 103, 33, 23, 105],⟨areaIndex (2,7,8),true,(4153/31250)⟩⟩, .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [37, 87] ⟨areaIndex (0,1,4),true,(180179/1000000)⟩,
   .regular ⟨.polynomial 0,[10, 130, 119],⟨areaIndex (0,1,3),true,(168731/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 131, 113],⟨areaIndex (0,2,3),true,(362647/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(362647/1000000)⟩, ⟨areaIndex (0,1,3),true,(168731/500000)⟩, ⟨areaIndex (0,1,4),true,(180179/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(4153/31250)⟩, ⟨areaIndex (2,5,7),true,(46999/250000)⟩, ⟨areaIndex (0,2,7),true,(176647/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(53349/500000)⟩, ⟨areaIndex (2,5,8),true,(129571/1000000)⟩, ⟨areaIndex (2,3,8),false,(294653/500000)⟩,
   ⟨areaIndex (1,5,8),true,(8297/62500)⟩, ⟨areaIndex (0,5,8),true,(94137/1000000)⟩, ⟨areaIndex (0,2,8),true,(302713/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 1,[129, 10, 102],⟨areaIndex (0,4,5),true,(280137/1000000)⟩⟩, .regular ⟨.polynomial 26,[119, 10, 103],⟨areaIndex (1,4,5),true,(9961/31250)⟩⟩,
   .regular ⟨.polynomial 27,[116, 5, 17],⟨areaIndex (2,3,8),true,(159973/500000)⟩⟩, .regular ⟨.polynomial 28,[30, 10, 105],⟨areaIndex (2,4,5),true,(167433/500000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 18, 10],⟨areaIndex (4,5,9),true,(73601/250000)⟩⟩, .regular ⟨.polynomial 30,[134, 0, 133, 107, 97],⟨areaIndex (4,8,9),true,(94809/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 114, 5, 121, 65],⟨areaIndex (0,3,5),true,(17201/62500)⟩⟩, .regular ⟨.polynomial 32,[0, 109, 6, 111, 92],⟨areaIndex (0,5,8),true,(11793/125000)⟩⟩,
   .regular ⟨.polynomial 5,[130, 110, 6, 112, 93],⟨areaIndex (1,5,8),true,(132779/1000000)⟩⟩, .regular ⟨.polynomial 6,[124, 111, 5, 113, 94],⟨areaIndex (2,5,8),true,(32463/250000)⟩⟩,
   .regular ⟨.polynomial 33,[126, 2, 118, 21, 125, 139, 69],⟨areaIndex (0,3,8),true,(104523/500000)⟩⟩, .regular ⟨.polynomial 9,[9, 143, 10, 132, 148, 118, 109],⟨areaIndex (3,5,7),true,(100087/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(100087/1000000)⟩, ⟨areaIndex (0,3,8),true,(104523/500000)⟩, ⟨areaIndex (2,5,8),true,(32463/250000)⟩,
   ⟨areaIndex (1,5,8),true,(132779/1000000)⟩, ⟨areaIndex (0,5,8),true,(11793/125000)⟩, ⟨areaIndex (0,3,5),true,(17201/62500)⟩,
   ⟨areaIndex (4,8,9),true,(94809/1000000)⟩, ⟨areaIndex (4,5,9),true,(73601/250000)⟩, ⟨areaIndex (2,4,5),true,(167433/500000)⟩,
   ⟨areaIndex (2,3,8),true,(159973/500000)⟩, ⟨areaIndex (1,4,5),true,(9961/31250)⟩, ⟨areaIndex (0,4,5),true,(280137/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[13, 114, 134, 141, 149, 118, 106],⟨areaIndex (1,4,8),true,(94391/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 115, 128, 142, 30, 119, 107],⟨areaIndex (2,4,8),true,(22657/200000)⟩⟩,
   .regular ⟨.polynomial 11,[119, 6, 142, 118, 37, 116, 109],⟨areaIndex (5,8,9),true,(27361/250000)⟩⟩, .regular ⟨.polynomial 35,[15, 28, 4, 125, 26, 118, 23],⟨areaIndex (0,7,9),true,(147201/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[124, 126, 12, 119, 131, 117, 32],⟨areaIndex (5,7,9),true,(72761/500000)⟩⟩, .regular ⟨.polynomial 16,[149, 1, 120],⟨areaIndex (0,3,9),true,(333201/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[147, 10, 120],⟨areaIndex (0,4,5),true,(35043/125000)⟩⟩, .regular ⟨.polynomial 17,[6, 10, 121],⟨areaIndex (1,4,5),true,(32017/100000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 10, 122],⟨areaIndex (2,4,5),true,(336137/1000000)⟩⟩, .regular ⟨.polynomial 20,[123, 15, 6],⟨areaIndex (4,5,9),true,(297253/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (0,2,5),true,(35043/125000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(663863/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(663863/1000000)⟩, ⟨areaIndex (0,2,5),true,(35043/125000)⟩, ⟨areaIndex (4,5,9),true,(297253/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(336137/1000000)⟩, ⟨areaIndex (1,4,5),true,(32017/100000)⟩, ⟨areaIndex (0,4,5),true,(35043/125000)⟩,
   ⟨areaIndex (0,3,9),true,(333201/1000000)⟩, ⟨areaIndex (5,7,9),true,(72761/500000)⟩, ⟨areaIndex (0,7,9),true,(147201/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(27361/250000)⟩, ⟨areaIndex (2,4,8),true,(22657/200000)⟩, ⟨areaIndex (1,4,8),true,(94391/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 126, 16, 153, 156, 131, 12],⟨areaIndex (3,7,8),true,(94101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[117, 127, 17, 154, 153, 3],⟨areaIndex (4,8,9),true,(23813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[118, 128, 18, 155, 10, 127, 9],⟨areaIndex (7,8,9),true,(27397/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[87, 15, 31, 141, 167, 28, 164],⟨areaIndex (0,1,7),true,(156741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[113, 130, 132, 134, 29, 30, 165],⟨areaIndex (0,1,8),true,(7467/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[114, 131, 133, 135, 29, 163, 6],⟨areaIndex (0,2,8),true,(304387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[115, 132, 134, 136, 23, 11],⟨areaIndex (0,5,8),true,(94379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[116, 133, 135, 137, 153, 11],⟨areaIndex (1,5,8),true,(6651/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[117, 134, 136, 138, 8, 92],⟨areaIndex (2,3,8),false,(588809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[118, 135, 137, 139, 148, 12],⟨areaIndex (2,5,8),true,(32517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[118, 135, 137, 141, 34, 168, 167],⟨areaIndex (0,2,7),true,(11127/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[119, 136, 138, 142, 32, 21, 144],⟨areaIndex (2,7,8),true,(33431/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(33431/250000)⟩, ⟨areaIndex (0,2,7),true,(11127/62500)⟩, ⟨areaIndex (2,5,8),true,(32517/250000)⟩,
   ⟨areaIndex (2,3,8),false,(588809/1000000)⟩, ⟨areaIndex (1,5,8),true,(6651/50000)⟩, ⟨areaIndex (0,5,8),true,(94379/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(304387/1000000)⟩, ⟨areaIndex (0,1,8),true,(7467/50000)⟩, ⟨areaIndex (0,1,7),true,(156741/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(27397/250000)⟩, ⟨areaIndex (4,8,9),true,(23813/250000)⟩, ⟨areaIndex (3,7,8),true,(94101/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [37, 126] ⟨areaIndex (0,1,4),true,(190331/1000000)⟩, .regular ⟨.polynomial 0,[9, 169, 158],⟨areaIndex (0,1,3),true,(342741/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 170, 152],⟨areaIndex (0,2,3),true,(5688/15625)⟩⟩, .regular ⟨.polynomial 1,[168, 8, 141],⟨areaIndex (0,4,5),true,(280379/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 8, 142],⟨areaIndex (1,4,5),true,(320411/1000000)⟩⟩, .regular ⟨.polynomial 27,[155, 5, 16],⟨areaIndex (2,3,8),true,(12833/40000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 8, 144],⟨areaIndex (2,4,5),true,(336353/1000000)⟩⟩, .regular ⟨.polynomial 29,[145, 17, 28],⟨areaIndex (4,5,9),true,(9303/31250)⟩⟩,
   .regular ⟨.polynomial 30,[173, 0, 172, 146, 136],⟨areaIndex (4,8,9),true,(95321/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 153, 5, 160, 104],⟨areaIndex (0,3,5),true,(17219/62500)⟩⟩,
   .regular ⟨.polynomial 32,[0, 148, 6, 150, 131],⟨areaIndex (0,5,8),true,(47217/500000)⟩⟩, .regular ⟨.polynomial 5,[169, 149, 6, 151, 132],⟨areaIndex (1,5,8),true,(133061/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(133061/1000000)⟩, ⟨areaIndex (0,5,8),true,(47217/500000)⟩, ⟨areaIndex (0,3,5),true,(17219/62500)⟩,
   ⟨areaIndex (4,8,9),true,(95321/1000000)⟩, ⟨areaIndex (4,5,9),true,(9303/31250)⟩, ⟨areaIndex (2,4,5),true,(336353/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12833/40000)⟩, ⟨areaIndex (1,4,5),true,(320411/1000000)⟩, ⟨areaIndex (0,4,5),true,(280379/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(5688/15625)⟩, ⟨areaIndex (0,1,3),true,(342741/1000000)⟩, ⟨areaIndex (0,1,4),true,(190331/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[163, 150, 5, 152, 133],⟨areaIndex (2,5,8),true,(26021/200000)⟩⟩, .regular ⟨.polynomial 33,[165, 2, 157, 19, 164, 178, 108],⟨areaIndex (0,3,8),true,(209729/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 182, 10, 171, 187, 157, 148],⟨areaIndex (3,5,7),true,(50181/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 153, 173, 180, 188, 157, 145],⟨areaIndex (1,4,8),true,(94949/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 154, 167, 181, 29, 158, 146],⟨areaIndex (2,4,8),true,(113471/1000000)⟩⟩, .regular ⟨.polynomial 11,[158, 6, 181, 157, 35, 155, 148],⟨areaIndex (5,8,9),true,(27561/250000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 27, 4, 164, 24, 157, 21],⟨areaIndex (0,7,9),true,(29791/200000)⟩⟩, .regular ⟨.polynomial 13,[163, 165, 12, 158, 170, 156, 31],⟨areaIndex (5,7,9),true,(36593/250000)⟩⟩,
   .regular ⟨.polynomial 16,[188, 1, 159],⟨areaIndex (0,3,9),true,(66991/200000)⟩⟩, .regular ⟨.polynomial 36,[186, 10, 159],⟨areaIndex (0,4,5),true,(140217/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 10, 160],⟨areaIndex (1,4,5),true,(32101/100000)⟩⟩, .regular ⟨.polynomial 18,[6, 10, 161],⟨areaIndex (2,4,5),true,(5259/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(5259/15625)⟩, ⟨areaIndex (1,4,5),true,(32101/100000)⟩, ⟨areaIndex (0,4,5),true,(140217/500000)⟩,
   ⟨areaIndex (0,3,9),true,(66991/200000)⟩, ⟨areaIndex (5,7,9),true,(36593/250000)⟩, ⟨areaIndex (0,7,9),true,(29791/200000)⟩,
   ⟨areaIndex (5,8,9),true,(27561/250000)⟩, ⟨areaIndex (2,4,8),true,(113471/1000000)⟩, ⟨areaIndex (1,4,8),true,(94949/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(50181/500000)⟩, ⟨areaIndex (0,3,8),true,(209729/1000000)⟩, ⟨areaIndex (2,5,8),true,(26021/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[162, 15, 6],⟨areaIndex (4,5,9),true,(59713/200000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (0,2,5),true,(140217/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(10366/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[155, 165, 16, 192, 195, 170, 12],⟨areaIndex (3,7,8),true,(1471/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[156, 166, 17, 193, 192, 3],⟨areaIndex (4,8,9),true,(2983/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[157, 167, 18, 194, 10, 166, 9],⟨areaIndex (7,8,9),true,(13749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 2, 30, 180, 206, 28, 37],⟨areaIndex (0,1,7),true,(158617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[152, 169, 171, 173, 29, 30, 204],⟨areaIndex (0,1,8),true,(151961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[153, 170, 172, 174, 29, 202, 6],⟨areaIndex (0,2,8),true,(152341/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[154, 171, 173, 175, 23, 11],⟨areaIndex (0,5,8),true,(23611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[155, 172, 174, 176, 192, 11],⟨areaIndex (1,5,8),true,(133163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[156, 173, 175, 177, 8, 131],⟨areaIndex (2,3,8),false,(294367/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(294367/500000)⟩, ⟨areaIndex (1,5,8),true,(133163/1000000)⟩, ⟨areaIndex (0,5,8),true,(23611/250000)⟩,
   ⟨areaIndex (0,2,8),true,(152341/500000)⟩, ⟨areaIndex (0,1,8),true,(151961/1000000)⟩, ⟨areaIndex (0,1,7),true,(158617/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(13749/125000)⟩, ⟨areaIndex (4,8,9),true,(2983/31250)⟩, ⟨areaIndex (3,7,8),true,(1471/15625)⟩,
   ⟨areaIndex (2,3,4),false,(10366/15625)⟩, ⟨areaIndex (0,2,5),true,(140217/500000)⟩, ⟨areaIndex (4,5,9),true,(59713/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[157, 174, 176, 178, 187, 12],⟨areaIndex (2,5,8),true,(130143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[157, 174, 176, 180, 34, 207, 206],⟨areaIndex (0,2,7),true,(8913/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[158, 175, 177, 181, 32, 21, 183],⟨areaIndex (2,7,8),true,(133899/1000000)⟩⟩, .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [37, 165] ⟨areaIndex (0,1,4),true,(48327/250000)⟩,
   .regular ⟨.polynomial 0,[9, 208, 197],⟨areaIndex (0,1,3),true,(344617/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 209, 191],⟨areaIndex (0,2,3),true,(18213/50000)⟩⟩,
   .regular ⟨.polynomial 1,[207, 8, 180],⟨areaIndex (0,4,5),true,(70111/250000)⟩⟩, .regular ⟨.polynomial 26,[27, 8, 181],⟨areaIndex (1,4,5),true,(40139/125000)⟩⟩,
   .regular ⟨.polynomial 27,[194, 5, 16],⟨areaIndex (2,3,8),true,(321043/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 8, 183],⟨areaIndex (2,4,5),true,(168307/500000)⟩⟩,
   .regular ⟨.polynomial 29,[184, 17, 28],⟨areaIndex (4,5,9),true,(2987/10000)⟩⟩, .regular ⟨.polynomial 30,[212, 0, 211, 185, 175],⟨areaIndex (4,8,9),true,(95477/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(95477/1000000)⟩, ⟨areaIndex (4,5,9),true,(2987/10000)⟩, ⟨areaIndex (2,4,5),true,(168307/500000)⟩,
   ⟨areaIndex (2,3,8),true,(321043/1000000)⟩, ⟨areaIndex (1,4,5),true,(40139/125000)⟩, ⟨areaIndex (0,4,5),true,(70111/250000)⟩,
   ⟨areaIndex (0,2,3),true,(18213/50000)⟩, ⟨areaIndex (0,1,3),true,(344617/1000000)⟩, ⟨areaIndex (0,1,4),true,(48327/250000)⟩,
   ⟨areaIndex (2,7,8),true,(133899/1000000)⟩, ⟨areaIndex (0,2,7),true,(8913/50000)⟩, ⟨areaIndex (2,5,8),true,(130143/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[22, 192, 5, 199, 143],⟨areaIndex (0,3,5),true,(137789/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 187, 6, 189, 170],⟨areaIndex (0,5,8),true,(47229/500000)⟩⟩,
   .regular ⟨.polynomial 5,[208, 188, 6, 190, 171],⟨areaIndex (1,5,8),true,(6659/50000)⟩⟩, .regular ⟨.polynomial 6,[202, 189, 5, 191, 172],⟨areaIndex (2,5,8),true,(130149/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[204, 2, 196, 19, 203, 217, 147],⟨areaIndex (0,3,8),true,(52463/250000)⟩⟩, .regular ⟨.polynomial 9,[9, 221, 10, 210, 226, 196, 187],⟨areaIndex (3,5,7),true,(100473/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 192, 212, 219, 227, 196, 184],⟨areaIndex (1,4,8),true,(95147/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 193, 206, 220, 29, 197, 185],⟨areaIndex (2,4,8),true,(22701/200000)⟩⟩,
   .regular ⟨.polynomial 11,[197, 6, 220, 196, 35, 194, 187],⟨areaIndex (5,8,9),true,(5523/50000)⟩⟩, .regular ⟨.polynomial 35,[15, 27, 4, 203, 24, 196, 21],⟨areaIndex (0,7,9),true,(37333/250000)⟩⟩,
   .regular ⟨.polynomial 13,[202, 204, 12, 197, 209, 195, 31],⟨areaIndex (5,7,9),true,(73253/500000)⟩⟩, .regular ⟨.polynomial 16,[227, 1, 198],⟨areaIndex (0,3,9),true,(83833/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(83833/250000)⟩, ⟨areaIndex (5,7,9),true,(73253/500000)⟩, ⟨areaIndex (0,7,9),true,(37333/250000)⟩,
   ⟨areaIndex (5,8,9),true,(5523/50000)⟩, ⟨areaIndex (2,4,8),true,(22701/200000)⟩, ⟨areaIndex (1,4,8),true,(95147/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(100473/1000000)⟩, ⟨areaIndex (0,3,8),true,(52463/250000)⟩, ⟨areaIndex (2,5,8),true,(130149/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(6659/50000)⟩, ⟨areaIndex (0,5,8),true,(47229/500000)⟩, ⟨areaIndex (0,3,5),true,(137789/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[225, 10, 198],⟨areaIndex (0,4,5),true,(140229/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 10, 199],⟨areaIndex (1,4,5),true,(321327/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 10, 200],⟨areaIndex (2,4,5),true,(168327/500000)⟩⟩, .regular ⟨.polynomial 20,[201, 15, 6],⟨areaIndex (4,5,9),true,(298937/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (0,2,5),true,(140229/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(331673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[194, 204, 16, 231, 234, 209, 12],⟨areaIndex (3,7,8),true,(94161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[195, 205, 17, 232, 231, 3],⟨areaIndex (4,8,9),true,(47757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[196, 206, 18, 233, 10, 205, 9],⟨areaIndex (7,8,9),true,(13759/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 2, 30, 219, 245, 28, 37],⟨areaIndex (0,1,7),true,(7977/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[191, 208, 210, 212, 29, 30, 243],⟨areaIndex (0,1,8),true,(30557/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[192, 209, 211, 213, 29, 241, 6],⟨areaIndex (0,2,8),true,(9523/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(9523/31250)⟩, ⟨areaIndex (0,1,8),true,(30557/200000)⟩, ⟨areaIndex (0,1,7),true,(7977/50000)⟩,
   ⟨areaIndex (7,8,9),true,(13759/125000)⟩, ⟨areaIndex (4,8,9),true,(47757/500000)⟩, ⟨areaIndex (3,7,8),true,(94161/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(331673/500000)⟩, ⟨areaIndex (0,2,5),true,(140229/500000)⟩, ⟨areaIndex (4,5,9),true,(298937/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(168327/500000)⟩, ⟨areaIndex (1,4,5),true,(321327/1000000)⟩, ⟨areaIndex (0,4,5),true,(140229/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[193, 210, 212, 214, 23, 11],⟨areaIndex (0,5,8),true,(4723/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[194, 211, 213, 215, 231, 11],⟨areaIndex (1,5,8),true,(133217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[195, 212, 214, 216, 8, 170],⟨areaIndex (2,3,8),false,(588721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[196, 213, 215, 217, 226, 12],⟨areaIndex (2,5,8),true,(32539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[196, 213, 215, 219, 34, 246, 245],⟨areaIndex (0,2,7),true,(178297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[197, 214, 216, 220, 32, 21, 222],⟨areaIndex (2,7,8),true,(133941/1000000)⟩⟩,
   .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [37, 204] ⟨areaIndex (0,1,4),true,(97183/500000)⟩, .regular ⟨.polynomial 0,[9, 247, 236],⟨areaIndex (0,1,3),true,(17277/50000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 248, 230],⟨areaIndex (0,2,3),true,(364297/1000000)⟩⟩, .regular ⟨.polynomial 1,[246, 8, 219],⟨areaIndex (0,4,5),true,(14023/50000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 8, 220],⟨areaIndex (1,4,5),true,(80341/250000)⟩⟩, .regular ⟨.polynomial 27,[233, 5, 16],⟨areaIndex (2,3,8),true,(160551/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(160551/500000)⟩, ⟨areaIndex (1,4,5),true,(80341/250000)⟩, ⟨areaIndex (0,4,5),true,(14023/50000)⟩,
   ⟨areaIndex (0,2,3),true,(364297/1000000)⟩, ⟨areaIndex (0,1,3),true,(17277/50000)⟩, ⟨areaIndex (0,1,4),true,(97183/500000)⟩,
   ⟨areaIndex (2,7,8),true,(133941/1000000)⟩, ⟨areaIndex (0,2,7),true,(178297/1000000)⟩, ⟨areaIndex (2,5,8),true,(32539/250000)⟩,
   ⟨areaIndex (2,3,8),false,(588721/1000000)⟩, ⟨areaIndex (1,5,8),true,(133217/1000000)⟩, ⟨areaIndex (0,5,8),true,(4723/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[28, 8, 222],⟨areaIndex (2,4,5),true,(336661/1000000)⟩⟩, .regular ⟨.polynomial 29,[223, 17, 28],⟨areaIndex (4,5,9),true,(149487/500000)⟩⟩,
   .regular ⟨.polynomial 30,[251, 0, 250, 224, 214],⟨areaIndex (4,8,9),true,(597/6250)⟩⟩, .regular ⟨.polynomial 31,[22, 231, 5, 238, 182],⟨areaIndex (0,3,5),true,(275597/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 226, 6, 228, 209],⟨areaIndex (0,5,8),true,(1476/15625)⟩⟩, .regular ⟨.polynomial 5,[247, 227, 6, 229, 210],⟨areaIndex (1,5,8),true,(133223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[241, 228, 5, 230, 211],⟨areaIndex (2,5,8),true,(130157/1000000)⟩⟩, .regular ⟨.polynomial 33,[243, 2, 235, 19, 242, 256, 186],⟨areaIndex (0,3,8),true,(1679/8000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 260, 10, 249, 265, 235, 226],⟨areaIndex (3,5,7),true,(100511/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 231, 251, 258, 266, 235, 223],⟨areaIndex (1,4,8),true,(19049/200000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 232, 245, 259, 29, 236, 224],⟨areaIndex (2,4,8),true,(113511/1000000)⟩⟩, .regular ⟨.polynomial 11,[236, 6, 259, 235, 35, 233, 226],⟨areaIndex (5,8,9),true,(110507/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(110507/1000000)⟩, ⟨areaIndex (2,4,8),true,(113511/1000000)⟩, ⟨areaIndex (1,4,8),true,(19049/200000)⟩,
   ⟨areaIndex (3,5,7),true,(100511/1000000)⟩, ⟨areaIndex (0,3,8),true,(1679/8000)⟩, ⟨areaIndex (2,5,8),true,(130157/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(133223/1000000)⟩, ⟨areaIndex (0,5,8),true,(1476/15625)⟩, ⟨areaIndex (0,3,5),true,(275597/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(597/6250)⟩, ⟨areaIndex (4,5,9),true,(149487/500000)⟩, ⟨areaIndex (2,4,5),true,(336661/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[15, 27, 4, 242, 24, 235, 21],⟨areaIndex (0,7,9),true,(37351/250000)⟩⟩, .regular ⟨.polynomial 13,[241, 243, 12, 236, 248, 234, 31],⟨areaIndex (5,7,9),true,(146529/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[266, 1, 237],⟨areaIndex (0,3,9),true,(83851/250000)⟩⟩, .regular ⟨.polynomial 36,[264, 10, 237],⟨areaIndex (0,4,5),true,(17529/62500)⟩⟩,
   .regular ⟨.polynomial 17,[6, 10, 238],⟨areaIndex (1,4,5),true,(80367/250000)⟩⟩, .regular ⟨.polynomial 18,[6, 10, 239],⟨areaIndex (2,4,5),true,(84167/250000)⟩⟩,
   .regular ⟨.polynomial 20,[240, 15, 6],⟨areaIndex (4,5,9),true,(299027/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (0,2,5),true,(17529/62500)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(165833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[238, 255, 273, 28, 270, 10, 247],⟨areaIndex (4,7,8),true,(47597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[234, 244, 17, 271, 274, 249, 13],⟨areaIndex (3,7,8),true,(94167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[235, 245, 18, 272, 271, 4],⟨areaIndex (4,8,9),true,(11941/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(11941/125000)⟩, ⟨areaIndex (3,7,8),true,(94167/1000000)⟩, ⟨areaIndex (4,7,8),true,(47597/500000)⟩,
   ⟨areaIndex (2,3,4),false,(165833/250000)⟩, ⟨areaIndex (0,2,5),true,(17529/62500)⟩, ⟨areaIndex (4,5,9),true,(299027/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(84167/250000)⟩, ⟨areaIndex (1,4,5),true,(80367/250000)⟩, ⟨areaIndex (0,4,5),true,(17529/62500)⟩,
   ⟨areaIndex (0,3,9),true,(83851/250000)⟩, ⟨areaIndex (5,7,9),true,(146529/1000000)⟩, ⟨areaIndex (0,7,9),true,(37351/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[236, 246, 19, 273, 11, 245, 10],⟨areaIndex (7,8,9),true,(110087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 2, 31, 259, 285, 29, 38],⟨areaIndex (0,1,7),true,(1599/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[231, 248, 250, 252, 30, 31, 283],⟨areaIndex (0,1,8),true,(76561/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[232, 249, 251, 253, 30, 281, 7],⟨areaIndex (0,2,8),true,(152373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[233, 250, 252, 254, 24, 12],⟨areaIndex (0,5,8),true,(18893/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[234, 251, 253, 255, 271, 12],⟨areaIndex (1,5,8),true,(133241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[235, 252, 254, 256, 9, 210],⟨areaIndex (2,3,8),false,(294359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[236, 253, 255, 257, 266, 13],⟨areaIndex (2,5,8),true,(65079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[236, 253, 255, 259, 35, 286, 285],⟨areaIndex (0,2,7),true,(2786/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[237, 254, 256, 260, 33, 22, 262],⟨areaIndex (2,7,8),true,(2093/15625)⟩⟩,
   .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [38, 244] ⟨areaIndex (0,1,4),true,(194887/1000000)⟩, .regular ⟨.polynomial 0,[9, 287, 276],⟨areaIndex (0,1,3),true,(3459/10000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(3459/10000)⟩, ⟨areaIndex (0,1,4),true,(194887/1000000)⟩, ⟨areaIndex (2,7,8),true,(2093/15625)⟩,
   ⟨areaIndex (0,2,7),true,(2786/15625)⟩, ⟨areaIndex (2,5,8),true,(65079/500000)⟩, ⟨areaIndex (2,3,8),false,(294359/500000)⟩,
   ⟨areaIndex (1,5,8),true,(133241/1000000)⟩, ⟨areaIndex (0,5,8),true,(18893/200000)⟩, ⟨areaIndex (0,2,8),true,(152373/500000)⟩,
   ⟨areaIndex (0,1,8),true,(76561/500000)⟩, ⟨areaIndex (0,1,7),true,(1599/10000)⟩, ⟨areaIndex (7,8,9),true,(110087/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[3, 288, 270],⟨areaIndex (0,2,3),true,(22769/62500)⟩⟩, .regular ⟨.polynomial 1,[286, 8, 259],⟨areaIndex (0,4,5),true,(56093/200000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 8, 260],⟨areaIndex (1,4,5),true,(160743/500000)⟩⟩, .regular ⟨.polynomial 27,[273, 5, 16],⟨areaIndex (2,3,8),true,(321119/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[29, 8, 262],⟨areaIndex (2,4,5),true,(336669/1000000)⟩⟩, .regular ⟨.polynomial 29,[263, 17, 29],⟨areaIndex (4,5,9),true,(59807/200000)⟩⟩,
   .regular ⟨.polynomial 30,[291, 0, 290, 264, 254],⟨areaIndex (4,8,9),true,(95529/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 271, 5, 278, 222],⟨areaIndex (0,3,5),true,(137801/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 266, 6, 268, 249],⟨areaIndex (0,5,8),true,(47233/500000)⟩⟩, .regular ⟨.polynomial 5,[287, 267, 6, 269, 250],⟨areaIndex (1,5,8),true,(33311/250000)⟩⟩,
   .regular ⟨.polynomial 33,[282, 1, 274, 18, 281, 295, 225],⟨areaIndex (0,3,8),true,(5247/25000)⟩⟩, .regular ⟨.polynomial 9,[8, 299, 9, 288, 304, 274, 265],⟨areaIndex (3,5,7),true,(10053/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(10053/100000)⟩, ⟨areaIndex (0,3,8),true,(5247/25000)⟩, ⟨areaIndex (1,5,8),true,(33311/250000)⟩,
   ⟨areaIndex (0,5,8),true,(47233/500000)⟩, ⟨areaIndex (0,3,5),true,(137801/500000)⟩, ⟨areaIndex (4,8,9),true,(95529/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(59807/200000)⟩, ⟨areaIndex (2,4,5),true,(336669/1000000)⟩, ⟨areaIndex (2,3,8),true,(321119/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(160743/500000)⟩, ⟨areaIndex (0,4,5),true,(56093/200000)⟩, ⟨areaIndex (0,2,3),true,(22769/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[12, 270, 290, 297, 305, 274, 262],⟨areaIndex (1,4,8),true,(95283/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 271, 284, 298, 29, 275, 263],⟨areaIndex (2,4,8),true,(113513/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[275, 5, 298, 274, 35, 272, 265],⟨areaIndex (5,8,9),true,(27629/250000)⟩⟩, .regular ⟨.polynomial 35,[14, 26, 4, 281, 23, 274, 20],⟨areaIndex (0,7,9),true,(74709/500000)⟩⟩,
   .regular ⟨.polynomial 13,[280, 282, 11, 275, 287, 273, 31],⟨areaIndex (5,7,9),true,(73267/500000)⟩⟩, .regular ⟨.polynomial 16,[305, 1, 276],⟨areaIndex (0,3,9),true,(167709/500000)⟩⟩,
   .regular ⟨.polynomial 36,[303, 9, 276],⟨areaIndex (0,4,5),true,(140233/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 9, 277],⟨areaIndex (1,4,5),true,(321527/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 24, 278],⟨areaIndex (2,4,5),true,(336671/1000000)⟩⟩, .regular ⟨.polynomial 20,[279, 14, 6],⟨areaIndex (4,5,9),true,(59809/200000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (0,2,5),true,(140233/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(663329/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(663329/1000000)⟩, ⟨areaIndex (0,2,5),true,(140233/500000)⟩, ⟨areaIndex (4,5,9),true,(59809/200000)⟩,
   ⟨areaIndex (2,4,5),true,(336671/1000000)⟩, ⟨areaIndex (1,4,5),true,(321527/1000000)⟩, ⟨areaIndex (0,4,5),true,(140233/500000)⟩,
   ⟨areaIndex (0,3,9),true,(167709/500000)⟩, ⟨areaIndex (5,7,9),true,(73267/500000)⟩, ⟨areaIndex (0,7,9),true,(74709/500000)⟩,
   ⟨areaIndex (5,8,9),true,(27629/250000)⟩, ⟨areaIndex (2,4,8),true,(113513/1000000)⟩, ⟨areaIndex (1,4,8),true,(95283/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[272, 282, 15, 309, 1, 239],⟨areaIndex (2,5,8),false,(453273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[273, 283, 16, 310, 313, 288, 13],⟨areaIndex (3,7,8),true,(9417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[274, 284, 17, 311, 310, 4],⟨areaIndex (4,8,9),true,(95531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[275, 285, 18, 312, 11, 284, 10],⟨areaIndex (7,8,9),true,(11009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 2, 30, 298, 324, 28, 37],⟨areaIndex (0,1,7),true,(4001/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[270, 287, 289, 291, 29, 30, 322],⟨areaIndex (0,1,8),true,(19159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[271, 288, 290, 292, 29, 320, 7],⟨areaIndex (0,2,8),true,(304749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[272, 289, 291, 293, 309, 11],⟨areaIndex (1,5,8),true,(133251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[273, 290, 292, 294, 303, 11],⟨areaIndex (2,5,8),true,(130159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[273, 290, 292, 296, 32, 323, 322],⟨areaIndex (0,2,7),true,(35661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[274, 291, 293, 297, 305, 13, 301],⟨areaIndex (2,5,7),true,(188567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[275, 292, 294, 298, 31, 21, 300],⟨areaIndex (2,7,8),true,(26791/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(26791/200000)⟩, ⟨areaIndex (2,5,7),true,(188567/1000000)⟩, ⟨areaIndex (0,2,7),true,(35661/200000)⟩,
   ⟨areaIndex (2,5,8),true,(130159/1000000)⟩, ⟨areaIndex (1,5,8),true,(133251/1000000)⟩, ⟨areaIndex (0,2,8),true,(304749/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(19159/125000)⟩, ⟨areaIndex (0,1,7),true,(4001/25000)⟩, ⟨areaIndex (7,8,9),true,(11009/100000)⟩,
   ⟨areaIndex (4,8,9),true,(95531/1000000)⟩, ⟨areaIndex (3,7,8),true,(9417/100000)⟩, ⟨areaIndex (2,5,8),false,(453273/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [36, 282] ⟨areaIndex (0,1,4),true,(19509/100000)⟩, .regular ⟨.polynomial 0,[8, 325, 314],⟨areaIndex (0,1,3),true,(8651/25000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 326, 308],⟨areaIndex (0,2,3),true,(72861/200000)⟩⟩, .regular ⟨.polynomial 26,[26, 7, 297],⟨areaIndex (1,4,5),true,(160767/500000)⟩⟩,
   .regular ⟨.polynomial 27,[310, 4, 14],⟨areaIndex (2,3,8),true,(2569/8000)⟩⟩, .regular ⟨.polynomial 28,[27, 8, 299],⟨areaIndex (2,4,5),true,(10521/31250)⟩⟩,
   .regular ⟨.polynomial 31,[19, 306, 23, 313, 257],⟨areaIndex (0,3,5),true,(275603/1000000)⟩⟩, .regular ⟨.polynomial 5,[321, 301, 3, 303, 284],⟨areaIndex (1,5,8),true,(33313/250000)⟩⟩,
   .regular ⟨.polynomial 33,[316, 35, 308, 13, 315, 329, 259],⟨areaIndex (0,3,8),true,(209881/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 333, 26, 322, 338, 308, 299],⟨areaIndex (3,5,7),true,(100537/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 304, 324, 331, 339, 308, 296],⟨areaIndex (1,4,8),true,(47649/500000)⟩⟩, .regular ⟨.polynomial 11,[308, 38, 331, 307, 29, 305, 298],⟨areaIndex (5,8,9),true,(55259/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(55259/500000)⟩, ⟨areaIndex (1,4,8),true,(47649/500000)⟩, ⟨areaIndex (3,5,7),true,(100537/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(209881/1000000)⟩, ⟨areaIndex (1,5,8),true,(33313/250000)⟩, ⟨areaIndex (0,3,5),true,(275603/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(10521/31250)⟩, ⟨areaIndex (2,3,8),true,(2569/8000)⟩, ⟨areaIndex (1,4,5),true,(160767/500000)⟩,
   ⟨areaIndex (0,2,3),true,(72861/200000)⟩, ⟨areaIndex (0,1,3),true,(8651/25000)⟩, ⟨areaIndex (0,1,4),true,(19509/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[9, 20, 3, 314, 17, 307, 53],⟨areaIndex (0,7,9),true,(149421/1000000)⟩⟩, .regular ⟨.polynomial 13,[313, 315, 7, 308, 320, 306, 25],⟨areaIndex (5,7,9),true,(29307/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 6, 308],⟨areaIndex (1,4,5),true,(6431/20000)⟩⟩, .regular ⟨.polynomial 19,[5, 310, 1],⟨areaIndex (3,5,9),true,(42509/125000)⟩⟩,
   .regular ⟨.polynomial 20,[310, 25, 4],⟨areaIndex (4,5,9),true,(299049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[308, 330, 341, 24, 44, 9, 313],⟨areaIndex (5,7,8),true,(48997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[302, 312, 45, 339, 342, 317, 8],⟨areaIndex (3,7,8),true,(94171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[60, 0, 19, 325, 351, 17, 25],⟨areaIndex (0,1,7),true,(160097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[297, 314, 316, 318, 18, 19, 349],⟨areaIndex (0,1,8),true,(15333/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[298, 315, 317, 319, 335, 6],⟨areaIndex (1,5,8),true,(26651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[298, 315, 317, 321, 17, 44, 323],⟨areaIndex (2,7,8),true,(33489/250000)⟩⟩, .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [21, 305] ⟨areaIndex (0,1,4),true,(195169/1000000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(195169/1000000)⟩, ⟨areaIndex (2,7,8),true,(33489/250000)⟩, ⟨areaIndex (1,5,8),true,(26651/200000)⟩,
   ⟨areaIndex (0,1,8),true,(15333/100000)⟩, ⟨areaIndex (0,1,7),true,(160097/1000000)⟩, ⟨areaIndex (3,7,8),true,(94171/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(48997/500000)⟩, ⟨areaIndex (4,5,9),true,(299049/1000000)⟩, ⟨areaIndex (3,5,9),true,(42509/125000)⟩,
   ⟨areaIndex (1,4,5),true,(6431/20000)⟩, ⟨areaIndex (5,7,9),true,(29307/200000)⟩, ⟨areaIndex (0,7,9),true,(149421/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[4, 348, 337],⟨areaIndex (0,1,3),true,(346097/1000000)⟩⟩, .regular ⟨.polynomial 39,[319, 75, 7],⟨areaIndex (4,5,7),true,(71547/250000)⟩⟩,
   .regular ⟨.polynomial 40,[344, 10, 340, 331, 278],⟨areaIndex (1,3,9),true,(51783/500000)⟩⟩, .regular ⟨.polynomial 38,[2, 321, 341, 348, 356, 325, 313],⟨areaIndex (1,4,8),true,(11913/125000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 6, 322],⟨areaIndex (1,4,5),true,(321559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[70, 10, 6, 335, 361, 4, 8],⟨areaIndex (0,1,7),true,(160119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[307, 324, 326, 328, 5, 6, 359],⟨areaIndex (0,1,8),true,(153353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[308, 325, 327, 329, 345, 2],⟨areaIndex (1,5,8),true,(16657/125000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 356, 345],⟨areaIndex (0,1,3),true,(346119/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 1, 327],⟨areaIndex (1,4,5),true,(8039/25000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 358, 51, 347, 363, 333, 324],⟨areaIndex (3,5,7),true,(100541/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 329, 349, 356, 364, 333, 321],⟨areaIndex (1,4,8),true,(47653/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(47653/500000)⟩, ⟨areaIndex (3,5,7),true,(100541/1000000)⟩, ⟨areaIndex (1,4,5),true,(8039/25000)⟩,
   ⟨areaIndex (0,1,3),true,(346119/1000000)⟩, ⟨areaIndex (1,5,8),true,(16657/125000)⟩, ⟨areaIndex (0,1,8),true,(153353/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(160119/1000000)⟩, ⟨areaIndex (1,4,5),true,(321559/1000000)⟩, ⟨areaIndex (1,4,8),true,(11913/125000)⟩,
   ⟨areaIndex (1,3,9),true,(51783/500000)⟩, ⟨areaIndex (4,5,7),true,(71547/250000)⟩, ⟨areaIndex (0,1,3),true,(346097/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[0, 4, 330],⟨areaIndex (1,4,5),true,(160781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[321, 331, 64, 358, 361, 336, 2],⟨areaIndex (3,7,8),true,(23543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[79, 0, 15, 344, 370, 5, 7],⟨areaIndex (0,1,7),true,(2502/15625)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2502/15625)⟩, ⟨areaIndex (3,7,8),true,(23543/250000)⟩, ⟨areaIndex (1,4,5),true,(160781/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(346119/1000000)⟩, ⟨areaIndex (0,1,3),false,(155363712217/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(2502/15625)⟩, ⟨areaIndex (0,1,7),false,(590819/1000000)⟩, ⟨areaIndex (0,2,3),true,(72861/200000)⟩,
   ⟨areaIndex (0,2,3),false,(173882389537/200000000000)⟩, ⟨areaIndex (0,2,4),true,(16978495831/50000000000)⟩, ⟨areaIndex (0,2,5),true,(140233/500000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),true,(275603/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(209881/1000000)⟩, ⟨areaIndex (0,4,5),true,(140233/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(15778479493/50000000000)⟩, ⟨areaIndex (0,5,8),true,(47233/500000)⟩,
   ⟨areaIndex (0,5,8),false,(412331/1000000)⟩, ⟨areaIndex (0,7,9),true,(149421/1000000)⟩, ⟨areaIndex (0,7,9),false,(587533/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,3,5),true,(462845575329/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(51783/500000)⟩, ⟨areaIndex (1,4,5),true,(160781/500000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,4,8),true,(47653/500000)⟩, ⟨areaIndex (1,4,8),false,(393023/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(5889/40000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,5,8),false,(45403/100000)⟩,
   ⟨areaIndex (1,5,9),true,(26882003583/200000000000)⟩, ⟨areaIndex (2,3,5),true,(429501104169/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),true,(10521/31250)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,8),true,(113513/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(428633/1000000)⟩, ⟨areaIndex (2,5,7),true,(188567/1000000)⟩, ⟨areaIndex (2,5,8),true,(130159/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(453273/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(109487378789/200000000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(361437/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(71547/250000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(299049/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(29307/200000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmmmStage1
