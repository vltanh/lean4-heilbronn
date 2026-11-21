module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(117919/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(135963/200000)), ((132567/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((103779/200000),(907/1000)), ((88027/500000),(392241/500000)), ((21133/200000),(475559/1000000)), ((196733/500000),(872357/1000000)), ((71/100),(1)), ((119863/1000000),(268999/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (2,7,9),false,(95009484123/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(103516907/125000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,5,9),false,(95116869861/100000000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(142600229/250000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(173882389537/200000000000)⟩, ⟨areaIndex (0,1,3),false,(155363712217/200000000000)⟩, ⟨areaIndex (0,1,2),false,(45745614779/100000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(76935898153/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(7785132797/40000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(16978495831/50000000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (95009484123/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (103516907/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95116869861/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (142600229/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (155363712217/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (45745614779/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (76935898153/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (7785132797/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (16978495831/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 2 3 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 1 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 8 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 1 3 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,5,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,8,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 1 3 0 2 5 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 5 0 1 3 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 3 4 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 0 3 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 0 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 7 9 0 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 7 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 7 1 3 5 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,3,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .six 2 5 0 4 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,5) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 7 2 3 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 5 0 3 4 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,3,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hbox hs,
   clause64_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 54, 43],⟨areaIndex (0,1,7),false,(590819/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 31, 24],⟨areaIndex (3,7,9),false,(94647/250000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 46, 64, 50, 21],⟨areaIndex (1,2,5),true,(47109/500000)⟩⟩, .regular ⟨.polynomial 3,[58, 46, 57, 47, 22],⟨areaIndex (3,5,7),true,(58243/500000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 31, 48, 41, 9],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 33, 42, 36, 11],⟨areaIndex (3,5,9),true,(298389/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 27, 40, 0, 9],⟨areaIndex (3,5,8),true,(22289/200000)⟩⟩, .regular ⟨.polynomial 7,[37, 64, 30, 67, 33, 66, 8],⟨areaIndex (0,2,7),true,(117211/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 59, 30, 67, 42, 60, 22],⟨areaIndex (2,7,8),true,(110601/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 59, 30, 68, 42, 60, 23],⟨areaIndex (2,8,9),true,(143979/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 59, 41, 71, 54, 61, 19],⟨areaIndex (0,3,8),true,(152609/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 58, 44, 53, 48, 51, 16],⟨areaIndex (1,8,9),true,(59167/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(59167/500000)⟩, ⟨areaIndex (0,3,8),true,(152609/1000000)⟩, ⟨areaIndex (2,8,9),true,(143979/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(110601/1000000)⟩, ⟨areaIndex (0,2,7),true,(117211/1000000)⟩, ⟨areaIndex (3,5,8),true,(22289/200000)⟩,
   ⟨areaIndex (3,5,9),true,(298389/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (3,5,7),true,(58243/500000)⟩,
   ⟨areaIndex (1,2,5),true,(47109/500000)⟩, ⟨areaIndex (3,7,9),false,(94647/250000)⟩, ⟨areaIndex (0,1,7),false,(590819/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 45, 40, 9, 7, 48, 17],⟨areaIndex (1,4,9),true,(38239/250000)⟩⟩, .regular ⟨.polynomial 13,[72, 6, 64, 52, 71, 44, 28],⟨areaIndex (2,4,8),true,(25231/200000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 37, 47, 44, 51, 39, 14],⟨areaIndex (2,4,7),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 15,[78, 39, 59, 66, 77, 44, 30],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 39, 59, 66, 70, 3, 17],⟨areaIndex (0,1,7),true,(30461/250000)⟩⟩, .regular ⟨.polynomial 17,[77, 40, 73, 49, 76, 43, 23],⟨areaIndex (0,7,9),true,(111563/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 50, 54, 44, 57, 41, 24],⟨areaIndex (5,7,9),true,(151457/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 73, 62],⟨areaIndex (0,1,3),true,(76961/250000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 74, 58],⟨areaIndex (0,2,3),true,(303211/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 70, 14],⟨areaIndex (0,3,5),true,(178527/500000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 4, 48],⟨areaIndex (0,3,9),true,(297563/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 63, 47],⟨areaIndex (1,4,5),true,(298639/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(298639/1000000)⟩, ⟨areaIndex (0,3,9),true,(297563/1000000)⟩, ⟨areaIndex (0,3,5),true,(178527/500000)⟩,
   ⟨areaIndex (0,2,3),true,(303211/1000000)⟩, ⟨areaIndex (0,1,3),true,(76961/250000)⟩, ⟨areaIndex (5,7,9),true,(151457/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(111563/1000000)⟩, ⟨areaIndex (0,1,7),true,(30461/250000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(4871/40000)⟩, ⟨areaIndex (2,4,8),true,(25231/200000)⟩, ⟨areaIndex (1,4,9),true,(38239/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[64, 12, 45],⟨areaIndex (1,5,9),true,(152167/500000)⟩⟩, .regular ⟨.polynomial 25,[63, 10, 55],⟨areaIndex (2,3,4),true,(12311/40000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 17, 48],⟨areaIndex (2,5,7),true,(296601/1000000)⟩⟩, .regular ⟨.polynomial 27,[61, 17, 48],⟨areaIndex (2,5,9),true,(329979/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 54, 9],⟨areaIndex (3,5,9),true,(360943/1000000)⟩⟩, .regular ⟨.polynomial 29,[60],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[83],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 31,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(27689/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[52, 76, 87, 16, 2, 30, 1],⟨areaIndex (2,5,7),false,(645149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[53, 77, 88, 17, 12, 78],⟨areaIndex (3,5,7),true,(125831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[54, 78, 89, 18, 88, 11, 66],⟨areaIndex (4,5,7),true,(69943/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(69943/500000)⟩, ⟨areaIndex (3,5,7),true,(125831/1000000)⟩, ⟨areaIndex (2,5,7),false,(645149/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(27689/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(360943/1000000)⟩, ⟨areaIndex (2,5,9),true,(329979/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(296601/1000000)⟩, ⟨areaIndex (2,3,4),true,(12311/40000)⟩, ⟨areaIndex (1,5,9),true,(152167/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[51, 29, 85, 25, 100, 84, 33],⟨areaIndex (1,2,8),true,(93211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, false⟩,[51, 61, 86, 88, 96, 6],⟨areaIndex (0,2,8),true,(19229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[52, 62, 87, 89, 18, 83, 82],⟨areaIndex (1,3,8),true,(371083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[53, 63, 88, 90, 93, 69, 4],⟨areaIndex (3,7,8),true,(98103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 5, 81, 83, 86, 77, 12],⟨areaIndex (2,7,9),true,(115257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[52, 34, 81, 2, 87, 78, 13],⟨areaIndex (2,8,9),true,(181811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[48, 72, 27, 80, 4, 31, 93],⟨areaIndex (0,7,8),true,(104139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 16, 81, 107, 23, 105],⟨areaIndex (0,1,7),true,(20407/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 68, 78, 30, 3, 67, 25],⟨areaIndex (7,8,9),true,(106643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[48, 66, 3, 79, 19, 76, 73],⟨areaIndex (3,4,8),true,(138007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[49, 67, 4, 80, 85, 17],⟨areaIndex (3,5,8),true,(11847/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[48, 70, 73, 77, 26, 106, 104],⟨areaIndex (0,2,7),true,(168241/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(168241/1000000)⟩, ⟨areaIndex (3,5,8),true,(11847/100000)⟩, ⟨areaIndex (3,4,8),true,(138007/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(106643/1000000)⟩, ⟨areaIndex (0,1,7),true,(20407/125000)⟩, ⟨areaIndex (0,7,8),true,(104139/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(181811/1000000)⟩, ⟨areaIndex (2,7,9),true,(115257/1000000)⟩, ⟨areaIndex (3,7,8),true,(98103/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(371083/1000000)⟩, ⟨areaIndex (0,2,8),true,(19229/200000)⟩, ⟨areaIndex (1,2,8),true,(93211/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[49, 71, 74, 78, 92, 24, 23],⟨areaIndex (1,5,7),true,(364701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[50, 72, 75, 79, 88, 85, 21],⟨areaIndex (2,5,7),true,(76247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[51, 73, 76, 80, 3, 74, 71],⟨areaIndex (5,7,8),true,(19439/200000)⟩⟩, .regular ⟨.polynomial 33,[11, 0],⟨areaIndex (1,3,5),true,(175537/250000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 1],⟨areaIndex (2,3,5),true,(175537/250000)⟩⟩, .regular ⟨.polynomial 0,[9, 107, 96],⟨areaIndex (0,1,3),true,(43657/125000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 108, 92],⟨areaIndex (0,2,3),true,(354241/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 104, 8],⟨areaIndex (0,3,5),true,(364079/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[105, 13, 5],⟨areaIndex (0,5,7),true,(147167/500000)⟩⟩, .regular ⟨.polynomial 38,[91, 15, 78],⟨areaIndex (2,5,9),true,(367811/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 84, 39],⟨areaIndex (3,5,9),true,(23143/62500)⟩⟩, .regular ⟨.polynomial 40,[19, 85, 14],⟨areaIndex (3,8,9),true,(148873/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(148873/500000)⟩, ⟨areaIndex (3,5,9),true,(23143/62500)⟩, ⟨areaIndex (2,5,9),true,(367811/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(147167/500000)⟩, ⟨areaIndex (0,3,5),true,(364079/1000000)⟩, ⟨areaIndex (0,2,3),true,(354241/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(43657/125000)⟩, ⟨areaIndex (2,3,5),true,(175537/250000)⟩, ⟨areaIndex (1,3,5),true,(175537/250000)⟩,
   ⟨areaIndex (5,7,8),true,(19439/200000)⟩, ⟨areaIndex (2,5,7),true,(76247/200000)⟩, ⟨areaIndex (1,5,7),true,(364701/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[124, 2, 29, 106, 76],⟨areaIndex (1,2,5),true,(52729/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 104, 115, 9, 80],⟨areaIndex (3,5,7),true,(127647/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 11, 96, 0, 28],⟨areaIndex (3,5,8),true,(62091/500000)⟩⟩, .regular ⟨.polynomial 43,[32, 106, 13, 9, 6, 111, 74],⟨areaIndex (0,2,7),true,(188319/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 27, 6, 25, 101, 104, 32],⟨areaIndex (1,8,9),true,(198073/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 15, 108, 34, 119, 4, 33],⟨areaIndex (0,1,7),true,(186221/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[122, 100, 20, 35, 117, 13, 33],⟨areaIndex (0,3,8),true,(22013/125000)⟩⟩, .regular ⟨.polynomial 46,[0, 9, 7, 36, 44, 101, 35],⟨areaIndex (0,8,9),true,(96757/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 91, 10, 98, 105, 32, 38],⟨areaIndex (2,4,7),true,(71471/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 93, 17, 120, 131, 23, 84],⟨areaIndex (1,4,8),true,(125679/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 94, 17, 121, 39, 24, 85],⟨areaIndex (2,4,8),true,(155371/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 52, 15, 30, 40, 97, 39],⟨areaIndex (0,7,9),true,(67013/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(67013/500000)⟩, ⟨areaIndex (2,4,8),true,(155371/1000000)⟩, ⟨areaIndex (1,4,8),true,(125679/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(71471/500000)⟩, ⟨areaIndex (0,8,9),true,(96757/500000)⟩, ⟨areaIndex (0,3,8),true,(22013/125000)⟩,
   ⟨areaIndex (0,1,7),true,(186221/1000000)⟩, ⟨areaIndex (1,8,9),true,(198073/1000000)⟩, ⟨areaIndex (0,2,7),true,(188319/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(62091/500000)⟩, ⟨areaIndex (3,5,7),true,(127647/1000000)⟩, ⟨areaIndex (1,2,5),true,(52729/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[103, 31, 108, 98, 19, 95, 78],⟨areaIndex (5,7,9),true,(155629/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 127, 116],⟨areaIndex (0,1,3),true,(372221/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 128, 112],⟨areaIndex (0,2,3),true,(374319/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 124, 12],⟨areaIndex (0,3,5),true,(196643/500000)⟩⟩,
   .regular ⟨.polynomial 22,[130, 4, 102],⟨areaIndex (0,3,9),true,(160013/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 117, 101],⟨areaIndex (1,4,5),true,(311679/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[118, 13, 99],⟨areaIndex (1,5,9),true,(384073/1000000)⟩⟩, .regular ⟨.polynomial 25,[117, 10, 109],⟨areaIndex (2,3,4),true,(164471/500000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 114, 104],⟨areaIndex (2,4,5),true,(341371/1000000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,4,5),false,(335529/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,3,4),false,(658629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[102, 126, 137, 17, 52, 22, 51],⟨areaIndex (2,5,7),false,(643803/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(643803/1000000)⟩, ⟨areaIndex (2,3,4),false,(658629/1000000)⟩, ⟨areaIndex (2,4,5),false,(335529/500000)⟩,
   ⟨areaIndex (2,4,5),true,(341371/1000000)⟩, ⟨areaIndex (2,3,4),true,(164471/500000)⟩, ⟨areaIndex (1,5,9),true,(384073/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(311679/1000000)⟩, ⟨areaIndex (0,3,9),true,(160013/500000)⟩, ⟨areaIndex (0,3,5),true,(196643/500000)⟩,
   ⟨areaIndex (0,2,3),true,(374319/1000000)⟩, ⟨areaIndex (0,1,3),true,(372221/1000000)⟩, ⟨areaIndex (5,7,9),true,(155629/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[103, 127, 138, 18, 8, 32],⟨areaIndex (3,5,7),true,(16393/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[104, 128, 139, 19, 138, 7, 116],⟨areaIndex (4,5,7),true,(141447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[100, 110, 135, 137, 12, 131, 34],⟨areaIndex (1,3,8),true,(393407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[101, 111, 136, 138, 12, 7, 34],⟨areaIndex (2,3,8),true,(394003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[102, 112, 137, 139, 24, 19, 38],⟨areaIndex (2,7,8),true,(187033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[103, 113, 138, 140, 143, 119, 4],⟨areaIndex (3,7,8),true,(6183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[103, 111, 22, 139, 154, 29, 136],⟨areaIndex (1,2,8),true,(95739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[102, 6, 42, 134, 137, 128, 33],⟨areaIndex (2,7,9),true,(118811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[103, 29, 132, 5, 138, 129, 34],⟨areaIndex (2,8,9),true,(40437/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[61, 8, 43, 131, 157, 19, 155],⟨areaIndex (0,1,7),true,(210363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 118, 128, 23, 2, 117, 21],⟨areaIndex (7,8,9),true,(111077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 44, 6, 129, 42, 10],⟨areaIndex (3,5,8),true,(124947/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(124947/1000000)⟩, ⟨areaIndex (7,8,9),true,(111077/1000000)⟩, ⟨areaIndex (0,1,7),true,(210363/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(40437/200000)⟩, ⟨areaIndex (2,7,9),true,(118811/1000000)⟩, ⟨areaIndex (1,2,8),true,(95739/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6183/62500)⟩, ⟨areaIndex (2,7,8),true,(187033/1000000)⟩, ⟨areaIndex (2,3,8),true,(394003/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(393407/1000000)⟩, ⟨areaIndex (4,5,7),true,(141447/1000000)⟩, ⟨areaIndex (3,5,7),true,(16393/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[99, 117, 3, 130, 16, 127, 124],⟨areaIndex (3,4,8),true,(4387/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[98, 120, 123, 127, 30, 148, 29],⟨areaIndex (0,7,8),true,(24649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[99, 121, 124, 128, 46, 20, 19],⟨areaIndex (1,5,7),true,(193961/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[100, 122, 125, 129, 46, 18, 41],⟨areaIndex (2,5,7),true,(202577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[101, 123, 126, 130, 12, 29, 7],⟨areaIndex (2,7,8),true,(20239/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[102, 124, 127, 131, 5, 125, 122],⟨areaIndex (5,7,8),true,(49131/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 0],⟨areaIndex (1,3,5),true,(17601/25000)⟩⟩, .regular ⟨.polynomial 34,[13, 1],⟨areaIndex (2,3,5),true,(17601/25000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 158, 147],⟨areaIndex (0,1,3),true,(396363/1000000)⟩⟩, .regular ⟨.polynomial 36,[38, 154, 9],⟨areaIndex (0,3,5),true,(394051/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[155, 8, 4],⟨areaIndex (0,5,7),true,(314507/1000000)⟩⟩, .regular ⟨.polynomial 38,[141, 14, 128],⟨areaIndex (2,5,9),true,(77637/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(77637/200000)⟩, ⟨areaIndex (0,5,7),true,(314507/1000000)⟩, ⟨areaIndex (0,3,5),true,(394051/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(396363/1000000)⟩, ⟨areaIndex (2,3,5),true,(17601/25000)⟩, ⟨areaIndex (1,3,5),true,(17601/25000)⟩,
   ⟨areaIndex (5,7,8),true,(49131/500000)⟩, ⟨areaIndex (2,7,8),true,(20239/100000)⟩, ⟨areaIndex (2,5,7),true,(202577/500000)⟩,
   ⟨areaIndex (1,5,7),true,(193961/500000)⟩, ⟨areaIndex (0,7,8),true,(24649/200000)⟩, ⟨areaIndex (3,4,8),true,(4387/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[23, 134, 35],⟨areaIndex (3,5,9),true,(379773/1000000)⟩⟩, .regular ⟨.polynomial 40,[19, 135, 14],⟨areaIndex (3,8,9),true,(60601/200000)⟩⟩,
   .regular ⟨.polynomial 41,[174, 2, 79, 156, 126],⟨areaIndex (1,2,5),true,(108779/1000000)⟩⟩, .regular ⟨.polynomial 50,[36, 11, 80, 149, 79],⟨areaIndex (0,2,7),true,(97907/500000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 155, 166, 9, 131],⟨areaIndex (3,5,7),true,(65731/500000)⟩⟩, .regular ⟨.polynomial 4,[161, 4, 10, 150, 81],⟨areaIndex (1,3,9),true,(111129/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 5, 6, 145, 82],⟨areaIndex (4,5,9),true,(182739/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 13, 149, 2, 31],⟨areaIndex (3,5,8),true,(63223/500000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 9, 147, 4, 35, 170, 84],⟨areaIndex (0,4,7),true,(169143/1000000)⟩⟩, .regular ⟨.polynomial 43,[86, 160, 17, 12, 10, 165, 128],⟨areaIndex (0,2,7),true,(108963/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 27, 10, 31, 155, 158, 86],⟨areaIndex (1,8,9),true,(54499/250000)⟩⟩, .regular ⟨.polynomial 44,[14, 19, 162, 88, 173, 8, 87],⟨areaIndex (0,1,7),true,(43363/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(43363/200000)⟩, ⟨areaIndex (1,8,9),true,(54499/250000)⟩, ⟨areaIndex (0,2,7),true,(108963/500000)⟩,
   ⟨areaIndex (0,4,7),true,(169143/1000000)⟩, ⟨areaIndex (3,5,8),true,(63223/500000)⟩, ⟨areaIndex (4,5,9),true,(182739/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(111129/1000000)⟩, ⟨areaIndex (3,5,7),true,(65731/500000)⟩, ⟨areaIndex (0,2,7),true,(97907/500000)⟩,
   ⟨areaIndex (1,2,5),true,(108779/1000000)⟩, ⟨areaIndex (3,8,9),true,(60601/200000)⟩, ⟨areaIndex (3,5,9),true,(379773/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[176, 154, 23, 89, 171, 16, 38],⟨areaIndex (0,3,8),true,(18291/100000)⟩⟩, .regular ⟨.polynomial 46,[0, 13, 11, 90, 44, 155, 89],⟨areaIndex (0,8,9),true,(12769/62500)⟩⟩,
   .regular ⟨.polynomial 53,[19, 145, 43, 152, 8, 36, 92],⟨areaIndex (1,4,7),true,(148529/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 146, 15, 153, 160, 37, 93],⟨areaIndex (2,4,7),true,(145757/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 148, 21, 175, 186, 27, 139],⟨areaIndex (1,4,8),true,(32777/250000)⟩⟩, .regular ⟨.polynomial 47,[50, 149, 21, 176, 94, 28, 140],⟨areaIndex (2,4,8),true,(79223/500000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 53, 20, 34, 95, 152, 94],⟨areaIndex (0,7,9),true,(144453/1000000)⟩⟩, .regular ⟨.polynomial 18,[158, 35, 46, 153, 23, 150, 44],⟨areaIndex (5,7,9),true,(16439/100000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 182, 171],⟨areaIndex (0,1,3),true,(80563/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 183, 167],⟨areaIndex (0,2,3),true,(201963/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 179, 14],⟨areaIndex (0,3,5),true,(100589/250000)⟩⟩, .regular ⟨.polynomial 22,[185, 4, 157],⟨areaIndex (0,3,9),true,(330453/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330453/1000000)⟩, ⟨areaIndex (0,3,5),true,(100589/250000)⟩, ⟨areaIndex (0,2,3),true,(201963/500000)⟩,
   ⟨areaIndex (0,1,3),true,(80563/200000)⟩, ⟨areaIndex (5,7,9),true,(16439/100000)⟩, ⟨areaIndex (0,7,9),true,(144453/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(79223/500000)⟩, ⟨areaIndex (1,4,8),true,(32777/250000)⟩, ⟨areaIndex (2,4,7),true,(145757/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(148529/1000000)⟩, ⟨areaIndex (0,8,9),true,(12769/62500)⟩, ⟨areaIndex (0,3,8),true,(18291/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 54,[175, 9, 162],⟨areaIndex (1,3,4),true,(334529/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 173, 157],⟨areaIndex (1,4,5),true,(79277/250000)⟩⟩,
   .regular ⟨.polynomial 24,[174, 15, 155],⟨areaIndex (1,5,9),true,(100999/250000)⟩⟩, .regular ⟨.polynomial 25,[173, 11, 165],⟨areaIndex (2,3,4),true,(331757/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 170, 160],⟨areaIndex (2,4,5),true,(172223/500000)⟩⟩, .regular ⟨.polynomial 55,[22],⟨areaIndex (2,5,9),false,(817261/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(668243/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(327777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[159, 183, 194, 20, 109, 29, 108],⟨areaIndex (2,5,7),false,(321703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[160, 184, 195, 21, 10, 38],⟨areaIndex (3,5,7),true,(16557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[161, 185, 196, 22, 195, 8, 173],⟨areaIndex (4,5,7),true,(142097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[157, 167, 192, 194, 14, 10, 40],⟨areaIndex (1,3,8),true,(25161/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(25161/62500)⟩, ⟨areaIndex (4,5,7),true,(142097/1000000)⟩, ⟨areaIndex (3,5,7),true,(16557/125000)⟩,
   ⟨areaIndex (2,5,7),false,(321703/500000)⟩, ⟨areaIndex (2,3,4),false,(327777/500000)⟩, ⟨areaIndex (2,4,5),false,(668243/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(817261/1000000)⟩, ⟨areaIndex (2,4,5),true,(172223/500000)⟩, ⟨areaIndex (2,3,4),true,(331757/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(100999/250000)⟩, ⟨areaIndex (1,4,5),true,(79277/250000)⟩, ⟨areaIndex (1,3,4),true,(334529/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[158, 168, 193, 195, 14, 8, 40],⟨areaIndex (2,3,8),true,(400839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[159, 169, 194, 196, 199, 175, 3],⟨areaIndex (3,7,8),true,(24783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[159, 167, 24, 195, 210, 35, 192],⟨areaIndex (1,2,8),true,(48331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[160, 168, 25, 196, 30, 4, 170],⟨areaIndex (4,7,8),true,(56221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[159, 6, 49, 191, 194, 185, 40],⟨areaIndex (2,7,9),true,(30181/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[160, 33, 189, 5, 195, 186, 41],⟨areaIndex (2,8,9),true,(106507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[118, 8, 50, 188, 214, 21, 212],⟨areaIndex (0,1,7),true,(231393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 175, 185, 25, 2, 174, 23],⟨areaIndex (7,8,9),true,(22757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 50, 51, 186, 48, 10],⟨areaIndex (3,5,8),true,(126667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[15, 174, 3, 187, 17, 184, 181],⟨areaIndex (3,4,8),true,(28267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[155, 177, 180, 184, 33, 205, 32],⟨areaIndex (0,7,8),true,(1971/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[156, 178, 181, 185, 52, 21, 20],⟨areaIndex (1,5,7),true,(98789/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(98789/250000)⟩, ⟨areaIndex (0,7,8),true,(1971/15625)⟩, ⟨areaIndex (3,4,8),true,(28267/200000)⟩,
   ⟨areaIndex (3,5,8),true,(126667/1000000)⟩, ⟨areaIndex (7,8,9),true,(22757/200000)⟩, ⟨areaIndex (0,1,7),true,(231393/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(106507/500000)⟩, ⟨areaIndex (2,7,9),true,(30181/250000)⟩, ⟨areaIndex (4,7,8),true,(56221/500000)⟩,
   ⟨areaIndex (1,2,8),true,(48331/500000)⟩, ⟨areaIndex (3,7,8),true,(24783/250000)⟩, ⟨areaIndex (2,3,8),true,(400839/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[157, 179, 182, 186, 52, 19, 48],⟨areaIndex (2,5,7),true,(410883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[158, 180, 183, 187, 12, 31, 7],⟨areaIndex (2,7,8),true,(103681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[159, 181, 184, 188, 5, 182, 179],⟨areaIndex (5,7,8),true,(19709/200000)⟩⟩, .regular ⟨.polynomial 33,[13, 0],⟨areaIndex (1,3,5),true,(704527/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 1],⟨areaIndex (2,3,5),true,(704527/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 215, 204],⟨areaIndex (0,1,3),true,(417393/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 211, 9],⟨areaIndex (0,3,5),true,(402577/1000000)⟩⟩, .regular ⟨.polynomial 37,[212, 8, 4],⟨areaIndex (0,5,7),true,(317689/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[198, 14, 185],⟨areaIndex (2,5,9),true,(199507/500000)⟩⟩, .regular ⟨.polynomial 39,[23, 191, 37],⟨areaIndex (3,5,9),true,(194923/500000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 192, 14],⟨areaIndex (3,8,9),true,(305917/1000000)⟩⟩, .regular ⟨.polynomial 41,[231, 2, 136, 213, 183],⟨areaIndex (1,2,5),true,(22109/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(22109/200000)⟩, ⟨areaIndex (3,8,9),true,(305917/1000000)⟩, ⟨areaIndex (3,5,9),true,(194923/500000)⟩,
   ⟨areaIndex (2,5,9),true,(199507/500000)⟩, ⟨areaIndex (0,5,7),true,(317689/1000000)⟩, ⟨areaIndex (0,3,5),true,(402577/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(417393/1000000)⟩, ⟨areaIndex (2,3,5),true,(704527/1000000)⟩, ⟨areaIndex (1,3,5),true,(704527/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(19709/200000)⟩, ⟨areaIndex (2,7,8),true,(103681/500000)⟩, ⟨areaIndex (2,5,7),true,(410883/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[5, 211, 222, 8, 187],⟨areaIndex (3,5,7),true,(132541/1000000)⟩⟩, .regular ⟨.polynomial 4,[217, 3, 9, 206, 137],⟨areaIndex (1,3,9),true,(28053/250000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 4, 5, 201, 138],⟨areaIndex (4,5,9),true,(94481/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 12, 205, 2, 30],⟨areaIndex (3,5,8),true,(15883/125000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 8, 203, 54, 35, 226, 140],⟨areaIndex (0,4,7),true,(34773/200000)⟩⟩, .regular ⟨.polynomial 43,[142, 216, 16, 11, 9, 221, 184],⟨areaIndex (0,2,7),true,(45849/200000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 27, 9, 30, 211, 214, 142],⟨areaIndex (1,8,9),true,(228187/1000000)⟩⟩, .regular ⟨.polynomial 45,[231, 209, 21, 144, 226, 14, 36],⟨areaIndex (0,3,8),true,(36829/200000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 11, 9, 145, 44, 210, 144],⟨areaIndex (0,8,9),true,(52249/250000)⟩⟩, .regular ⟨.polynomial 56,[4, 211, 29, 146, 228, 20, 38],⟨areaIndex (0,7,8),true,(5133/40000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 201, 43, 208, 8, 35, 148],⟨areaIndex (1,4,7),true,(37807/250000)⟩⟩, .regular ⟨.polynomial 14,[18, 202, 14, 209, 216, 36, 149],⟨areaIndex (2,4,7),true,(147171/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(147171/1000000)⟩, ⟨areaIndex (1,4,7),true,(37807/250000)⟩, ⟨areaIndex (0,7,8),true,(5133/40000)⟩,
   ⟨areaIndex (0,8,9),true,(52249/250000)⟩, ⟨areaIndex (0,3,8),true,(36829/200000)⟩, ⟨areaIndex (1,8,9),true,(228187/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(45849/200000)⟩, ⟨areaIndex (0,4,7),true,(34773/200000)⟩, ⟨areaIndex (3,5,8),true,(15883/125000)⟩,
   ⟨areaIndex (4,5,9),true,(94481/500000)⟩, ⟨areaIndex (1,3,9),true,(28053/250000)⟩, ⟨areaIndex (3,5,7),true,(132541/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 15,[18, 204, 20, 231, 242, 26, 195],⟨areaIndex (1,4,8),true,(66741/500000)⟩⟩, .regular ⟨.polynomial 47,[51, 205, 20, 232, 150, 27, 196],⟨areaIndex (2,4,8),true,(161927/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 54, 19, 33, 151, 208, 150],⟨areaIndex (0,7,9),true,(155401/1000000)⟩⟩, .regular ⟨.polynomial 18,[214, 34, 46, 209, 22, 206, 43],⟨areaIndex (5,7,9),true,(82969/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 238, 222],⟨areaIndex (0,2,3),true,(83049/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 234, 13],⟨areaIndex (0,3,5),true,(404209/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[240, 3, 212],⟨areaIndex (0,3,9),true,(341401/1000000)⟩⟩, .regular ⟨.polynomial 54,[230, 8, 217],⟨areaIndex (1,3,4),true,(84307/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 228, 212],⟨areaIndex (1,4,5),true,(159741/500000)⟩⟩, .regular ⟨.polynomial 24,[229, 14, 210],⟨areaIndex (1,5,9),true,(414187/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[228, 10, 220],⟨areaIndex (2,3,4),true,(333171/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 225, 215],⟨areaIndex (2,4,5),true,(347927/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(347927/1000000)⟩, ⟨areaIndex (2,3,4),true,(333171/1000000)⟩, ⟨areaIndex (1,5,9),true,(414187/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(159741/500000)⟩, ⟨areaIndex (1,3,4),true,(84307/250000)⟩, ⟨areaIndex (0,3,9),true,(341401/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(404209/1000000)⟩, ⟨areaIndex (0,2,3),true,(83049/200000)⟩, ⟨areaIndex (5,7,9),true,(82969/500000)⟩,
   ⟨areaIndex (0,7,9),true,(155401/1000000)⟩, ⟨areaIndex (2,4,8),true,(161927/1000000)⟩, ⟨areaIndex (1,4,8),true,(66741/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(405519/500000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(666829/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(652073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[214, 238, 249, 44, 164, 27, 163],⟨areaIndex (2,5,7),false,(321597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[215, 239, 250, 45, 10, 36],⟨areaIndex (3,5,7),true,(2074/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[216, 240, 251, 46, 250, 8, 228],⟨areaIndex (4,5,7),true,(142381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[212, 222, 247, 249, 36, 10, 38],⟨areaIndex (1,3,8),true,(203389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[213, 223, 248, 250, 14, 8, 38],⟨areaIndex (2,3,8),true,(6307/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[214, 224, 249, 251, 254, 230, 3],⟨areaIndex (3,7,8),true,(12397/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[214, 222, 24, 250, 265, 33, 247],⟨areaIndex (1,2,8),true,(48583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[215, 223, 25, 251, 29, 4, 225],⟨areaIndex (4,7,8),true,(11327/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[214, 6, 47, 246, 249, 240, 38],⟨areaIndex (2,7,9),true,(121741/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(121741/1000000)⟩, ⟨areaIndex (4,7,8),true,(11327/100000)⟩, ⟨areaIndex (1,2,8),true,(48583/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12397/125000)⟩, ⟨areaIndex (2,3,8),true,(6307/15625)⟩, ⟨areaIndex (1,3,8),true,(203389/500000)⟩,
   ⟨areaIndex (4,5,7),true,(142381/1000000)⟩, ⟨areaIndex (3,5,7),true,(2074/15625)⟩, ⟨areaIndex (2,5,7),false,(321597/500000)⟩,
   ⟨areaIndex (2,3,4),false,(652073/1000000)⟩, ⟨areaIndex (2,4,5),false,(666829/1000000)⟩, ⟨areaIndex (2,5,9),false,(405519/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[215, 32, 244, 5, 250, 241, 39],⟨areaIndex (2,8,9),true,(43743/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[173, 8, 48, 243, 269, 43, 267],⟨areaIndex (0,1,7),true,(119977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 230, 240, 24, 2, 229, 22],⟨areaIndex (7,8,9),true,(717/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 48, 49, 241, 46, 10],⟨areaIndex (3,5,8),true,(63567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[15, 229, 3, 242, 17, 239, 236],⟨areaIndex (3,4,8),true,(35467/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[210, 232, 235, 239, 49, 20, 19],⟨areaIndex (1,5,7),true,(398507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[211, 233, 236, 240, 49, 18, 45],⟨areaIndex (2,5,7),true,(207541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[212, 234, 237, 241, 11, 29, 6],⟨areaIndex (2,7,8),true,(211097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[213, 235, 238, 242, 4, 236, 233],⟨areaIndex (5,7,8),true,(49311/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 0],⟨areaIndex (1,3,5),true,(88081/125000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 1],⟨areaIndex (2,3,5),true,(88081/125000)⟩⟩, .regular ⟨.polynomial 0,[9, 269, 258],⟨areaIndex (0,1,3),true,(212977/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(212977/500000)⟩, ⟨areaIndex (2,3,5),true,(88081/125000)⟩, ⟨areaIndex (1,3,5),true,(88081/125000)⟩,
   ⟨areaIndex (5,7,8),true,(49311/500000)⟩, ⟨areaIndex (2,7,8),true,(211097/1000000)⟩, ⟨areaIndex (2,5,7),true,(207541/500000)⟩,
   ⟨areaIndex (1,5,7),true,(398507/1000000)⟩, ⟨areaIndex (3,4,8),true,(35467/250000)⟩, ⟨areaIndex (3,5,8),true,(63567/500000)⟩,
   ⟨areaIndex (7,8,9),true,(717/6250)⟩, ⟨areaIndex (0,1,7),true,(119977/500000)⟩, ⟨areaIndex (2,8,9),true,(43743/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[40, 265, 8],⟨areaIndex (0,3,5),true,(404279/1000000)⟩⟩, .regular ⟨.polynomial 37,[266, 39, 4],⟨areaIndex (0,5,7),true,(319947/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[252, 13, 239],⟨areaIndex (2,5,9),true,(80943/200000)⟩⟩, .regular ⟨.polynomial 39,[22, 245, 35],⟨areaIndex (3,5,9),true,(195837/500000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 246, 13],⟨areaIndex (3,8,9),true,(19181/62500)⟩⟩, .regular ⟨.polynomial 41,[285, 2, 190, 267, 237],⟨areaIndex (1,2,5),true,(4459/40000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 259, 268, 7, 29],⟨areaIndex (1,2,3),true,(93583/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 266, 277, 9, 242],⟨areaIndex (3,5,7),true,(132759/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 10, 261, 192],⟨areaIndex (1,3,9),true,(14083/125000)⟩⟩, .regular ⟨.polynomial 51,[33, 5, 6, 256, 193],⟨areaIndex (4,5,9),true,(2996/15625)⟩⟩,
   .regular ⟨.polynomial 42,[11, 13, 260, 2, 30],⟨areaIndex (3,5,8),true,(3181/25000)⟩⟩, .regular ⟨.polynomial 52,[36, 9, 258, 53, 35, 281, 195],⟨areaIndex (0,4,7),true,(176707/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(176707/1000000)⟩, ⟨areaIndex (3,5,8),true,(3181/25000)⟩, ⟨areaIndex (4,5,9),true,(2996/15625)⟩,
   ⟨areaIndex (1,3,9),true,(14083/125000)⟩, ⟨areaIndex (3,5,7),true,(132759/1000000)⟩, ⟨areaIndex (1,2,3),true,(93583/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(4459/40000)⟩, ⟨areaIndex (3,8,9),true,(19181/62500)⟩, ⟨areaIndex (3,5,9),true,(195837/500000)⟩,
   ⟨areaIndex (2,5,9),true,(80943/200000)⟩, ⟨areaIndex (0,5,7),true,(319947/1000000)⟩, ⟨areaIndex (0,3,5),true,(404279/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[197, 271, 17, 12, 10, 5, 239],⟨areaIndex (0,2,7),true,(58751/250000)⟩⟩, .regular ⟨.polynomial 11,[9, 27, 10, 30, 266, 269, 197],⟨areaIndex (1,8,9),true,(46601/200000)⟩⟩,
   .regular ⟨.polynomial 45,[286, 264, 21, 199, 281, 15, 36],⟨areaIndex (0,3,8),true,(7391/40000)⟩⟩, .regular ⟨.polynomial 46,[0, 12, 10, 200, 44, 265, 199],⟨areaIndex (0,8,9),true,(105929/500000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 266, 29, 201, 283, 21, 38],⟨areaIndex (0,7,8),true,(64963/500000)⟩⟩, .regular ⟨.polynomial 53,[19, 256, 43, 263, 8, 35, 203],⟨areaIndex (1,4,7),true,(152569/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 257, 15, 264, 271, 36, 204],⟨areaIndex (2,4,7),true,(147893/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 259, 21, 286, 297, 26, 250],⟨areaIndex (1,4,8),true,(16807/125000)⟩⟩,
   .regular ⟨.polynomial 47,[51, 260, 21, 287, 205, 27, 251],⟨areaIndex (2,4,8),true,(32661/200000)⟩⟩, .regular ⟨.polynomial 48,[52, 53, 20, 33, 206, 263, 205],⟨areaIndex (0,7,9),true,(158841/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[269, 34, 46, 264, 23, 261, 43],⟨areaIndex (5,7,9),true,(167483/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 293, 277],⟨areaIndex (0,2,3),true,(105251/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(105251/250000)⟩, ⟨areaIndex (5,7,9),true,(167483/1000000)⟩, ⟨areaIndex (0,7,9),true,(158841/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(32661/200000)⟩, ⟨areaIndex (1,4,8),true,(16807/125000)⟩, ⟨areaIndex (2,4,7),true,(147893/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(152569/1000000)⟩, ⟨areaIndex (0,7,8),true,(64963/500000)⟩, ⟨areaIndex (0,8,9),true,(105929/500000)⟩,
   ⟨areaIndex (0,3,8),true,(7391/40000)⟩, ⟨areaIndex (1,8,9),true,(46601/200000)⟩, ⟨areaIndex (0,2,7),true,(58751/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[9, 289, 13],⟨areaIndex (0,3,5),true,(81003/200000)⟩⟩, .regular ⟨.polynomial 22,[295, 3, 267],⟨areaIndex (0,3,9),true,(344841/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[285, 8, 272],⟨areaIndex (1,3,4),true,(338569/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 283, 267],⟨areaIndex (1,4,5),true,(40057/125000)⟩⟩,
   .regular ⟨.polynomial 24,[284, 14, 265],⟨areaIndex (1,5,9),true,(83801/200000)⟩⟩, .regular ⟨.polynomial 25,[283, 10, 275],⟨areaIndex (2,3,4),true,(333893/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 280, 270],⟨areaIndex (2,4,5),true,(69861/200000)⟩⟩, .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(12629/15625)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(666107/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(130139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[269, 293, 304, 44, 219, 28, 218],⟨areaIndex (2,5,7),false,(643083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[270, 294, 305, 45, 10, 37],⟨areaIndex (3,5,7),true,(132847/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(132847/1000000)⟩, ⟨areaIndex (2,5,7),false,(643083/1000000)⟩, ⟨areaIndex (2,3,4),false,(130139/200000)⟩,
   ⟨areaIndex (2,4,5),false,(666107/1000000)⟩, ⟨areaIndex (2,5,9),false,(12629/15625)⟩, ⟨areaIndex (2,4,5),true,(69861/200000)⟩,
   ⟨areaIndex (2,3,4),true,(333893/1000000)⟩, ⟨areaIndex (1,5,9),true,(83801/200000)⟩, ⟨areaIndex (1,4,5),true,(40057/125000)⟩,
   ⟨areaIndex (1,3,4),true,(338569/1000000)⟩, ⟨areaIndex (0,3,9),true,(344841/1000000)⟩, ⟨areaIndex (0,3,5),true,(81003/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[271, 295, 306, 46, 305, 8, 283],⟨areaIndex (4,5,7),true,(71249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[267, 277, 302, 304, 37, 10, 39],⟨areaIndex (1,3,8),true,(102263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[268, 278, 303, 305, 14, 8, 39],⟨areaIndex (2,3,8),true,(20253/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[269, 279, 304, 306, 309, 285, 3],⟨areaIndex (3,7,8),true,(99193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[269, 277, 24, 305, 320, 34, 302],⟨areaIndex (1,2,8),true,(97447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[270, 278, 25, 306, 29, 4, 280],⟨areaIndex (4,7,8),true,(113759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[269, 6, 48, 301, 304, 295, 39],⟨areaIndex (2,7,9),true,(122277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[270, 32, 299, 5, 305, 296, 40],⟨areaIndex (2,8,9),true,(221773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[228, 8, 49, 298, 324, 44, 322],⟨areaIndex (0,1,7),true,(245373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 285, 295, 24, 2, 284, 22],⟨areaIndex (7,8,9),true,(28837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 49, 50, 296, 47, 10],⟨areaIndex (3,5,8),true,(5091/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[15, 284, 3, 297, 17, 294, 291],⟨areaIndex (3,4,8),true,(142119/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(142119/1000000)⟩, ⟨areaIndex (3,5,8),true,(5091/40000)⟩, ⟨areaIndex (7,8,9),true,(28837/250000)⟩,
   ⟨areaIndex (0,1,7),true,(245373/1000000)⟩, ⟨areaIndex (2,8,9),true,(221773/1000000)⟩, ⟨areaIndex (2,7,9),true,(122277/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(113759/1000000)⟩, ⟨areaIndex (1,2,8),true,(97447/1000000)⟩, ⟨areaIndex (3,7,8),true,(99193/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(20253/50000)⟩, ⟨areaIndex (1,3,8),true,(102263/250000)⟩, ⟨areaIndex (4,5,7),true,(71249/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[265, 287, 290, 294, 50, 20, 19],⟨areaIndex (1,5,7),true,(199987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[266, 288, 291, 295, 50, 18, 46],⟨areaIndex (2,5,7),true,(83393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[267, 289, 292, 296, 11, 29, 6],⟨areaIndex (2,7,8),true,(106379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[268, 290, 293, 297, 4, 291, 288],⟨areaIndex (5,7,8),true,(19729/200000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 0],⟨areaIndex (1,3,5),true,(44043/62500)⟩⟩, .regular ⟨.polynomial 34,[13, 1],⟨areaIndex (2,3,5),true,(44043/62500)⟩⟩,
   .regular ⟨.polynomial 0,[9, 324, 313],⟨areaIndex (0,1,3),true,(431373/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 320, 8],⟨areaIndex (0,3,5),true,(8101/20000)⟩⟩,
   .regular ⟨.polynomial 37,[321, 39, 4],⟨areaIndex (0,5,7),true,(321571/1000000)⟩⟩, .regular ⟨.polynomial 38,[307, 13, 294],⟨areaIndex (2,5,9),true,(407773/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 300, 35],⟨areaIndex (3,5,9),true,(39333/100000)⟩⟩, .regular ⟨.polynomial 40,[19, 301, 13],⟨areaIndex (3,8,9),true,(307541/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(307541/1000000)⟩, ⟨areaIndex (3,5,9),true,(39333/100000)⟩, ⟨areaIndex (2,5,9),true,(407773/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(321571/1000000)⟩, ⟨areaIndex (0,3,5),true,(8101/20000)⟩, ⟨areaIndex (0,1,3),true,(431373/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(44043/62500)⟩, ⟨areaIndex (1,3,5),true,(44043/62500)⟩, ⟨areaIndex (5,7,8),true,(19729/200000)⟩,
   ⟨areaIndex (2,7,8),true,(106379/500000)⟩, ⟨areaIndex (2,5,7),true,(83393/200000)⟩, ⟨areaIndex (1,5,7),true,(199987/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[340, 2, 245, 322, 292],⟨areaIndex (1,2,5),true,(111973/1000000)⟩⟩, .regular ⟨.polynomial 57,[0, 314, 323, 7, 29],⟨areaIndex (1,2,3),true,(93967/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 321, 332, 9, 297],⟨areaIndex (3,5,7),true,(16607/125000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 10, 316, 247],⟨areaIndex (1,3,9),true,(22601/200000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 5, 6, 311, 248],⟨areaIndex (4,5,9),true,(193291/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 13, 315, 2, 30],⟨areaIndex (3,5,8),true,(127307/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 9, 313, 53, 35, 336, 250],⟨areaIndex (0,4,7),true,(44573/250000)⟩⟩, .regular ⟨.polynomial 43,[252, 326, 17, 12, 10, 5, 294],⟨areaIndex (0,2,7),true,(119187/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 27, 10, 30, 321, 324, 252],⟨areaIndex (1,8,9),true,(117849/500000)⟩⟩, .regular ⟨.polynomial 45,[341, 319, 21, 254, 336, 15, 36],⟨areaIndex (0,3,8),true,(92543/500000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 12, 10, 255, 44, 320, 254],⟨areaIndex (0,8,9),true,(53293/250000)⟩⟩, .regular ⟨.polynomial 56,[4, 321, 29, 256, 338, 21, 38],⟨areaIndex (0,7,8),true,(32689/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(32689/250000)⟩, ⟨areaIndex (0,8,9),true,(53293/250000)⟩, ⟨areaIndex (0,3,8),true,(92543/500000)⟩,
   ⟨areaIndex (1,8,9),true,(117849/500000)⟩, ⟨areaIndex (0,2,7),true,(119187/500000)⟩, ⟨areaIndex (0,4,7),true,(44573/250000)⟩,
   ⟨areaIndex (3,5,8),true,(127307/1000000)⟩, ⟨areaIndex (4,5,9),true,(193291/1000000)⟩, ⟨areaIndex (1,3,9),true,(22601/200000)⟩,
   ⟨areaIndex (3,5,7),true,(16607/125000)⟩, ⟨areaIndex (1,2,3),true,(93967/1000000)⟩, ⟨areaIndex (1,2,5),true,(111973/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[19, 311, 43, 318, 8, 35, 258],⟨areaIndex (1,4,7),true,(153221/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 312, 15, 319, 326, 36, 259],⟨areaIndex (2,4,7),true,(148273/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 314, 21, 341, 352, 26, 305],⟨areaIndex (1,4,8),true,(135059/1000000)⟩⟩, .regular ⟨.polynomial 47,[51, 315, 21, 342, 260, 27, 306],⟨areaIndex (2,4,8),true,(163997/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 53, 20, 33, 261, 318, 260],⟨areaIndex (0,7,9),true,(32191/200000)⟩⟩, .regular ⟨.polynomial 18,[324, 34, 46, 319, 23, 316, 43],⟨areaIndex (5,7,9),true,(168117/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 348, 332],⟨areaIndex (0,2,3),true,(212187/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 344, 13],⟨areaIndex (0,3,5),true,(405393/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[350, 3, 322],⟨areaIndex (0,3,9),true,(69391/200000)⟩⟩, .regular ⟨.polynomial 54,[340, 8, 327],⟨areaIndex (1,3,4),true,(339221/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 338, 322],⟨areaIndex (1,4,5),true,(321059/1000000)⟩⟩, .regular ⟨.polynomial 24,[339, 14, 320],⟨areaIndex (1,5,9),true,(210849/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(210849/500000)⟩, ⟨areaIndex (1,4,5),true,(321059/1000000)⟩, ⟨areaIndex (1,3,4),true,(339221/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(69391/200000)⟩, ⟨areaIndex (0,3,5),true,(405393/1000000)⟩, ⟨areaIndex (0,2,3),true,(212187/500000)⟩,
   ⟨areaIndex (5,7,9),true,(168117/1000000)⟩, ⟨areaIndex (0,7,9),true,(32191/200000)⟩, ⟨areaIndex (2,4,8),true,(163997/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(135059/1000000)⟩, ⟨areaIndex (2,4,7),true,(148273/1000000)⟩, ⟨areaIndex (1,4,7),true,(153221/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[338, 10, 330],⟨areaIndex (2,3,4),true,(334273/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 335, 325],⟨areaIndex (2,4,5),true,(349997/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(806709/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(665727/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(650003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[324, 348, 359, 44, 274, 28, 273],⟨areaIndex (2,5,7),false,(643023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[325, 349, 360, 45, 10, 37],⟨areaIndex (3,5,7),true,(132897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[326, 350, 361, 46, 360, 8, 338],⟨areaIndex (4,5,7),true,(14257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[326, 346, 362, 24, 359, 16, 44],⟨areaIndex (4,7,8),true,(114061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[323, 333, 358, 360, 38, 11, 40],⟨areaIndex (1,3,8),true,(410349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[324, 334, 359, 361, 15, 9, 40],⟨areaIndex (2,3,8),true,(101463/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[325, 335, 360, 362, 365, 341, 4],⟨areaIndex (3,7,8),true,(99201/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(99201/1000000)⟩, ⟨areaIndex (2,3,8),true,(101463/250000)⟩, ⟨areaIndex (1,3,8),true,(410349/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(114061/1000000)⟩, ⟨areaIndex (4,5,7),true,(14257/100000)⟩, ⟨areaIndex (3,5,7),true,(132897/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(643023/1000000)⟩, ⟨areaIndex (2,3,4),false,(650003/1000000)⟩, ⟨areaIndex (2,4,5),false,(665727/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(806709/1000000)⟩, ⟨areaIndex (2,4,5),true,(349997/1000000)⟩, ⟨areaIndex (2,3,4),true,(334273/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[325, 333, 25, 361, 376, 35, 358],⟨areaIndex (1,2,8),true,(19519/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[324, 6, 48, 356, 359, 350, 39],⟨areaIndex (2,7,9),true,(30641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[325, 32, 354, 4, 360, 351, 40],⟨areaIndex (2,8,9),true,(223449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[283, 8, 49, 353, 379, 44, 377],⟨areaIndex (0,1,7),true,(62139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 340, 350, 24, 2, 339, 22],⟨areaIndex (7,8,9),true,(57817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 49, 50, 351, 47, 10],⟨areaIndex (3,5,8),true,(5093/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[15, 339, 3, 352, 17, 349, 346],⟨areaIndex (3,4,8),true,(142257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[320, 342, 345, 349, 50, 20, 19],⟨areaIndex (1,5,7),true,(100207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[321, 343, 346, 350, 50, 18, 46],⟨areaIndex (2,5,7),true,(417939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[322, 344, 347, 351, 10, 29, 6],⟨areaIndex (2,7,8),true,(53407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[323, 345, 348, 352, 4, 346, 343],⟨areaIndex (5,7,8),true,(49327/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 0],⟨areaIndex (1,3,5),true,(140941/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(140941/200000)⟩, ⟨areaIndex (5,7,8),true,(49327/500000)⟩, ⟨areaIndex (2,7,8),true,(53407/250000)⟩,
   ⟨areaIndex (2,5,7),true,(417939/1000000)⟩, ⟨areaIndex (1,5,7),true,(100207/250000)⟩, ⟨areaIndex (3,4,8),true,(142257/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(5093/40000)⟩, ⟨areaIndex (7,8,9),true,(57817/500000)⟩, ⟨areaIndex (0,1,7),true,(62139/250000)⟩,
   ⟨areaIndex (2,8,9),true,(223449/1000000)⟩, ⟨areaIndex (2,7,9),true,(30641/250000)⟩, ⟨areaIndex (1,2,8),true,(19519/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[12, 1],⟨areaIndex (2,3,5),true,(140941/200000)⟩⟩, .regular ⟨.polynomial 0,[9, 379, 368],⟨areaIndex (0,1,3),true,(108639/250000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 375, 8],⟨areaIndex (0,3,5),true,(405411/1000000)⟩⟩, .regular ⟨.polynomial 37,[376, 39, 4],⟨areaIndex (0,5,7),true,(32241/100000)⟩⟩,
   .regular ⟨.polynomial 38,[362, 13, 349],⟨areaIndex (2,5,9),true,(409449/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 355, 35],⟨areaIndex (3,5,9),true,(197007/500000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 356, 13],⟨areaIndex (3,8,9),true,(61567/200000)⟩⟩, .regular ⟨.polynomial 41,[395, 2, 300, 377, 347],⟨areaIndex (1,2,5),true,(56123/500000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 369, 378, 7, 29],⟨areaIndex (1,2,3),true,(4709/50000)⟩⟩, .regular ⟨.polynomial 3,[6, 376, 387, 9, 352],⟨areaIndex (3,5,7),true,(66451/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 10, 371, 302],⟨areaIndex (1,3,9),true,(11317/100000)⟩⟩, .regular ⟨.polynomial 51,[33, 5, 6, 366, 303],⟨areaIndex (4,5,9),true,(97013/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(97013/500000)⟩, ⟨areaIndex (1,3,9),true,(11317/100000)⟩, ⟨areaIndex (3,5,7),true,(66451/500000)⟩,
   ⟨areaIndex (1,2,3),true,(4709/50000)⟩, ⟨areaIndex (1,2,5),true,(56123/500000)⟩, ⟨areaIndex (3,8,9),true,(61567/200000)⟩,
   ⟨areaIndex (3,5,9),true,(197007/500000)⟩, ⟨areaIndex (2,5,9),true,(409449/1000000)⟩, ⟨areaIndex (0,5,7),true,(32241/100000)⟩,
   ⟨areaIndex (0,3,5),true,(405411/1000000)⟩, ⟨areaIndex (0,1,3),true,(108639/250000)⟩, ⟨areaIndex (2,3,5),true,(140941/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[11, 13, 370, 2, 30],⟨areaIndex (3,5,8),true,(63669/500000)⟩⟩, .regular ⟨.polynomial 52,[36, 9, 368, 53, 35, 391, 305],⟨areaIndex (0,4,7),true,(11197/62500)⟩⟩,
   .regular ⟨.polynomial 43,[307, 381, 17, 12, 10, 5, 349],⟨areaIndex (0,2,7),true,(240291/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 26, 10, 29, 376, 379, 307],⟨areaIndex (1,8,9),true,(237177/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[396, 374, 21, 309, 391, 15, 36],⟨areaIndex (0,3,8),true,(46313/250000)⟩⟩, .regular ⟨.polynomial 46,[0, 12, 10, 310, 44, 375, 309],⟨areaIndex (0,8,9),true,(26737/125000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 376, 33, 311, 393, 21, 38],⟨areaIndex (0,7,8),true,(131213/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 366, 43, 373, 8, 35, 313],⟨areaIndex (1,4,7),true,(76791/500000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 367, 15, 374, 381, 36, 314],⟨areaIndex (2,4,7),true,(148481/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 369, 21, 396, 407, 26, 360],⟨areaIndex (1,4,8),true,(33853/250000)⟩⟩,
   .regular ⟨.polynomial 47,[51, 370, 21, 397, 315, 27, 361],⟨areaIndex (2,4,8),true,(164399/1000000)⟩⟩, .regular ⟨.polynomial 48,[52, 53, 20, 33, 316, 373, 315],⟨areaIndex (0,7,9),true,(162051/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(162051/1000000)⟩, ⟨areaIndex (2,4,8),true,(164399/1000000)⟩, ⟨areaIndex (1,4,8),true,(33853/250000)⟩,
   ⟨areaIndex (2,4,7),true,(148481/1000000)⟩, ⟨areaIndex (1,4,7),true,(76791/500000)⟩, ⟨areaIndex (0,7,8),true,(131213/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(26737/125000)⟩, ⟨areaIndex (0,3,8),true,(46313/250000)⟩, ⟨areaIndex (1,8,9),true,(237177/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(240291/1000000)⟩, ⟨areaIndex (0,4,7),true,(11197/62500)⟩, ⟨areaIndex (3,5,8),true,(63669/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 18,[379, 34, 46, 374, 23, 371, 43],⟨areaIndex (5,7,9),true,(84219/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 403, 387],⟨areaIndex (0,2,3),true,(426291/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 399, 13],⟨areaIndex (0,3,5),true,(40559/100000)⟩⟩, .regular ⟨.polynomial 22,[405, 3, 377],⟨areaIndex (0,3,9),true,(348051/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[395, 8, 382],⟨areaIndex (1,3,4),true,(169791/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 393, 377],⟨areaIndex (1,4,5),true,(80353/250000)⟩⟩,
   .regular ⟨.polynomial 24,[394, 14, 375],⟨areaIndex (1,5,9),true,(423177/1000000)⟩⟩, .regular ⟨.polynomial 25,[393, 10, 385],⟨areaIndex (2,3,4),true,(334481/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 390, 380],⟨areaIndex (2,4,5),true,(350399/1000000)⟩⟩, .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(402987/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(665519/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(649601/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(649601/1000000)⟩, ⟨areaIndex (2,4,5),false,(665519/1000000)⟩, ⟨areaIndex (2,5,9),false,(402987/500000)⟩,
   ⟨areaIndex (2,4,5),true,(350399/1000000)⟩, ⟨areaIndex (2,3,4),true,(334481/1000000)⟩, ⟨areaIndex (1,5,9),true,(423177/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(80353/250000)⟩, ⟨areaIndex (1,3,4),true,(169791/500000)⟩, ⟨areaIndex (0,3,9),true,(348051/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(40559/100000)⟩, ⟨areaIndex (0,2,3),true,(426291/1000000)⟩, ⟨areaIndex (5,7,9),true,(84219/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[379, 403, 414, 44, 329, 28, 328],⟨areaIndex (2,5,7),false,(64299/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[380, 404, 415, 45, 10, 37],⟨areaIndex (3,5,7),true,(132923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[381, 405, 416, 46, 415, 8, 393],⟨areaIndex (4,5,7),true,(142613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[381, 401, 417, 24, 414, 16, 44],⟨areaIndex (4,7,8),true,(114251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[378, 388, 413, 415, 38, 11, 40],⟨areaIndex (1,3,8),true,(51387/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[379, 389, 414, 416, 15, 9, 40],⟨areaIndex (2,3,8),true,(50787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[380, 390, 415, 417, 420, 396, 4],⟨areaIndex (3,7,8),true,(19841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[380, 388, 25, 416, 431, 35, 413],⟨areaIndex (1,2,8),true,(97677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[379, 6, 48, 411, 414, 405, 39],⟨areaIndex (2,7,9),true,(122721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[380, 32, 409, 4, 415, 406, 40],⟨areaIndex (2,8,9),true,(112191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[338, 8, 49, 408, 434, 44, 432],⟨areaIndex (0,1,7),true,(125193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 395, 405, 24, 2, 394, 22],⟨areaIndex (7,8,9),true,(28947/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(28947/250000)⟩, ⟨areaIndex (0,1,7),true,(125193/500000)⟩, ⟨areaIndex (2,8,9),true,(112191/500000)⟩,
   ⟨areaIndex (2,7,9),true,(122721/1000000)⟩, ⟨areaIndex (1,2,8),true,(97677/1000000)⟩, ⟨areaIndex (3,7,8),true,(19841/200000)⟩,
   ⟨areaIndex (2,3,8),true,(50787/125000)⟩, ⟨areaIndex (1,3,8),true,(51387/125000)⟩, ⟨areaIndex (4,7,8),true,(114251/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(142613/1000000)⟩, ⟨areaIndex (3,5,7),true,(132923/1000000)⟩, ⟨areaIndex (2,5,7),false,(64299/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 49, 50, 406, 47, 10],⟨areaIndex (3,5,8),true,(31837/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[15, 394, 3, 407, 17, 404, 401],⟨areaIndex (3,4,8),true,(71163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[375, 397, 400, 404, 50, 20, 19],⟨areaIndex (1,5,7),true,(401311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[376, 398, 401, 405, 50, 18, 46],⟨areaIndex (2,5,7),true,(418487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[377, 399, 402, 406, 10, 29, 6],⟨areaIndex (2,7,8),true,(1713/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[378, 400, 403, 407, 4, 401, 398],⟨areaIndex (5,7,8),true,(98657/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 0],⟨areaIndex (1,3,5),true,(88089/125000)⟩⟩, .regular ⟨.polynomial 34,[12, 1],⟨areaIndex (2,3,5),true,(88089/125000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 434, 423],⟨areaIndex (0,1,3),true,(218193/500000)⟩⟩, .regular ⟨.polynomial 36,[40, 430, 8],⟨areaIndex (0,3,5),true,(507/1250)⟩⟩,
   .regular ⟨.polynomial 37,[431, 39, 4],⟨areaIndex (0,5,7),true,(32287/100000)⟩⟩, .regular ⟨.polynomial 38,[417, 13, 404],⟨areaIndex (2,5,9),true,(205191/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(205191/500000)⟩, ⟨areaIndex (0,5,7),true,(32287/100000)⟩, ⟨areaIndex (0,3,5),true,(507/1250)⟩,
   ⟨areaIndex (0,1,3),true,(218193/500000)⟩, ⟨areaIndex (2,3,5),true,(88089/125000)⟩, ⟨areaIndex (1,3,5),true,(88089/125000)⟩,
   ⟨areaIndex (5,7,8),true,(98657/1000000)⟩, ⟨areaIndex (2,7,8),true,(1713/8000)⟩, ⟨areaIndex (2,5,7),true,(418487/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(401311/1000000)⟩, ⟨areaIndex (3,4,8),true,(71163/500000)⟩, ⟨areaIndex (3,5,8),true,(31837/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 39,[22, 410, 35],⟨areaIndex (3,5,9),true,(394361/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 411, 13],⟨areaIndex (3,8,9),true,(307993/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[450, 2, 355, 432, 402],⟨areaIndex (1,2,5),true,(112399/1000000)⟩⟩, .regular ⟨.polynomial 57,[0, 424, 433, 7, 29],⟨areaIndex (1,2,3),true,(18857/200000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 431, 442, 9, 407],⟨areaIndex (3,5,7),true,(5317/40000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 10, 426, 357],⟨areaIndex (1,3,9),true,(113253/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 5, 6, 421, 358],⟨areaIndex (4,5,9),true,(194431/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 13, 425, 2, 30],⟨areaIndex (3,5,8),true,(127353/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 9, 423, 53, 35, 446, 360],⟨areaIndex (0,4,7),true,(89817/500000)⟩⟩, .regular ⟨.polynomial 43,[362, 436, 17, 12, 10, 5, 404],⟨areaIndex (0,2,7),true,(241383/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 26, 10, 29, 431, 434, 362],⟨areaIndex (1,8,9),true,(23801/100000)⟩⟩, .regular ⟨.polynomial 45,[451, 429, 21, 364, 446, 15, 36],⟨areaIndex (0,3,8),true,(9267/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(9267/50000)⟩, ⟨areaIndex (1,8,9),true,(23801/100000)⟩, ⟨areaIndex (0,2,7),true,(241383/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(89817/500000)⟩, ⟨areaIndex (3,5,8),true,(127353/1000000)⟩, ⟨areaIndex (4,5,9),true,(194431/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(113253/1000000)⟩, ⟨areaIndex (3,5,7),true,(5317/40000)⟩, ⟨areaIndex (1,2,3),true,(18857/200000)⟩,
   ⟨areaIndex (1,2,5),true,(112399/1000000)⟩, ⟨areaIndex (3,8,9),true,(307993/1000000)⟩, ⟨areaIndex (3,5,9),true,(394361/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 46,[0, 12, 10, 365, 44, 430, 364],⟨areaIndex (0,8,9),true,(214287/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 431, 33, 366, 448, 21, 38],⟨areaIndex (0,7,8),true,(65739/500000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 421, 43, 428, 8, 35, 368],⟨areaIndex (1,4,7),true,(76889/500000)⟩⟩, .regular ⟨.polynomial 14,[19, 422, 15, 429, 436, 36, 369],⟨areaIndex (2,4,7),true,(148597/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 424, 21, 451, 462, 26, 415],⟨areaIndex (1,4,8),true,(135613/1000000)⟩⟩, .regular ⟨.polynomial 47,[51, 425, 21, 452, 370, 27, 416],⟨areaIndex (2,4,8),true,(10289/62500)⟩⟩,
   .regular ⟨.polynomial 48,[52, 53, 20, 33, 371, 428, 370],⟨areaIndex (0,7,9),true,(40663/250000)⟩⟩, .regular ⟨.polynomial 18,[434, 34, 46, 429, 23, 426, 43],⟨areaIndex (5,7,9),true,(10539/62500)⟩⟩,
   .regular ⟨.polynomial 20,[10, 458, 442],⟨areaIndex (0,2,3),true,(427383/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 454, 13],⟨areaIndex (0,3,5),true,(405693/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[460, 3, 432],⟨areaIndex (0,3,9),true,(87163/250000)⟩⟩, .regular ⟨.polynomial 54,[450, 8, 437],⟨areaIndex (1,3,4),true,(169889/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(169889/500000)⟩, ⟨areaIndex (0,3,9),true,(87163/250000)⟩, ⟨areaIndex (0,3,5),true,(405693/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(427383/1000000)⟩, ⟨areaIndex (5,7,9),true,(10539/62500)⟩, ⟨areaIndex (0,7,9),true,(40663/250000)⟩,
   ⟨areaIndex (2,4,8),true,(10289/62500)⟩, ⟨areaIndex (1,4,8),true,(135613/1000000)⟩, ⟨areaIndex (2,4,7),true,(148597/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(76889/500000)⟩, ⟨areaIndex (0,7,8),true,(65739/500000)⟩, ⟨areaIndex (0,8,9),true,(214287/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[7, 448, 432],⟨areaIndex (1,4,5),true,(321613/1000000)⟩⟩, .regular ⟨.polynomial 24,[449, 14, 430],⟨areaIndex (1,5,9),true,(42401/100000)⟩⟩,
   .regular ⟨.polynomial 25,[448, 10, 440],⟨areaIndex (2,3,4),true,(334597/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 445, 435],⟨areaIndex (2,4,5),true,(10957/31250)⟩⟩,
   .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(805569/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(665403/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(20293/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[434, 458, 469, 44, 384, 28, 383],⟨areaIndex (2,5,7),false,(160743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[435, 459, 470, 45, 10, 37],⟨areaIndex (3,5,7),true,(16617/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[436, 460, 471, 46, 470, 8, 448],⟨areaIndex (4,5,7),true,(142637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[436, 456, 472, 24, 469, 16, 44],⟨areaIndex (4,7,8),true,(28589/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[433, 443, 468, 470, 38, 11, 40],⟨areaIndex (1,3,8),true,(102879/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(102879/250000)⟩, ⟨areaIndex (4,7,8),true,(28589/250000)⟩, ⟨areaIndex (4,5,7),true,(142637/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16617/125000)⟩, ⟨areaIndex (2,5,7),false,(160743/250000)⟩, ⟨areaIndex (2,3,4),false,(20293/31250)⟩,
   ⟨areaIndex (2,4,5),false,(665403/1000000)⟩, ⟨areaIndex (2,5,9),false,(805569/1000000)⟩, ⟨areaIndex (2,4,5),true,(10957/31250)⟩,
   ⟨areaIndex (2,3,4),true,(334597/1000000)⟩, ⟨areaIndex (1,5,9),true,(42401/100000)⟩, ⟨areaIndex (1,4,5),true,(321613/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[434, 444, 469, 471, 15, 9, 40],⟨areaIndex (2,3,8),true,(203273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[435, 445, 470, 472, 475, 451, 4],⟨areaIndex (3,7,8),true,(99207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[435, 443, 25, 471, 486, 35, 468],⟨areaIndex (1,2,8),true,(97723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[434, 6, 48, 466, 469, 460, 39],⟨areaIndex (2,7,9),true,(122809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[435, 32, 464, 4, 470, 461, 40],⟨areaIndex (2,8,9),true,(28113/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[393, 8, 49, 463, 489, 44, 487],⟨areaIndex (0,1,7),true,(251437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 450, 460, 24, 2, 449, 22],⟨areaIndex (7,8,9),true,(28969/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 49, 50, 461, 47, 10],⟨areaIndex (3,5,8),true,(63679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[15, 449, 3, 462, 17, 459, 456],⟨areaIndex (3,4,8),true,(35591/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[430, 452, 455, 459, 50, 20, 19],⟨areaIndex (1,5,7),true,(25099/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[431, 453, 456, 460, 50, 18, 46],⟨areaIndex (2,5,7),true,(418793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[432, 454, 457, 461, 10, 29, 6],⟨areaIndex (2,7,8),true,(214403/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(214403/1000000)⟩, ⟨areaIndex (2,5,7),true,(418793/1000000)⟩, ⟨areaIndex (1,5,7),true,(25099/62500)⟩,
   ⟨areaIndex (3,4,8),true,(35591/250000)⟩, ⟨areaIndex (3,5,8),true,(63679/500000)⟩, ⟨areaIndex (7,8,9),true,(28969/250000)⟩,
   ⟨areaIndex (0,1,7),true,(251437/1000000)⟩, ⟨areaIndex (2,8,9),true,(28113/125000)⟩, ⟨areaIndex (2,7,9),true,(122809/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(97723/1000000)⟩, ⟨areaIndex (3,7,8),true,(99207/1000000)⟩, ⟨areaIndex (2,3,8),true,(203273/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[433, 455, 458, 462, 4, 456, 453],⟨areaIndex (5,7,8),true,(98659/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 0],⟨areaIndex (1,3,5),true,(176179/250000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 1],⟨areaIndex (2,3,5),true,(176179/250000)⟩⟩, .regular ⟨.polynomial 0,[9, 489, 478],⟨areaIndex (0,1,3),true,(437437/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 485, 8],⟨areaIndex (0,3,5),true,(202849/500000)⟩⟩, .regular ⟨.polynomial 37,[486, 39, 4],⟨areaIndex (0,5,7),true,(323137/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[472, 13, 459],⟨areaIndex (2,5,9),true,(51363/125000)⟩⟩, .regular ⟨.polynomial 39,[22, 465, 35],⟨areaIndex (3,5,9),true,(1233/3125)⟩⟩,
   .regular ⟨.polynomial 40,[18, 466, 13],⟨areaIndex (3,8,9),true,(308083/1000000)⟩⟩, .regular ⟨.polynomial 41,[505, 2, 410, 487, 457],⟨areaIndex (1,2,5),true,(28121/250000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 479, 488, 7, 29],⟨areaIndex (1,2,3),true,(47171/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 486, 497, 9, 462],⟨areaIndex (3,5,7),true,(132937/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(132937/1000000)⟩, ⟨areaIndex (1,2,3),true,(47171/500000)⟩, ⟨areaIndex (1,2,5),true,(28121/250000)⟩,
   ⟨areaIndex (3,8,9),true,(308083/1000000)⟩, ⟨areaIndex (3,5,9),true,(1233/3125)⟩, ⟨areaIndex (2,5,9),true,(51363/125000)⟩,
   ⟨areaIndex (0,5,7),true,(323137/1000000)⟩, ⟨areaIndex (0,3,5),true,(202849/500000)⟩, ⟨areaIndex (0,1,3),true,(437437/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(176179/250000)⟩, ⟨areaIndex (1,3,5),true,(176179/250000)⟩, ⟨areaIndex (5,7,8),true,(98659/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 4,[1, 4, 10, 481, 412],⟨areaIndex (1,3,9),true,(56649/500000)⟩⟩, .regular ⟨.polynomial 51,[33, 5, 6, 476, 413],⟨areaIndex (4,5,9),true,(194659/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 13, 480, 2, 30],⟨areaIndex (3,5,8),true,(127361/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 9, 478, 53, 35, 501, 415],⟨areaIndex (0,4,7),true,(44977/250000)⟩⟩,
   .regular ⟨.polynomial 43,[417, 491, 17, 12, 10, 5, 459],⟨areaIndex (0,2,7),true,(121003/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 26, 10, 29, 486, 489, 417],⟨areaIndex (1,8,9),true,(119239/500000)⟩⟩,
   .regular ⟨.polynomial 45,[506, 484, 21, 419, 501, 15, 36],⟨areaIndex (0,3,8),true,(185389/1000000)⟩⟩, .regular ⟨.polynomial 46,[0, 12, 10, 420, 44, 485, 419],⟨areaIndex (0,8,9),true,(42901/200000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 486, 33, 421, 503, 21, 38],⟨areaIndex (0,7,8),true,(65813/500000)⟩⟩, .regular ⟨.polynomial 53,[19, 476, 43, 483, 8, 35, 423],⟨areaIndex (1,4,7),true,(153889/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 477, 15, 484, 491, 36, 424],⟨areaIndex (2,4,7),true,(74331/500000)⟩⟩, .regular ⟨.polynomial 15,[19, 479, 21, 506, 517, 26, 470],⟨areaIndex (1,4,8),true,(8483/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(8483/62500)⟩, ⟨areaIndex (2,4,7),true,(74331/500000)⟩, ⟨areaIndex (1,4,7),true,(153889/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(65813/500000)⟩, ⟨areaIndex (0,8,9),true,(42901/200000)⟩, ⟨areaIndex (0,3,8),true,(185389/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(119239/500000)⟩, ⟨areaIndex (0,2,7),true,(121003/500000)⟩, ⟨areaIndex (0,4,7),true,(44977/250000)⟩,
   ⟨areaIndex (3,5,8),true,(127361/1000000)⟩, ⟨areaIndex (4,5,9),true,(194659/1000000)⟩, ⟨areaIndex (1,3,9),true,(56649/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[51, 480, 21, 507, 425, 27, 471],⟨areaIndex (2,4,8),true,(10297/62500)⟩⟩, .regular ⟨.polynomial 48,[52, 53, 20, 33, 426, 483, 425],⟨areaIndex (0,7,9),true,(40749/250000)⟩⟩,
   .regular ⟨.polynomial 18,[489, 34, 46, 484, 23, 481, 43],⟨areaIndex (5,7,9),true,(168727/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 513, 497],⟨areaIndex (0,2,3),true,(214003/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 509, 13],⟨areaIndex (0,3,5),true,(1623/4000)⟩⟩, .regular ⟨.polynomial 22,[515, 3, 487],⟨areaIndex (0,3,9),true,(87249/250000)⟩⟩,
   .regular ⟨.polynomial 54,[505, 8, 492],⟨areaIndex (1,3,4),true,(339889/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 503, 487],⟨areaIndex (1,4,5),true,(5027/15625)⟩⟩,
   .regular ⟨.polynomial 24,[504, 14, 485],⟨areaIndex (1,5,9),true,(212239/500000)⟩⟩, .regular ⟨.polynomial 25,[503, 10, 495],⟨areaIndex (2,3,4),true,(167331/500000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 500, 490],⟨areaIndex (2,4,5),true,(10961/31250)⟩⟩, .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(805341/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(805341/1000000)⟩, ⟨areaIndex (2,4,5),true,(10961/31250)⟩, ⟨areaIndex (2,3,4),true,(167331/500000)⟩,
   ⟨areaIndex (1,5,9),true,(212239/500000)⟩, ⟨areaIndex (1,4,5),true,(5027/15625)⟩, ⟨areaIndex (1,3,4),true,(339889/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(87249/250000)⟩, ⟨areaIndex (0,3,5),true,(1623/4000)⟩, ⟨areaIndex (0,2,3),true,(214003/500000)⟩,
   ⟨areaIndex (5,7,9),true,(168727/1000000)⟩, ⟨areaIndex (0,7,9),true,(40749/250000)⟩, ⟨areaIndex (2,4,8),true,(10297/62500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(332669/500000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(20289/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[489, 513, 524, 44, 439, 28, 438],⟨areaIndex (2,5,7),false,(321481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[490, 514, 525, 45, 10, 37],⟨areaIndex (3,5,7),true,(132943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[491, 515, 526, 46, 525, 8, 503],⟨areaIndex (4,5,7),true,(2853/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[491, 511, 527, 24, 524, 16, 44],⟨areaIndex (4,7,8),true,(22883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[488, 498, 523, 525, 38, 11, 40],⟨areaIndex (1,3,8),true,(411757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[489, 499, 524, 526, 15, 9, 40],⟨areaIndex (2,3,8),true,(406689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[490, 500, 525, 527, 530, 506, 4],⟨areaIndex (3,7,8),true,(12401/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[490, 498, 25, 526, 541, 35, 523],⟨areaIndex (1,2,8),true,(24437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[489, 6, 48, 521, 524, 515, 39],⟨areaIndex (2,7,9),true,(61429/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[490, 32, 519, 4, 525, 516, 40],⟨areaIndex (2,8,9),true,(112599/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(112599/500000)⟩, ⟨areaIndex (2,7,9),true,(61429/500000)⟩, ⟨areaIndex (1,2,8),true,(24437/250000)⟩,
   ⟨areaIndex (3,7,8),true,(12401/125000)⟩, ⟨areaIndex (2,3,8),true,(406689/1000000)⟩, ⟨areaIndex (1,3,8),true,(411757/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(22883/200000)⟩, ⟨areaIndex (4,5,7),true,(2853/20000)⟩, ⟨areaIndex (3,5,7),true,(132943/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(321481/500000)⟩, ⟨areaIndex (2,3,4),false,(20289/31250)⟩, ⟨areaIndex (2,4,5),false,(332669/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[448, 8, 49, 518, 544, 44, 542],⟨areaIndex (0,1,7),true,(126019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 505, 515, 24, 2, 504, 22],⟨areaIndex (7,8,9),true,(4637/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 49, 50, 516, 47, 10],⟨areaIndex (3,5,8),true,(31841/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[15, 504, 3, 517, 17, 514, 511],⟨areaIndex (3,4,8),true,(28477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[485, 507, 510, 514, 50, 20, 19],⟨areaIndex (1,5,7),true,(401739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[486, 508, 511, 515, 50, 18, 46],⟨areaIndex (2,5,7),true,(209483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[487, 509, 512, 516, 10, 29, 6],⟨areaIndex (2,7,8),true,(214561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[488, 510, 513, 517, 4, 511, 508],⟨areaIndex (5,7,8),true,(4933/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[458, 29, 514, 16, 45, 46, 534],⟨areaIndex (1,2,7),true,(95589/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 1],⟨areaIndex (1,3,5),true,(352359/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 2],⟨areaIndex (2,3,5),true,(352359/500000)⟩⟩, .regular ⟨.polynomial 0,[10, 545, 534],⟨areaIndex (0,1,3),true,(219019/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(219019/500000)⟩, ⟨areaIndex (2,3,5),true,(352359/500000)⟩, ⟨areaIndex (1,3,5),true,(352359/500000)⟩,
   ⟨areaIndex (1,2,7),true,(95589/1000000)⟩, ⟨areaIndex (5,7,8),true,(4933/50000)⟩, ⟨areaIndex (2,7,8),true,(214561/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(209483/500000)⟩, ⟨areaIndex (1,5,7),true,(401739/1000000)⟩, ⟨areaIndex (3,4,8),true,(28477/200000)⟩,
   ⟨areaIndex (3,5,8),true,(31841/250000)⟩, ⟨areaIndex (7,8,9),true,(4637/40000)⟩, ⟨areaIndex (0,1,7),true,(126019/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 36,[41, 541, 9],⟨areaIndex (0,3,5),true,(405753/1000000)⟩⟩, .regular ⟨.polynomial 37,[542, 40, 5],⟨areaIndex (0,5,7),true,(161643/500000)⟩⟩,
   .regular ⟨.polynomial 58,[462, 532, 8],⟨areaIndex (3,5,7),false,(197517/500000)⟩⟩, .regular ⟨.polynomial 38,[529, 15, 516],⟨areaIndex (2,5,9),true,(205599/500000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 522, 37],⟨areaIndex (3,5,9),true,(39467/100000)⟩⟩, .regular ⟨.polynomial 40,[20, 523, 15],⟨areaIndex (3,8,9),true,(308133/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[562, 2, 467, 544, 514],⟨areaIndex (1,2,5),true,(28133/250000)⟩⟩, .regular ⟨.polynomial 57,[0, 536, 545, 8, 31],⟨areaIndex (1,2,3),true,(151/1600)⟩⟩,
   .regular ⟨.polynomial 3,[7, 543, 554, 10, 519],⟨areaIndex (3,5,7),true,(8309/62500)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 11, 538, 469],⟨areaIndex (1,3,9),true,(28331/250000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 5, 6, 533, 470],⟨areaIndex (4,5,9),true,(194787/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 15, 537, 2, 32],⟨areaIndex (3,5,8),true,(25473/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(25473/200000)⟩, ⟨areaIndex (4,5,9),true,(194787/1000000)⟩, ⟨areaIndex (1,3,9),true,(28331/250000)⟩,
   ⟨areaIndex (3,5,7),true,(8309/62500)⟩, ⟨areaIndex (1,2,3),true,(151/1600)⟩, ⟨areaIndex (1,2,5),true,(28133/250000)⟩,
   ⟨areaIndex (3,8,9),true,(308133/1000000)⟩, ⟨areaIndex (3,5,9),true,(39467/100000)⟩, ⟨areaIndex (2,5,9),true,(205599/500000)⟩,
   ⟨areaIndex (3,5,7),false,(197517/500000)⟩, ⟨areaIndex (0,5,7),true,(161643/500000)⟩, ⟨areaIndex (0,3,5),true,(405753/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 52,[38, 10, 535, 55, 37, 558, 472],⟨areaIndex (0,4,7),true,(180063/1000000)⟩⟩, .regular ⟨.polynomial 43,[474, 548, 19, 13, 11, 5, 516],⟨areaIndex (0,2,7),true,(121181/500000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 17, 10, 549, 543, 21, 474],⟨areaIndex (1,7,9),true,(124949/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 29, 11, 32, 544, 547, 475],⟨areaIndex (1,8,9),true,(29843/125000)⟩⟩,
   .regular ⟨.polynomial 45,[564, 542, 24, 477, 559, 17, 39],⟨areaIndex (0,3,8),true,(23177/125000)⟩⟩, .regular ⟨.polynomial 60,[565, 13, 537, 478, 47, 42, 477],⟨areaIndex (0,4,9),true,(309021/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 14, 12, 479, 48, 544, 478],⟨areaIndex (0,8,9),true,(53657/250000)⟩⟩, .regular ⟨.polynomial 56,[6, 545, 37, 480, 562, 25, 42],⟨areaIndex (0,7,8),true,(131709/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[49, 16, 540, 13, 10, 45, 480],⟨areaIndex (1,4,9),true,(58133/250000)⟩⟩, .regular ⟨.polynomial 53,[23, 536, 48, 543, 11, 40, 483],⟨areaIndex (1,4,7),true,(153951/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 537, 18, 544, 551, 41, 484],⟨areaIndex (2,4,7),true,(148699/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 539, 25, 566, 577, 31, 530],⟨areaIndex (1,4,8),true,(67897/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(67897/500000)⟩, ⟨areaIndex (2,4,7),true,(148699/1000000)⟩, ⟨areaIndex (1,4,7),true,(153951/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(58133/250000)⟩, ⟨areaIndex (0,7,8),true,(131709/1000000)⟩, ⟨areaIndex (0,8,9),true,(53657/250000)⟩,
   ⟨areaIndex (0,4,9),true,(309021/1000000)⟩, ⟨areaIndex (0,3,8),true,(23177/125000)⟩, ⟨areaIndex (1,8,9),true,(29843/125000)⟩,
   ⟨areaIndex (1,7,9),true,(124949/1000000)⟩, ⟨areaIndex (0,2,7),true,(121181/500000)⟩, ⟨areaIndex (0,4,7),true,(180063/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 47,[56, 540, 25, 567, 485, 32, 531],⟨areaIndex (2,4,8),true,(6593/40000)⟩⟩, .regular ⟨.polynomial 48,[57, 58, 24, 38, 486, 543, 485],⟨areaIndex (0,7,9),true,(163189/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[549, 39, 51, 544, 27, 541, 48],⟨areaIndex (5,7,9),true,(84393/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 573, 557],⟨areaIndex (0,2,3),true,(214181/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 569, 16],⟨areaIndex (0,3,5),true,(405781/1000000)⟩⟩, .regular ⟨.polynomial 22,[575, 3, 547],⟨areaIndex (0,3,9),true,(349189/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[571, 10, 34],⟨areaIndex (0,5,7),true,(323369/1000000)⟩⟩, .regular ⟨.polynomial 54,[566, 9, 553],⟨areaIndex (1,3,4),true,(339951/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 564, 548],⟨areaIndex (1,4,5),true,(160897/500000)⟩⟩, .regular ⟨.polynomial 25,[563, 10, 555],⟨areaIndex (2,3,4),true,(334699/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[494, 560, 22],⟨areaIndex (2,3,8),false,(137327/200000)⟩⟩, .regular ⟨.polynomial 49,[10, 561, 551],⟨areaIndex (2,4,5),true,(14033/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(14033/40000)⟩, ⟨areaIndex (2,3,8),false,(137327/200000)⟩, ⟨areaIndex (2,3,4),true,(334699/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(160897/500000)⟩, ⟨areaIndex (1,3,4),true,(339951/1000000)⟩, ⟨areaIndex (0,5,7),true,(323369/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(349189/1000000)⟩, ⟨areaIndex (0,3,5),true,(405781/1000000)⟩, ⟨areaIndex (0,2,3),true,(214181/500000)⟩,
   ⟨areaIndex (5,7,9),true,(84393/500000)⟩, ⟨areaIndex (0,7,9),true,(163189/1000000)⟩, ⟨areaIndex (2,4,8),true,(6593/40000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 28,[27, 554, 9],⟨areaIndex (3,5,9),true,(39473/100000)⟩⟩, .regular ⟨.polynomial 63,[37],⟨areaIndex (0,3,4),false,(280981/500000)⟩⟩,
   .regular ⟨.polynomial 55,[27],⟨areaIndex (2,5,9),false,(805213/1000000)⟩⟩, .regular ⟨.polynomial 55,[35],⟨areaIndex (4,5,9),false,(294401/500000)⟩⟩,
   .regular ⟨.polynomial 31,[41],⟨areaIndex (3,4,5),false,(147641/500000)⟩⟩, .regular ⟨.polynomial 32,[7],⟨areaIndex (2,4,5),false,(665301/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,4),false,(25967/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[554, 578, 589, 54, 504, 36, 503],⟨areaIndex (2,5,7),false,(160739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[555, 579, 590, 55, 15, 46],⟨areaIndex (3,5,7),true,(132947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[556, 580, 591, 56, 590, 12, 568],⟨areaIndex (4,5,7),true,(71329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[552, 562, 587, 589, 46, 14, 48],⟨areaIndex (1,3,8),true,(411893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[553, 563, 588, 590, 19, 13, 48],⟨areaIndex (2,3,8),true,(40677/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(40677/100000)⟩, ⟨areaIndex (1,3,8),true,(411893/1000000)⟩, ⟨areaIndex (4,5,7),true,(71329/500000)⟩,
   ⟨areaIndex (3,5,7),true,(132947/1000000)⟩, ⟨areaIndex (2,5,7),false,(160739/250000)⟩, ⟨areaIndex (2,3,4),false,(25967/40000)⟩,
   ⟨areaIndex (2,4,5),false,(665301/1000000)⟩, ⟨areaIndex (3,4,5),false,(147641/500000)⟩, ⟨areaIndex (4,5,9),false,(294401/500000)⟩,
   ⟨areaIndex (2,5,9),false,(805213/1000000)⟩, ⟨areaIndex (0,3,4),false,(280981/500000)⟩, ⟨areaIndex (3,5,9),true,(39473/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[554, 564, 589, 591, 594, 570, 3],⟨areaIndex (3,7,8),true,(99209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[554, 562, 30, 590, 605, 42, 587],⟨areaIndex (1,2,8),true,(97763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[553, 5, 57, 585, 588, 579, 46],⟨areaIndex (2,7,9),true,(61443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[554, 39, 583, 4, 589, 580, 47],⟨areaIndex (2,8,9),true,(56341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[512, 7, 58, 582, 608, 52, 606],⟨areaIndex (0,1,7),true,(252381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[513, 8, 59, 583, 45, 556],⟨areaIndex (1,3,7),false,(74763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[514, 9, 60, 584, 12, 13],⟨areaIndex (4,5,7),false,(426163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[515, 43, 581, 7, 12, 14],⟨areaIndex (3,4,8),false,(211949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,9, true⟩,[21, 7, 61, 586, 52, 518, 569],⟨areaIndex (5,7,9),false,(494787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[15, 573, 583, 32, 6, 572, 30],⟨areaIndex (7,8,9),true,(115953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 62, 63, 584, 50, 561, 4],⟨areaIndex (1,3,8),false,(367299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[15, 63, 64, 585, 15],⟨areaIndex (2,7,8),false,(14103/31250)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(14103/31250)⟩, ⟨areaIndex (1,3,8),false,(367299/500000)⟩, ⟨areaIndex (7,8,9),true,(115953/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(494787/1000000)⟩, ⟨areaIndex (3,4,8),false,(211949/500000)⟩, ⟨areaIndex (4,5,7),false,(426163/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(74763/200000)⟩, ⟨areaIndex (0,1,7),true,(252381/1000000)⟩, ⟨areaIndex (2,8,9),true,(56341/250000)⟩,
   ⟨areaIndex (2,7,9),true,(61443/500000)⟩, ⟨areaIndex (1,2,8),true,(97763/1000000)⟩, ⟨areaIndex (3,7,8),true,(99209/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 64, 65, 586, 61, 15],⟨areaIndex (3,5,8),true,(127367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[17, 65, 66, 587, 591, 58],⟨areaIndex (3,7,8),false,(263007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[18, 66, 67, 588, 556, 5],⟨areaIndex (7,8,9),false,(42019/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[24, 576, 11, 589, 601, 562],⟨areaIndex (1,8,9),false,(720713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[25, 577, 12, 590, 25],⟨areaIndex (2,8,9),false,(619213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[26, 578, 13, 591, 31, 588, 585],⟨areaIndex (3,4,8),true,(71199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[27, 579, 14, 592, 562, 528],⟨areaIndex (3,8,9),false,(331203/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[560, 582, 585, 589, 68, 31, 63],⟨areaIndex (2,5,7),true,(419063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[561, 583, 586, 590, 20, 43, 16],⟨areaIndex (2,7,8),true,(4293/20000)⟩⟩, .support 64 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [65, 27] ⟨areaIndex (2,4,9),true,(199209/1000000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(199209/1000000)⟩, ⟨areaIndex (2,7,8),true,(4293/20000)⟩, ⟨areaIndex (2,5,7),true,(419063/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(331203/500000)⟩, ⟨areaIndex (3,4,8),true,(71199/500000)⟩, ⟨areaIndex (2,8,9),false,(619213/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(720713/1000000)⟩, ⟨areaIndex (7,8,9),false,(42019/100000)⟩, ⟨areaIndex (3,7,8),false,(263007/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(127367/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(45745614779/100000000000)⟩, ⟨areaIndex (0,1,3),true,(219019/500000)⟩, ⟨areaIndex (0,1,3),false,(155363712217/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(252381/1000000)⟩, ⟨areaIndex (0,1,7),false,(590819/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(214181/500000)⟩, ⟨areaIndex (0,2,3),false,(173882389537/200000000000)⟩, ⟨areaIndex (0,2,4),true,(16978495831/50000000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(7785132797/40000000000)⟩,
   ⟨areaIndex (0,3,4),false,(280981/500000)⟩, ⟨areaIndex (0,3,5),true,(405781/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(23177/125000)⟩, ⟨areaIndex (0,3,9),true,(349189/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(180063/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(309021/1000000)⟩, ⟨areaIndex (0,5,7),true,(323369/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,9),true,(163189/1000000)⟩, ⟨areaIndex (0,8,9),true,(53657/250000)⟩,
   ⟨areaIndex (1,2,3),true,(151/1600)⟩, ⟨areaIndex (1,2,5),true,(28133/250000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,8),true,(97763/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(352359/500000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(411893/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(367299/500000)⟩, ⟨areaIndex (1,3,9),true,(28331/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,8),true,(67897/500000)⟩, ⟨areaIndex (1,4,9),true,(58133/250000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(124949/1000000)⟩, ⟨areaIndex (1,8,9),true,(29843/125000)⟩,
   ⟨areaIndex (1,8,9),false,(720713/1000000)⟩, ⟨areaIndex (2,3,5),true,(352359/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),true,(14033/40000)⟩,
   ⟨areaIndex (2,4,5),false,(665301/1000000)⟩, ⟨areaIndex (2,4,7),true,(148699/1000000)⟩, ⟨areaIndex (2,4,8),true,(6593/40000)⟩,
   ⟨areaIndex (2,4,9),true,(199209/1000000)⟩, ⟨areaIndex (2,5,7),true,(419063/1000000)⟩, ⟨areaIndex (2,5,7),false,(160739/250000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(205599/500000)⟩, ⟨areaIndex (2,5,9),false,(805213/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(4293/20000)⟩, ⟨areaIndex (2,7,8),false,(14103/31250)⟩, ⟨areaIndex (2,7,9),false,(95009484123/200000000000)⟩,
   ⟨areaIndex (2,8,9),true,(56341/250000)⟩, ⟨areaIndex (2,8,9),false,(619213/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(71199/500000)⟩, ⟨areaIndex (3,4,8),false,(211949/500000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(127367/1000000)⟩, ⟨areaIndex (3,5,9),true,(39473/100000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(99209/1000000)⟩, ⟨areaIndex (3,7,8),false,(263007/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(94647/250000)⟩, ⟨areaIndex (3,8,9),true,(308133/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(331203/500000)⟩, ⟨areaIndex (4,5,7),true,(71329/500000)⟩, ⟨areaIndex (4,5,7),false,(426163/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),false,(294401/500000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(4933/50000)⟩, ⟨areaIndex (5,7,9),true,(84393/500000)⟩, ⟨areaIndex (5,7,9),false,(494787/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(115953/1000000)⟩, ⟨areaIndex (7,8,9),false,(42019/100000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmpStage0
