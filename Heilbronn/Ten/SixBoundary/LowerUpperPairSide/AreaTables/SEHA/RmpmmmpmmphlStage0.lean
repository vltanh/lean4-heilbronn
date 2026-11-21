module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(5677/16000)), ((21139/200000),(201211/500000)), ((557907/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(678767/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9622/15625),(881851/1000000)), ((288927/1000000),(683183/1000000)), ((150967/500000),(308079/500000)), ((179831/500000),(748769/1000000)), ((359433/500000),(1)), ((119863/1000000),(475941/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (1,4,6) true, Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(274736788521/500000000000)⟩, ⟨areaIndex (3,5,9),false,(406641231/500000000)⟩, ⟨areaIndex (3,4,9),false,(100826093913/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(707623815487/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(948114649/1000000000)⟩, ⟨areaIndex (2,3,4),false,(73985733/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(188921916799/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(2693146559/3200000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(41165358509/200000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(24886292167/200000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13983543533/50000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(69386617/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(249654503/500000000)⟩, ⟨areaIndex (0,2,3),true,(195558133793/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (274736788521/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406641231/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100826093913/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (707623815487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948114649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (73985733/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188921916799/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42994856361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2693146559/3200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (41165358509/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (24886292167/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13983543533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (69386617/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (249654503/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (195558133793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 3 1 2 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 3 4 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 3 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 6 3 4 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 9 1 2 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 2 3 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 1 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 8 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,6,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,9)]), ((-93/125),[])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,4,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,3,6) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,8,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 3 1 4 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 9 0 1 3 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,3,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,5,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 2 3 4 6

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (3,6,7,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[76, 44, 68, 58, 17],⟨areaIndex (1,2,5),true,(169179/1000000)⟩⟩, .regular ⟨.polynomial 1,[46, 35, 41, 40, 5],⟨areaIndex (2,4,9),true,(193/1600)⟩⟩,
   .regular ⟨.polynomial 2,[77, 27, 64, 53, 15],⟨areaIndex (1,3,8),true,(93663/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 45, 55, 47, 14],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 33, 44, 35, 9],⟨areaIndex (3,5,9),true,(170873/500000)⟩⟩, .regular ⟨.polynomial 5,[49, 24, 40, 0, 8],⟨areaIndex (3,5,8),true,(136123/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 68, 43, 81, 53, 76, 21],⟨areaIndex (1,2,8),true,(1774/15625)⟩⟩, .regular ⟨.polynomial 7,[42, 68, 26, 77, 41, 69, 21],⟨areaIndex (2,8,9),true,(1567/15625)⟩⟩,
   .regular ⟨.polynomial 8,[72, 55, 2, 82, 70, 58, 17],⟨areaIndex (0,5,8),true,(24651/250000)⟩⟩, .regular ⟨.polynomial 9,[28, 63, 34, 59, 4, 56, 16],⟨areaIndex (3,5,8),true,(165223/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 50, 31, 54, 32, 52, 15],⟨areaIndex (5,7,9),true,(20117/125000)⟩⟩, .regular ⟨.polynomial 11,[73, 45, 36, 79, 72, 46, 15],⟨areaIndex (0,8,9),true,(68417/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(68417/500000)⟩, ⟨areaIndex (5,7,9),true,(20117/125000)⟩, ⟨areaIndex (3,5,8),true,(165223/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24651/250000)⟩, ⟨areaIndex (2,8,9),true,(1567/15625)⟩, ⟨areaIndex (1,2,8),true,(1774/15625)⟩,
   ⟨areaIndex (3,5,8),true,(136123/1000000)⟩, ⟨areaIndex (3,5,9),true,(170873/500000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩,
   ⟨areaIndex (1,3,8),true,(93663/1000000)⟩, ⟨areaIndex (2,4,9),true,(193/1600)⟩, ⟨areaIndex (1,2,5),true,(169179/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 46, 37, 11, 63, 47, 16],⟨areaIndex (1,8,9),true,(13089/125000)⟩⟩, .regular ⟨.polynomial 13,[43, 46, 34, 56, 39, 51, 15],⟨areaIndex (2,6,7),true,(120093/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 35, 48, 44, 54, 38, 15],⟨areaIndex (2,4,7),true,(31373/250000)⟩⟩, .regular ⟨.polynomial 15,[73, 36, 57, 61, 67, 13, 17],⟨areaIndex (1,2,7),true,(12519/100000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 35, 43, 50, 57, 5, 17],⟨areaIndex (2,7,8),true,(24437/250000)⟩⟩, .regular ⟨.polynomial 17,[87, 38, 82, 49, 86, 43, 22],⟨areaIndex (0,7,9),true,(36749/200000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 39, 72, 50, 75, 44, 23],⟨areaIndex (1,7,9),true,(142187/1000000)⟩⟩, .regular ⟨.polynomial 19,[50, 51, 58, 45, 63, 40, 24],⟨areaIndex (5,7,9),true,(23171/125000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 39, 51, 12, 59, 45, 24],⟨areaIndex (4,8,9),true,(152779/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 73, 63],⟨areaIndex (1,2,3),true,(31119/100000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 69, 59],⟨areaIndex (1,2,4),true,(18721/62500)⟩⟩, .regular ⟨.polynomial 23,[75, 4, 49],⟨areaIndex (1,3,9),true,(328187/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(328187/1000000)⟩, ⟨areaIndex (1,2,4),true,(18721/62500)⟩, ⟨areaIndex (1,2,3),true,(31119/100000)⟩,
   ⟨areaIndex (4,8,9),true,(152779/1000000)⟩, ⟨areaIndex (5,7,9),true,(23171/125000)⟩, ⟨areaIndex (1,7,9),true,(142187/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(36749/200000)⟩, ⟨areaIndex (2,7,8),true,(24437/250000)⟩, ⟨areaIndex (1,2,7),true,(12519/100000)⟩,
   ⟨areaIndex (2,4,7),true,(31373/250000)⟩, ⟨areaIndex (2,6,7),true,(120093/1000000)⟩, ⟨areaIndex (1,8,9),true,(13089/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[71, 11, 3],⟨areaIndex (1,4,9),true,(350491/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 10, 55],⟨areaIndex (2,3,4),true,(77873/250000)⟩⟩,
   .regular ⟨.polynomial 26,[68, 12, 54],⟨areaIndex (2,3,6),true,(306093/1000000)⟩⟩, .regular ⟨.polynomial 27,[69, 10, 54],⟨areaIndex (2,3,8),true,(70937/250000)⟩⟩,
   .regular ⟨.polynomial 28,[63, 11, 48],⟨areaIndex (2,5,7),true,(70937/250000)⟩⟩, .regular ⟨.polynomial 29,[64, 21, 48],⟨areaIndex (2,5,9),true,(17893/62500)⟩⟩,
   .regular ⟨.polynomial 30,[26, 56, 10],⟨areaIndex (3,5,9),true,(452583/1000000)⟩⟩, .regular ⟨.polynomial 31,[49],⟨areaIndex (1,5,7),true,(389813/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[50],⟨areaIndex (1,5,9),true,(389813/1000000)⟩⟩, .support 33 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [62, 33] ⟨areaIndex (3,4,8),true,(129143/1000000)⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (1,2,5),true,(31119/100000)⟩⟩, .regular ⟨.polynomial 35,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(31119/100000)⟩, ⟨areaIndex (3,4,8),true,(129143/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(389813/1000000)⟩, ⟨areaIndex (1,5,7),true,(389813/1000000)⟩, ⟨areaIndex (3,5,9),true,(452583/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(17893/62500)⟩, ⟨areaIndex (2,5,7),true,(70937/250000)⟩, ⟨areaIndex (2,3,8),true,(70937/250000)⟩,
   ⟨areaIndex (2,3,6),true,(306093/1000000)⟩, ⟨areaIndex (2,3,4),true,(77873/250000)⟩, ⟨areaIndex (1,4,9),true,(350491/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[10],⟨areaIndex (2,4,5),false,(172127/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[52, 3, 97, 99, 108, 13, 12],⟨areaIndex (1,8,9),true,(159483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[52, 28, 29, 100, 113, 91],⟨areaIndex (1,3,8),true,(96187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[53, 29, 30, 101, 111, 91, 7],⟨areaIndex (1,7,8),true,(62181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[53, 66, 22, 103, 116, 18, 95],⟨areaIndex (1,2,7),true,(143933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[53, 60, 29, 32, 106, 72, 70],⟨areaIndex (3,4,8),true,(133491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[53, 84, 94, 1, 52, 50],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[54, 85, 95, 2, 93, 82, 74],⟨areaIndex (4,5,7),true,(158183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[53, 2, 91, 5, 97, 94],⟨areaIndex (1,5,8),true,(14449/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 65, 5, 0, 100, 15, 77],⟨areaIndex (2,8,9),true,(30501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[52, 65, 8, 1, 94, 2, 67],⟨areaIndex (4,7,8),true,(122317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 43, 18, 89, 123, 122, 120],⟨areaIndex (0,1,7),true,(2937/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2937/25000)⟩, ⟨areaIndex (4,7,8),true,(122317/1000000)⟩, ⟨areaIndex (2,8,9),true,(30501/250000)⟩,
   ⟨areaIndex (1,5,8),true,(14449/125000)⟩, ⟨areaIndex (4,5,7),true,(158183/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (3,4,8),true,(133491/1000000)⟩, ⟨areaIndex (1,2,7),true,(143933/1000000)⟩, ⟨areaIndex (1,7,8),true,(62181/500000)⟩,
   ⟨areaIndex (1,3,8),true,(96187/1000000)⟩, ⟨areaIndex (1,8,9),true,(159483/1000000)⟩, ⟨areaIndex (2,4,5),false,(172127/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 38, 83, 20, 124, 123, 121],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 72, 84, 86, 81, 70, 29],⟨areaIndex (7,8,9),true,(26369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[53, 69, 4, 85, 24, 81, 79],⟨areaIndex (3,4,8),true,(1827/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[53, 72, 77, 81, 121, 120, 117],⟨areaIndex (0,2,7),true,(222949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[54, 73, 78, 82, 30, 29, 107],⟨areaIndex (1,2,7),true,(171351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[55, 74, 79, 83, 97, 92, 23],⟨areaIndex (2,5,7),true,(381141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[56, 75, 80, 84, 27, 92, 87],⟨areaIndex (2,6,7),true,(166623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[57, 76, 81, 85, 27, 92, 9],⟨areaIndex (2,7,8),true,(66769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[58, 77, 82, 86, 46, 79, 75],⟨areaIndex (5,7,8),true,(106323/1000000)⟩⟩, .regular ⟨.polynomial 37,[84, 0],⟨areaIndex (2,3,5),true,(706173/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 121, 100],⟨areaIndex (0,2,3),true,(408949/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 111, 101],⟨areaIndex (1,2,3),true,(357351/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(357351/1000000)⟩, ⟨areaIndex (0,2,3),true,(408949/1000000)⟩, ⟨areaIndex (2,3,5),true,(706173/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(106323/1000000)⟩, ⟨areaIndex (2,7,8),true,(66769/500000)⟩, ⟨areaIndex (2,6,7),true,(166623/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(381141/1000000)⟩, ⟨areaIndex (1,2,7),true,(171351/1000000)⟩, ⟨areaIndex (0,2,7),true,(222949/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1827/12500)⟩, ⟨areaIndex (7,8,9),true,(26369/250000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[107, 20, 13],⟨areaIndex (1,4,7),true,(339679/1000000)⟩⟩, .regular ⟨.polynomial 41,[108, 23, 40],⟨areaIndex (1,4,9),true,(202631/500000)⟩⟩,
   .regular ⟨.polynomial 42,[104, 7, 90],⟨areaIndex (2,3,6),true,(352623/1000000)⟩⟩, .regular ⟨.polynomial 43,[105, 7, 90],⟨areaIndex (2,3,8),true,(159769/500000)⟩⟩,
   .regular ⟨.polynomial 44,[99, 18, 83],⟨areaIndex (2,5,9),true,(77001/250000)⟩⟩, .regular ⟨.polynomial 45,[92, 91, 15],⟨areaIndex (3,8,9),true,(72869/250000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 12, 31, 108, 30],⟨areaIndex (1,2,7),true,(91037/500000)⟩⟩, .regular ⟨.polynomial 47,[142, 3, 129, 7, 84],⟨areaIndex (1,3,8),true,(26127/250000)⟩⟩,
   .regular ⟨.polynomial 3,[121, 110, 120, 10, 79],⟨areaIndex (3,5,7),true,(87923/500000)⟩⟩, .regular ⟨.polynomial 9,[88, 123, 3, 119, 38, 116, 76],⟨areaIndex (3,5,8),true,(45317/250000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 110, 91, 10, 8, 112, 75],⟨areaIndex (1,7,9),true,(173197/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 5, 36, 47, 106, 35],⟨areaIndex (1,8,9),true,(33829/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(33829/200000)⟩, ⟨areaIndex (1,7,9),true,(173197/1000000)⟩, ⟨areaIndex (3,5,8),true,(45317/250000)⟩,
   ⟨areaIndex (3,5,7),true,(87923/500000)⟩, ⟨areaIndex (1,3,8),true,(26127/250000)⟩, ⟨areaIndex (1,2,7),true,(91037/500000)⟩,
   ⟨areaIndex (3,8,9),true,(72869/250000)⟩, ⟨areaIndex (2,5,9),true,(77001/250000)⟩, ⟨areaIndex (2,3,8),true,(159769/500000)⟩,
   ⟨areaIndex (2,3,6),true,(352623/1000000)⟩, ⟨areaIndex (1,4,9),true,(202631/500000)⟩, ⟨areaIndex (1,4,7),true,(339679/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[14, 93, 7, 102, 112, 28, 73],⟨areaIndex (2,4,7),true,(134061/1000000)⟩⟩, .regular ⟨.polynomial 49,[148, 92, 135, 40, 24, 42, 85],⟨areaIndex (1,3,8),true,(111233/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[105, 106, 113, 100, 16, 95, 79],⟨areaIndex (5,7,9),true,(187281/1000000)⟩⟩, .regular ⟨.polynomial 20,[49, 94, 106, 29, 114, 9, 39],⟨areaIndex (4,8,9),true,(34133/200000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 128, 118],⟨areaIndex (1,2,3),true,(184037/500000)⟩⟩, .regular ⟨.polynomial 23,[129, 6, 103],⟨areaIndex (1,3,9),true,(359197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[125, 6, 2],⟨areaIndex (1,4,9),true,(43281/100000)⟩⟩, .regular ⟨.polynomial 25,[121, 6, 109],⟨areaIndex (2,3,4),true,(320061/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 106, 5],⟨areaIndex (3,5,9),true,(456127/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(184037/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(679939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[98, 32, 143, 145, 35, 135, 22],⟨areaIndex (1,7,8),true,(131479/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(131479/1000000)⟩, ⟨areaIndex (2,4,5),false,(679939/1000000)⟩, ⟨areaIndex (1,2,5),true,(184037/500000)⟩,
   ⟨areaIndex (3,5,9),true,(456127/1000000)⟩, ⟨areaIndex (2,3,4),true,(320061/1000000)⟩, ⟨areaIndex (1,4,9),true,(43281/100000)⟩,
   ⟨areaIndex (1,3,9),true,(359197/1000000)⟩, ⟨areaIndex (1,2,3),true,(184037/500000)⟩, ⟨areaIndex (4,8,9),true,(34133/200000)⟩,
   ⟨areaIndex (5,7,9),true,(187281/1000000)⟩, ⟨areaIndex (1,3,8),true,(111233/1000000)⟩, ⟨areaIndex (2,4,7),true,(134061/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[99, 33, 144, 146, 155, 6, 5],⟨areaIndex (1,8,9),true,(21847/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[96, 127, 137, 18, 3, 49],⟨areaIndex (2,5,7),false,(61459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[95, 35, 133, 12, 139, 136],⟨areaIndex (1,5,8),true,(121433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[44, 30, 3, 0, 142, 22, 119],⟨areaIndex (2,8,9),true,(127109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[94, 107, 3, 1, 27, 44, 109],⟨areaIndex (4,7,8),true,(64673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[53, 20, 35, 131, 165, 164, 162],⟨areaIndex (0,1,7),true,(125883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[54, 21, 36, 132, 13, 8],⟨areaIndex (1,2,7),true,(192413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[55, 21, 126, 27, 9, 144],⟨areaIndex (1,5,8),true,(16963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 115, 127, 129, 124, 113, 17],⟨areaIndex (7,8,9),true,(21179/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[96, 112, 5, 128, 13, 124, 122],⟨areaIndex (3,4,8),true,(73643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[96, 115, 120, 124, 35, 163, 160],⟨areaIndex (0,2,7),true,(226239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[97, 116, 121, 125, 37, 134, 30],⟨areaIndex (2,5,7),true,(397091/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(397091/1000000)⟩, ⟨areaIndex (0,2,7),true,(226239/1000000)⟩, ⟨areaIndex (3,4,8),true,(73643/500000)⟩,
   ⟨areaIndex (7,8,9),true,(21179/200000)⟩, ⟨areaIndex (1,5,8),true,(16963/125000)⟩, ⟨areaIndex (1,2,7),true,(192413/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(125883/1000000)⟩, ⟨areaIndex (4,7,8),true,(64673/500000)⟩, ⟨areaIndex (2,8,9),true,(127109/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(121433/1000000)⟩, ⟨areaIndex (2,5,7),false,(61459/100000)⟩, ⟨areaIndex (1,8,9),true,(21847/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[98, 117, 122, 126, 33, 134, 129],⟨areaIndex (2,6,7),true,(87603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[99, 118, 123, 127, 33, 134, 9],⟨areaIndex (2,7,8),true,(141083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[100, 119, 124, 128, 28, 121, 117],⟨areaIndex (5,7,8),true,(109283/1000000)⟩⟩, .regular ⟨.polynomial 37,[126, 0],⟨areaIndex (2,3,5),true,(709133/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 163, 142],⟨areaIndex (0,2,3),true,(412239/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 153, 143],⟨areaIndex (1,2,3),true,(378413/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 149, 8],⟨areaIndex (1,3,4),true,(351519/1000000)⟩⟩, .regular ⟨.polynomial 40,[150, 19, 14],⟨areaIndex (1,4,7),true,(14153/40000)⟩⟩,
   .regular ⟨.polynomial 41,[151, 19, 28],⟨areaIndex (1,4,9),true,(438441/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 20, 124],⟨areaIndex (1,5,9),true,(10087/25000)⟩⟩,
   .regular ⟨.polynomial 42,[148, 9, 134],⟨areaIndex (2,3,6),true,(180603/500000)⟩⟩, .regular ⟨.polynomial 43,[149, 9, 134],⟨areaIndex (2,3,8),true,(327083/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(327083/1000000)⟩, ⟨areaIndex (2,3,6),true,(180603/500000)⟩, ⟨areaIndex (1,5,9),true,(10087/25000)⟩,
   ⟨areaIndex (1,4,9),true,(438441/1000000)⟩, ⟨areaIndex (1,4,7),true,(14153/40000)⟩, ⟨areaIndex (1,3,4),true,(351519/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(378413/1000000)⟩, ⟨areaIndex (0,2,3),true,(412239/1000000)⟩, ⟨areaIndex (2,3,5),true,(709133/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(109283/1000000)⟩, ⟨areaIndex (2,7,8),true,(141083/1000000)⟩, ⟨areaIndex (2,6,7),true,(87603/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[143, 20, 127],⟨areaIndex (2,5,9),true,(313109/1000000)⟩⟩, .regular ⟨.polynomial 45,[136, 135, 16],⟨areaIndex (3,8,9),true,(58379/200000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 14, 28, 152, 74],⟨areaIndex (1,2,7),true,(50853/250000)⟩⟩, .regular ⟨.polynomial 3,[164, 153, 163, 11, 122],⟨areaIndex (3,5,7),true,(176243/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[151, 13, 147, 68, 26],⟨areaIndex (4,5,8),true,(93773/1000000)⟩⟩, .regular ⟨.polynomial 9,[132, 10, 3, 163, 32, 160, 120],⟨areaIndex (3,5,8),true,(45571/250000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 154, 135, 12, 9, 156, 119],⟨areaIndex (1,7,9),true,(91971/500000)⟩⟩, .regular ⟨.polynomial 12,[41, 6, 5, 33, 37, 150, 79],⟨areaIndex (1,8,9),true,(38737/200000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 137, 7, 146, 156, 72, 117],⟨areaIndex (2,4,7),true,(134983/1000000)⟩⟩, .regular ⟨.polynomial 49,[192, 136, 179, 11, 68, 36, 129],⟨areaIndex (1,3,8),true,(113083/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[149, 150, 157, 144, 18, 139, 123],⟨areaIndex (5,7,9),true,(93873/500000)⟩⟩, .regular ⟨.polynomial 20,[39, 138, 150, 31, 158, 9, 83],⟨areaIndex (4,8,9),true,(172249/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(172249/1000000)⟩, ⟨areaIndex (5,7,9),true,(93873/500000)⟩, ⟨areaIndex (1,3,8),true,(113083/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(134983/1000000)⟩, ⟨areaIndex (1,8,9),true,(38737/200000)⟩, ⟨areaIndex (1,7,9),true,(91971/500000)⟩,
   ⟨areaIndex (3,5,8),true,(45571/250000)⟩, ⟨areaIndex (4,5,8),true,(93773/1000000)⟩, ⟨areaIndex (3,5,7),true,(176243/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50853/250000)⟩, ⟨areaIndex (3,8,9),true,(58379/200000)⟩, ⟨areaIndex (2,5,9),true,(313109/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[9, 172, 162],⟨areaIndex (1,2,3),true,(97353/250000)⟩⟩, .regular ⟨.polynomial 23,[173, 6, 147],⟨areaIndex (1,3,9),true,(184971/500000)⟩⟩,
   .regular ⟨.polynomial 24,[169, 6, 2],⟨areaIndex (1,4,9),true,(229467/500000)⟩⟩, .regular ⟨.polynomial 25,[165, 6, 153],⟨areaIndex (2,3,4),true,(320983/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 150, 5],⟨areaIndex (3,5,9),true,(456989/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(97353/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(679017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[142, 33, 187, 189, 37, 179, 23],⟨areaIndex (1,7,8),true,(135223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[139, 170, 180, 17, 2, 92],⟨areaIndex (2,5,7),false,(611731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[86, 30, 1, 37, 184, 20, 161],⟨areaIndex (2,8,9),true,(128913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[136, 149, 14, 38, 26, 86, 151],⟨areaIndex (4,7,8),true,(33011/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[95, 19, 35, 173, 207, 206, 204],⟨areaIndex (0,1,7),true,(127259/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127259/1000000)⟩, ⟨areaIndex (4,7,8),true,(33011/250000)⟩, ⟨areaIndex (2,8,9),true,(128913/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(611731/1000000)⟩, ⟨areaIndex (1,7,8),true,(135223/1000000)⟩, ⟨areaIndex (2,4,5),false,(679017/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(97353/250000)⟩, ⟨areaIndex (3,5,9),true,(456989/1000000)⟩, ⟨areaIndex (2,3,4),true,(320983/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(229467/500000)⟩, ⟨areaIndex (1,3,9),true,(184971/500000)⟩, ⟨areaIndex (1,2,3),true,(97353/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[96, 20, 36, 174, 11, 6],⟨areaIndex (1,2,7),true,(13151/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[97, 19, 168, 25, 7, 186],⟨areaIndex (1,5,8),true,(35101/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 21, 169, 171, 166, 155, 15],⟨areaIndex (7,8,9),true,(13247/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 36, 37, 170, 174, 91],⟨areaIndex (4,5,8),true,(23553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[139, 155, 6, 171, 12, 167, 165],⟨areaIndex (3,4,8),true,(9213/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[139, 158, 163, 167, 36, 206, 203],⟨areaIndex (0,2,7),true,(113423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[140, 159, 164, 168, 38, 177, 29],⟨areaIndex (2,5,7),true,(200429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[141, 160, 165, 169, 32, 177, 172],⟨areaIndex (2,6,7),true,(17679/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[142, 161, 166, 170, 32, 177, 10],⟨areaIndex (2,7,8),true,(142807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[143, 162, 167, 171, 27, 5, 160],⟨areaIndex (5,7,8),true,(54847/500000)⟩⟩,
   .regular ⟨.polynomial 37,[169, 0],⟨areaIndex (2,3,5),true,(88693/125000)⟩⟩, .regular ⟨.polynomial 38,[5, 206, 185],⟨areaIndex (0,2,3),true,(206423/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(206423/500000)⟩, ⟨areaIndex (2,3,5),true,(88693/125000)⟩, ⟨areaIndex (5,7,8),true,(54847/500000)⟩,
   ⟨areaIndex (2,7,8),true,(142807/1000000)⟩, ⟨areaIndex (2,6,7),true,(17679/100000)⟩, ⟨areaIndex (2,5,7),true,(200429/500000)⟩,
   ⟨areaIndex (0,2,7),true,(113423/500000)⟩, ⟨areaIndex (3,4,8),true,(9213/62500)⟩, ⟨areaIndex (4,5,8),true,(23553/250000)⟩,
   ⟨areaIndex (7,8,9),true,(13247/125000)⟩, ⟨areaIndex (1,5,8),true,(35101/250000)⟩, ⟨areaIndex (1,2,7),true,(13151/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[11, 196, 186],⟨areaIndex (1,2,3),true,(6194/15625)⟩⟩, .regular ⟨.polynomial 50,[27, 192, 8],⟨areaIndex (1,3,4),true,(353491/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[193, 18, 15],⟨areaIndex (1,4,7),true,(360267/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 31, 166],⟨areaIndex (1,5,9),true,(427089/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[190, 8, 176],⟨areaIndex (2,3,6),true,(36279/100000)⟩⟩, .regular ⟨.polynomial 43,[191, 8, 176],⟨areaIndex (2,3,8),true,(328807/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[185, 20, 169],⟨areaIndex (2,5,9),true,(314913/1000000)⟩⟩, .regular ⟨.polynomial 45,[178, 177, 16],⟨areaIndex (3,8,9),true,(36497/125000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 26, 194, 116],⟨areaIndex (1,2,7),true,(26891/125000)⟩⟩, .regular ⟨.polynomial 3,[206, 195, 205, 10, 164],⟨areaIndex (3,5,7),true,(88149/500000)⟩⟩,
   .regular ⟨.polynomial 52,[193, 12, 189, 110, 25],⟨areaIndex (4,5,8),true,(3779/40000)⟩⟩, .regular ⟨.polynomial 9,[174, 9, 3, 205, 30, 202, 162],⟨areaIndex (3,5,8),true,(22827/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(22827/125000)⟩, ⟨areaIndex (4,5,8),true,(3779/40000)⟩, ⟨areaIndex (3,5,7),true,(88149/500000)⟩,
   ⟨areaIndex (1,2,7),true,(26891/125000)⟩, ⟨areaIndex (3,8,9),true,(36497/125000)⟩, ⟨areaIndex (2,5,9),true,(314913/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328807/1000000)⟩, ⟨areaIndex (2,3,6),true,(36279/100000)⟩, ⟨areaIndex (1,5,9),true,(427089/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(360267/1000000)⟩, ⟨areaIndex (1,3,4),true,(353491/1000000)⟩, ⟨areaIndex (1,2,3),true,(6194/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[9, 196, 177, 11, 33, 198, 161],⟨areaIndex (1,7,9),true,(191003/1000000)⟩⟩, .regular ⟨.polynomial 12,[39, 6, 5, 31, 35, 192, 121],⟨areaIndex (1,8,9),true,(25319/125000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 179, 7, 188, 198, 114, 159],⟨areaIndex (2,4,7),true,(33809/250000)⟩⟩, .regular ⟨.polynomial 49,[234, 178, 221, 11, 110, 34, 171],⟨areaIndex (1,3,8),true,(115677/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[191, 192, 199, 186, 17, 181, 165],⟨areaIndex (5,7,9),true,(187811/1000000)⟩⟩, .regular ⟨.polynomial 20,[37, 180, 192, 31, 200, 9, 125],⟨areaIndex (4,8,9),true,(172563/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 214, 204],⟨areaIndex (1,2,3),true,(50141/125000)⟩⟩, .regular ⟨.polynomial 23,[215, 6, 189],⟨areaIndex (1,3,9),true,(377003/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[211, 6, 2],⟨areaIndex (1,4,9),true,(93623/200000)⟩⟩, .regular ⟨.polynomial 25,[207, 6, 195],⟨areaIndex (2,3,4),true,(80309/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 192, 5],⟨areaIndex (3,5,9),true,(457109/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(50141/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(50141/125000)⟩, ⟨areaIndex (3,5,9),true,(457109/1000000)⟩, ⟨areaIndex (2,3,4),true,(80309/250000)⟩,
   ⟨areaIndex (1,4,9),true,(93623/200000)⟩, ⟨areaIndex (1,3,9),true,(377003/1000000)⟩, ⟨areaIndex (1,2,3),true,(50141/125000)⟩,
   ⟨areaIndex (4,8,9),true,(172563/1000000)⟩, ⟨areaIndex (5,7,9),true,(187811/1000000)⟩, ⟨areaIndex (1,3,8),true,(115677/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(33809/250000)⟩, ⟨areaIndex (1,8,9),true,(25319/125000)⟩, ⟨areaIndex (1,7,9),true,(191003/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(169691/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[184, 32, 229, 231, 37, 221, 22],⟨areaIndex (1,7,8),true,(136393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[181, 212, 222, 17, 2, 134],⟨areaIndex (2,5,7),false,(610161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[128, 29, 1, 37, 226, 20, 203],⟨areaIndex (2,8,9),true,(129521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[178, 191, 14, 38, 25, 128, 193],⟨areaIndex (4,7,8),true,(13329/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[137, 19, 34, 215, 249, 248, 246],⟨areaIndex (0,1,7),true,(3987/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[138, 20, 35, 216, 11, 6],⟨areaIndex (1,2,7),true,(54603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[139, 19, 210, 25, 7, 228],⟨areaIndex (1,5,8),true,(71453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 21, 211, 213, 208, 197, 15],⟨areaIndex (7,8,9),true,(10599/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 35, 36, 212, 216, 133],⟨areaIndex (4,5,8),true,(94719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[181, 197, 6, 213, 12, 209, 207],⟨areaIndex (3,4,8),true,(147441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[181, 200, 205, 209, 35, 248, 245],⟨areaIndex (0,2,7),true,(113479/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(113479/500000)⟩, ⟨areaIndex (3,4,8),true,(147441/1000000)⟩, ⟨areaIndex (4,5,8),true,(94719/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(10599/100000)⟩, ⟨areaIndex (1,5,8),true,(71453/500000)⟩, ⟨areaIndex (1,2,7),true,(54603/250000)⟩,
   ⟨areaIndex (0,1,7),true,(3987/31250)⟩, ⟨areaIndex (4,7,8),true,(13329/100000)⟩, ⟨areaIndex (2,8,9),true,(129521/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(610161/1000000)⟩, ⟨areaIndex (1,7,8),true,(136393/1000000)⟩, ⟨areaIndex (2,4,5),false,(169691/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[182, 201, 206, 210, 37, 219, 29],⟨areaIndex (2,5,7),true,(50259/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[183, 202, 207, 211, 32, 219, 214],⟨areaIndex (2,6,7),true,(88541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[184, 203, 208, 212, 32, 219, 10],⟨areaIndex (2,7,8),true,(143237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[185, 204, 209, 213, 27, 5, 202],⟨areaIndex (5,7,8),true,(109849/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[211, 0],⟨areaIndex (2,3,5),true,(709699/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 248, 227],⟨areaIndex (0,2,3),true,(206479/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 238, 228],⟨areaIndex (1,2,3),true,(101103/250000)⟩⟩, .regular ⟨.polynomial 50,[27, 234, 8],⟨areaIndex (1,3,4),true,(178059/500000)⟩⟩,
   .regular ⟨.polynomial 40,[235, 18, 15],⟨areaIndex (1,4,7),true,(362683/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 31, 208],⟨areaIndex (1,5,9),true,(219229/500000)⟩⟩,
   .regular ⟨.polynomial 42,[232, 8, 218],⟨areaIndex (2,3,6),true,(181541/500000)⟩⟩, .regular ⟨.polynomial 43,[233, 8, 218],⟨areaIndex (2,3,8),true,(329237/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(329237/1000000)⟩, ⟨areaIndex (2,3,6),true,(181541/500000)⟩, ⟨areaIndex (1,5,9),true,(219229/500000)⟩,
   ⟨areaIndex (1,4,7),true,(362683/1000000)⟩, ⟨areaIndex (1,3,4),true,(178059/500000)⟩, ⟨areaIndex (1,2,3),true,(101103/250000)⟩,
   ⟨areaIndex (0,2,3),true,(206479/500000)⟩, ⟨areaIndex (2,3,5),true,(709699/1000000)⟩, ⟨areaIndex (5,7,8),true,(109849/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(143237/1000000)⟩, ⟨areaIndex (2,6,7),true,(88541/500000)⟩, ⟨areaIndex (2,5,7),true,(50259/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[227, 20, 211],⟨areaIndex (2,5,9),true,(315521/1000000)⟩⟩, .regular ⟨.polynomial 45,[220, 219, 16],⟨areaIndex (3,8,9),true,(29199/100000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 26, 236, 158],⟨areaIndex (1,2,7),true,(44081/200000)⟩⟩, .regular ⟨.polynomial 3,[248, 237, 247, 10, 206],⟨areaIndex (3,5,7),true,(176319/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[235, 12, 231, 152, 25],⟨areaIndex (4,5,8),true,(47409/500000)⟩⟩, .regular ⟨.polynomial 9,[216, 9, 3, 247, 30, 244, 204],⟨areaIndex (3,5,8),true,(91459/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 238, 219, 11, 33, 240, 203],⟨areaIndex (1,7,9),true,(97041/500000)⟩⟩, .regular ⟨.polynomial 12,[39, 6, 5, 31, 35, 234, 163],⟨areaIndex (1,8,9),true,(6501/31250)⟩⟩,
   .regular ⟨.polynomial 14,[15, 221, 7, 230, 240, 156, 201],⟨areaIndex (2,4,7),true,(135323/1000000)⟩⟩, .regular ⟨.polynomial 49,[276, 220, 263, 11, 152, 34, 213],⟨areaIndex (1,3,8),true,(29223/250000)⟩⟩,
   .regular ⟨.polynomial 19,[233, 234, 241, 228, 17, 223, 207],⟨areaIndex (5,7,9),true,(37567/200000)⟩⟩, .regular ⟨.polynomial 20,[37, 222, 234, 31, 242, 9, 167],⟨areaIndex (4,8,9),true,(86329/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(86329/500000)⟩, ⟨areaIndex (5,7,9),true,(37567/200000)⟩, ⟨areaIndex (1,3,8),true,(29223/250000)⟩,
   ⟨areaIndex (2,4,7),true,(135323/1000000)⟩, ⟨areaIndex (1,8,9),true,(6501/31250)⟩, ⟨areaIndex (1,7,9),true,(97041/500000)⟩,
   ⟨areaIndex (3,5,8),true,(91459/500000)⟩, ⟨areaIndex (4,5,8),true,(47409/500000)⟩, ⟨areaIndex (3,5,7),true,(176319/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(44081/200000)⟩, ⟨areaIndex (3,8,9),true,(29199/100000)⟩, ⟨areaIndex (2,5,9),true,(315521/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[9, 256, 246],⟨areaIndex (1,2,3),true,(81281/200000)⟩⟩, .regular ⟨.polynomial 23,[257, 6, 231],⟨areaIndex (1,3,9),true,(190041/500000)⟩⟩,
   .regular ⟨.polynomial 24,[253, 6, 2],⟨areaIndex (1,4,9),true,(47369/100000)⟩⟩, .regular ⟨.polynomial 25,[249, 6, 237],⟨areaIndex (2,3,4),true,(321323/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 234, 5],⟨areaIndex (3,5,9),true,(228577/500000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(81281/200000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(678677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[226, 32, 271, 273, 37, 263, 22],⟨areaIndex (1,7,8),true,(13679/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[223, 254, 264, 17, 2, 176],⟨areaIndex (2,5,7),false,(609453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[170, 29, 1, 37, 268, 20, 245],⟨areaIndex (2,8,9),true,(129727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[220, 233, 14, 38, 25, 170, 235],⟨areaIndex (4,7,8),true,(66953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[179, 19, 34, 257, 291, 290, 288],⟨areaIndex (0,1,7),true,(15961/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(15961/125000)⟩, ⟨areaIndex (4,7,8),true,(66953/500000)⟩, ⟨areaIndex (2,8,9),true,(129727/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(609453/1000000)⟩, ⟨areaIndex (1,7,8),true,(13679/100000)⟩, ⟨areaIndex (2,4,5),false,(678677/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(81281/200000)⟩, ⟨areaIndex (3,5,9),true,(228577/500000)⟩, ⟨areaIndex (2,3,4),true,(321323/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(47369/100000)⟩, ⟨areaIndex (1,3,9),true,(190041/500000)⟩, ⟨areaIndex (1,2,3),true,(81281/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[180, 20, 35, 258, 11, 6],⟨areaIndex (1,2,7),true,(221829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[181, 19, 252, 25, 7, 270],⟨areaIndex (1,5,8),true,(18013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 21, 253, 255, 250, 239, 15],⟨areaIndex (7,8,9),true,(21199/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 35, 36, 254, 258, 175],⟨areaIndex (4,5,8),true,(5933/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[223, 239, 6, 255, 12, 251, 249],⟨areaIndex (3,4,8),true,(36863/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[223, 242, 247, 251, 35, 290, 287],⟨areaIndex (0,2,7),true,(113489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[224, 243, 248, 252, 37, 261, 29],⟨areaIndex (2,5,7),true,(80497/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[225, 244, 249, 253, 32, 261, 256],⟨areaIndex (2,6,7),true,(11071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[226, 245, 250, 254, 32, 261, 10],⟨areaIndex (2,7,8),true,(28671/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[227, 246, 251, 255, 27, 5, 244],⟨areaIndex (5,7,8),true,(109943/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[253, 0],⟨areaIndex (2,3,5),true,(709793/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 290, 269],⟨areaIndex (0,2,3),true,(206489/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(206489/500000)⟩, ⟨areaIndex (2,3,5),true,(709793/1000000)⟩, ⟨areaIndex (5,7,8),true,(109943/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28671/200000)⟩, ⟨areaIndex (2,6,7),true,(11071/62500)⟩, ⟨areaIndex (2,5,7),true,(80497/200000)⟩,
   ⟨areaIndex (0,2,7),true,(113489/500000)⟩, ⟨areaIndex (3,4,8),true,(36863/250000)⟩, ⟨areaIndex (4,5,8),true,(5933/62500)⟩,
   ⟨areaIndex (7,8,9),true,(21199/200000)⟩, ⟨areaIndex (1,5,8),true,(18013/125000)⟩, ⟨areaIndex (1,2,7),true,(221829/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[11, 280, 270],⟨areaIndex (1,2,3),true,(407829/1000000)⟩⟩, .regular ⟨.polynomial 50,[27, 276, 8],⟨areaIndex (1,3,4),true,(11167/31250)⟩⟩,
   .regular ⟨.polynomial 40,[277, 18, 15],⟨areaIndex (1,4,7),true,(22731/62500)⟩⟩, .regular ⟨.polynomial 51,[13, 31, 250],⟨areaIndex (1,5,9),true,(27821/62500)⟩⟩,
   .regular ⟨.polynomial 42,[274, 8, 260],⟨areaIndex (2,3,6),true,(5674/15625)⟩⟩, .regular ⟨.polynomial 43,[275, 8, 260],⟨areaIndex (2,3,8),true,(65871/200000)⟩⟩,
   .regular ⟨.polynomial 44,[269, 20, 253],⟨areaIndex (2,5,9),true,(315727/1000000)⟩⟩, .regular ⟨.polynomial 45,[262, 261, 16],⟨areaIndex (3,8,9),true,(58399/200000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 26, 278, 200],⟨areaIndex (1,2,7),true,(111323/500000)⟩⟩, .regular ⟨.polynomial 3,[290, 279, 289, 10, 248],⟨areaIndex (3,5,7),true,(44083/250000)⟩⟩,
   .regular ⟨.polynomial 52,[277, 12, 273, 194, 25],⟨areaIndex (4,5,8),true,(94989/1000000)⟩⟩, .regular ⟨.polynomial 9,[258, 9, 3, 289, 30, 286, 246],⟨areaIndex (3,5,8),true,(183057/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(183057/1000000)⟩, ⟨areaIndex (4,5,8),true,(94989/1000000)⟩, ⟨areaIndex (3,5,7),true,(44083/250000)⟩,
   ⟨areaIndex (1,2,7),true,(111323/500000)⟩, ⟨areaIndex (3,8,9),true,(58399/200000)⟩, ⟨areaIndex (2,5,9),true,(315727/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(65871/200000)⟩, ⟨areaIndex (2,3,6),true,(5674/15625)⟩, ⟨areaIndex (1,5,9),true,(27821/62500)⟩,
   ⟨areaIndex (1,4,7),true,(22731/62500)⟩, ⟨areaIndex (1,3,4),true,(11167/31250)⟩, ⟨areaIndex (1,2,3),true,(407829/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[9, 280, 261, 11, 33, 282, 245],⟨areaIndex (1,7,9),true,(97827/500000)⟩⟩, .regular ⟨.polynomial 12,[39, 6, 5, 31, 35, 276, 205],⟨areaIndex (1,8,9),true,(105249/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 263, 7, 272, 282, 198, 243],⟨areaIndex (2,4,7),true,(67679/500000)⟩⟩, .regular ⟨.polynomial 49,[318, 262, 305, 11, 194, 34, 255],⟨areaIndex (1,3,8),true,(117603/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[275, 276, 283, 270, 17, 265, 249],⟨areaIndex (5,7,9),true,(3757/20000)⟩⟩, .regular ⟨.polynomial 20,[37, 264, 276, 31, 284, 9, 209],⟨areaIndex (4,8,9),true,(17269/100000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 298, 288],⟨areaIndex (1,2,3),true,(204323/500000)⟩⟩, .regular ⟨.polynomial 53,[3, 294, 26],⟨areaIndex (1,3,4),true,(71611/200000)⟩⟩,
   .regular ⟨.polynomial 23,[300, 7, 274],⟨areaIndex (1,3,9),true,(190827/500000)⟩⟩, .regular ⟨.polynomial 24,[296, 7, 3],⟨areaIndex (1,4,9),true,(119047/250000)⟩⟩,
   .regular ⟨.polynomial 25,[292, 7, 280],⟨areaIndex (2,3,4),true,(160679/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 277, 6],⟨areaIndex (3,5,9),true,(228591/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(228591/500000)⟩, ⟨areaIndex (2,3,4),true,(160679/500000)⟩, ⟨areaIndex (1,4,9),true,(119047/250000)⟩,
   ⟨areaIndex (1,3,9),true,(190827/500000)⟩, ⟨areaIndex (1,3,4),true,(71611/200000)⟩, ⟨areaIndex (1,2,3),true,(204323/500000)⟩,
   ⟨areaIndex (4,8,9),true,(17269/100000)⟩, ⟨areaIndex (5,7,9),true,(3757/20000)⟩, ⟨areaIndex (1,3,8),true,(117603/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(67679/500000)⟩, ⟨areaIndex (1,8,9),true,(105249/500000)⟩, ⟨areaIndex (1,7,9),true,(97827/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(204323/500000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(339321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[269, 33, 314, 316, 38, 306, 23],⟨areaIndex (1,7,8),true,(2739/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[266, 297, 307, 18, 2, 219],⟨areaIndex (2,5,7),false,(609153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[213, 30, 1, 38, 311, 21, 288],⟨areaIndex (2,8,9),true,(32451/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[263, 276, 15, 39, 9, 288, 286],⟨areaIndex (3,4,8),true,(14747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[264, 277, 16, 40, 27, 214, 279],⟨areaIndex (4,7,8),true,(4193/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[223, 21, 36, 301, 335, 334, 332],⟨areaIndex (0,1,7),true,(31931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[224, 22, 37, 302, 13, 7],⟨areaIndex (1,2,7),true,(223239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[225, 21, 296, 27, 8, 314],⟨areaIndex (1,5,8),true,(72309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 297, 299, 294, 283, 17],⟨areaIndex (7,8,9),true,(52999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 37, 38, 298, 302, 219],⟨areaIndex (4,5,8),true,(23759/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(23759/250000)⟩, ⟨areaIndex (7,8,9),true,(52999/500000)⟩, ⟨areaIndex (1,5,8),true,(72309/500000)⟩,
   ⟨areaIndex (1,2,7),true,(223239/1000000)⟩, ⟨areaIndex (0,1,7),true,(31931/250000)⟩, ⟨areaIndex (4,7,8),true,(4193/31250)⟩,
   ⟨areaIndex (3,4,8),true,(14747/100000)⟩, ⟨areaIndex (2,8,9),true,(32451/250000)⟩, ⟨areaIndex (2,5,7),false,(609153/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2739/20000)⟩, ⟨areaIndex (2,4,5),false,(339321/500000)⟩, ⟨areaIndex (1,2,5),true,(204323/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[266, 285, 290, 294, 36, 333, 330],⟨areaIndex (0,2,7),true,(113491/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[267, 286, 291, 295, 38, 304, 30],⟨areaIndex (2,5,7),true,(50329/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[268, 287, 292, 296, 33, 304, 299],⟨areaIndex (2,6,7),true,(88573/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[269, 288, 293, 297, 33, 304, 10],⟨areaIndex (2,7,8),true,(143391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[270, 289, 294, 298, 28, 4, 287],⟨areaIndex (5,7,8),true,(27497/250000)⟩⟩, .regular ⟨.polynomial 37,[296, 0],⟨areaIndex (2,3,5),true,(354919/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 333, 312],⟨areaIndex (0,2,3),true,(206491/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 323, 313],⟨areaIndex (1,2,3),true,(409239/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 319, 14],⟨areaIndex (1,3,4),true,(358073/1000000)⟩⟩, .regular ⟨.polynomial 40,[320, 18, 14],⟨areaIndex (1,4,7),true,(182063/500000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 32, 293],⟨areaIndex (1,5,9),true,(112029/250000)⟩⟩, .regular ⟨.polynomial 42,[317, 8, 303],⟨areaIndex (2,3,6),true,(181573/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(181573/500000)⟩, ⟨areaIndex (1,5,9),true,(112029/250000)⟩, ⟨areaIndex (1,4,7),true,(182063/500000)⟩,
   ⟨areaIndex (1,3,4),true,(358073/1000000)⟩, ⟨areaIndex (1,2,3),true,(409239/1000000)⟩, ⟨areaIndex (0,2,3),true,(206491/500000)⟩,
   ⟨areaIndex (2,3,5),true,(354919/500000)⟩, ⟨areaIndex (5,7,8),true,(27497/250000)⟩, ⟨areaIndex (2,7,8),true,(143391/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(88573/500000)⟩, ⟨areaIndex (2,5,7),true,(50329/125000)⟩, ⟨areaIndex (0,2,7),true,(113491/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[318, 8, 303],⟨areaIndex (2,3,8),true,(329391/1000000)⟩⟩, .regular ⟨.polynomial 44,[312, 20, 296],⟨areaIndex (2,5,9),true,(78951/250000)⟩⟩,
   .regular ⟨.polynomial 45,[305, 304, 15],⟨areaIndex (3,8,9),true,(145999/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 13, 26, 321, 243],⟨areaIndex (1,2,7),true,(13973/62500)⟩⟩,
   .regular ⟨.polynomial 3,[333, 322, 332, 10, 291],⟨areaIndex (3,5,7),true,(88169/500000)⟩⟩, .regular ⟨.polynomial 52,[320, 12, 316, 237, 25],⟨areaIndex (4,5,8),true,(19013/200000)⟩⟩,
   .regular ⟨.polynomial 9,[301, 9, 3, 332, 30, 329, 289],⟨areaIndex (3,5,8),true,(9157/50000)⟩⟩, .regular ⟨.polynomial 48,[9, 323, 304, 11, 33, 325, 288],⟨areaIndex (1,7,9),true,(39267/200000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 6, 5, 31, 35, 319, 248],⟨areaIndex (1,8,9),true,(211639/1000000)⟩⟩, .regular ⟨.polynomial 14,[15, 306, 7, 315, 325, 241, 286],⟨areaIndex (2,4,7),true,(33843/250000)⟩⟩,
   .regular ⟨.polynomial 49,[361, 305, 348, 11, 237, 34, 298],⟨areaIndex (1,3,8),true,(117921/1000000)⟩⟩, .regular ⟨.polynomial 19,[318, 319, 326, 313, 17, 308, 292],⟨areaIndex (5,7,9),true,(187857/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(187857/1000000)⟩, ⟨areaIndex (1,3,8),true,(117921/1000000)⟩, ⟨areaIndex (2,4,7),true,(33843/250000)⟩,
   ⟨areaIndex (1,8,9),true,(211639/1000000)⟩, ⟨areaIndex (1,7,9),true,(39267/200000)⟩, ⟨areaIndex (3,5,8),true,(9157/50000)⟩,
   ⟨areaIndex (4,5,8),true,(19013/200000)⟩, ⟨areaIndex (3,5,7),true,(88169/500000)⟩, ⟨areaIndex (1,2,7),true,(13973/62500)⟩,
   ⟨areaIndex (3,8,9),true,(145999/500000)⟩, ⟨areaIndex (2,5,9),true,(78951/250000)⟩, ⟨areaIndex (2,3,8),true,(329391/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[37, 307, 319, 31, 327, 9, 252],⟨areaIndex (4,8,9),true,(172703/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 341, 331],⟨areaIndex (1,2,3),true,(12799/31250)⟩⟩,
   .regular ⟨.polynomial 53,[3, 337, 32],⟨areaIndex (1,3,4),true,(358391/1000000)⟩⟩, .regular ⟨.polynomial 23,[343, 7, 317],⟨areaIndex (1,3,9),true,(76467/200000)⟩⟩,
   .regular ⟨.polynomial 24,[339, 7, 3],⟨areaIndex (1,4,9),true,(238671/500000)⟩⟩, .regular ⟨.polynomial 25,[335, 7, 323],⟨areaIndex (2,3,4),true,(80343/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 320, 6],⟨areaIndex (3,5,9),true,(91439/200000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(12799/31250)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(169657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[312, 39, 357, 359, 37, 349, 23],⟨areaIndex (1,7,8),true,(17127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[309, 340, 350, 18, 2, 262],⟨areaIndex (2,5,7),false,(60903/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[256, 30, 1, 37, 354, 21, 331],⟨areaIndex (2,8,9),true,(25967/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(25967/200000)⟩, ⟨areaIndex (2,5,7),false,(60903/100000)⟩, ⟨areaIndex (1,7,8),true,(17127/125000)⟩,
   ⟨areaIndex (2,4,5),false,(169657/250000)⟩, ⟨areaIndex (1,2,5),true,(12799/31250)⟩, ⟨areaIndex (3,5,9),true,(91439/200000)⟩,
   ⟨areaIndex (2,3,4),true,(80343/250000)⟩, ⟨areaIndex (1,4,9),true,(238671/500000)⟩, ⟨areaIndex (1,3,9),true,(76467/200000)⟩,
   ⟨areaIndex (1,3,4),true,(358391/1000000)⟩, ⟨areaIndex (1,2,3),true,(12799/31250)⟩, ⟨areaIndex (4,8,9),true,(172703/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[306, 319, 15, 38, 9, 331, 329],⟨areaIndex (3,4,8),true,(36901/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[307, 320, 16, 39, 27, 257, 322],⟨areaIndex (4,7,8),true,(134297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[266, 21, 36, 344, 378, 377, 375],⟨areaIndex (0,1,7),true,(127737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[267, 22, 37, 345, 13, 7],⟨areaIndex (1,2,7),true,(223809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[268, 21, 339, 27, 8, 357],⟨areaIndex (1,5,8),true,(72421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 340, 342, 337, 326, 17],⟨areaIndex (7,8,9),true,(105999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 37, 38, 341, 345, 262],⟨areaIndex (4,5,8),true,(23771/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[309, 328, 333, 337, 36, 376, 373],⟨areaIndex (0,2,7),true,(226983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[310, 329, 334, 338, 38, 347, 30],⟨areaIndex (2,5,7),true,(402689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[311, 330, 335, 339, 33, 347, 342],⟨areaIndex (2,6,7),true,(44287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[312, 331, 336, 340, 33, 347, 10],⟨areaIndex (2,7,8),true,(143403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[313, 332, 337, 341, 28, 4, 330],⟨areaIndex (5,7,8),true,(110013/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(110013/1000000)⟩, ⟨areaIndex (2,7,8),true,(143403/1000000)⟩, ⟨areaIndex (2,6,7),true,(44287/250000)⟩,
   ⟨areaIndex (2,5,7),true,(402689/1000000)⟩, ⟨areaIndex (0,2,7),true,(226983/1000000)⟩, ⟨areaIndex (4,5,8),true,(23771/250000)⟩,
   ⟨areaIndex (7,8,9),true,(105999/1000000)⟩, ⟨areaIndex (1,5,8),true,(72421/500000)⟩, ⟨areaIndex (1,2,7),true,(223809/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127737/1000000)⟩, ⟨areaIndex (4,7,8),true,(134297/1000000)⟩, ⟨areaIndex (3,4,8),true,(36901/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[339, 0],⟨areaIndex (2,3,5),true,(709863/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 376, 355],⟨areaIndex (0,2,3),true,(412983/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 366, 356],⟨areaIndex (1,2,3),true,(409809/1000000)⟩⟩, .regular ⟨.polynomial 50,[28, 362, 14],⟨areaIndex (1,3,4),true,(14341/40000)⟩⟩,
   .regular ⟨.polynomial 40,[363, 18, 14],⟨areaIndex (1,4,7),true,(364313/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 32, 336],⟨areaIndex (1,5,9),true,(449481/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[360, 8, 346],⟨areaIndex (2,3,6),true,(90787/250000)⟩⟩, .regular ⟨.polynomial 43,[361, 8, 346],⟨areaIndex (2,3,8),true,(329403/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[355, 20, 339],⟨areaIndex (2,5,9),true,(63167/200000)⟩⟩, .regular ⟨.polynomial 45,[348, 347, 15],⟨areaIndex (3,8,9),true,(291999/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 26, 364, 286],⟨areaIndex (1,2,7),true,(111971/500000)⟩⟩, .regular ⟨.polynomial 3,[376, 365, 375, 10, 334],⟨areaIndex (3,5,7),true,(176341/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(176341/1000000)⟩, ⟨areaIndex (1,2,7),true,(111971/500000)⟩, ⟨areaIndex (3,8,9),true,(291999/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(63167/200000)⟩, ⟨areaIndex (2,3,8),true,(329403/1000000)⟩, ⟨areaIndex (2,3,6),true,(90787/250000)⟩,
   ⟨areaIndex (1,5,9),true,(449481/1000000)⟩, ⟨areaIndex (1,4,7),true,(364313/1000000)⟩, ⟨areaIndex (1,3,4),true,(14341/40000)⟩,
   ⟨areaIndex (1,2,3),true,(409809/1000000)⟩, ⟨areaIndex (0,2,3),true,(412983/1000000)⟩, ⟨areaIndex (2,3,5),true,(709863/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 9,[343, 8, 2, 374, 29, 371, 331],⟨areaIndex (3,5,8),true,(183191/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 365, 346, 10, 32, 367, 330],⟨areaIndex (1,7,9),true,(49159/250000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 5, 4, 30, 34, 361, 290],⟨areaIndex (1,8,9),true,(212121/1000000)⟩⟩, .regular ⟨.polynomial 49,[402, 346, 389, 9, 278, 32, 339],⟨areaIndex (1,3,8),true,(118067/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[359, 360, 367, 354, 15, 349, 333],⟨areaIndex (5,7,9),true,(187861/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 381, 371],⟨areaIndex (1,2,3),true,(204971/500000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 377, 29],⟨areaIndex (1,3,4),true,(358671/1000000)⟩⟩, .regular ⟨.polynomial 23,[383, 5, 357],⟨areaIndex (1,3,9),true,(95659/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 358, 3],⟨areaIndex (3,5,9),true,(228601/500000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (1,2,5),true,(204971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[349, 33, 394, 396, 31, 386, 17],⟨areaIndex (1,7,8),true,(137051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[346, 377, 387, 12, 1, 299],⟨areaIndex (2,5,7),false,(608979/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(608979/1000000)⟩, ⟨areaIndex (1,7,8),true,(137051/1000000)⟩, ⟨areaIndex (1,2,5),true,(204971/500000)⟩,
   ⟨areaIndex (3,5,9),true,(228601/500000)⟩, ⟨areaIndex (1,3,9),true,(95659/250000)⟩, ⟨areaIndex (1,3,4),true,(358671/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(204971/500000)⟩, ⟨areaIndex (5,7,9),true,(187861/1000000)⟩, ⟨areaIndex (1,3,8),true,(118067/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(212121/1000000)⟩, ⟨areaIndex (1,7,9),true,(49159/250000)⟩, ⟨areaIndex (3,5,8),true,(183191/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[293, 24, 1, 31, 391, 15, 368],⟨areaIndex (2,8,9),true,(129849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[343, 356, 10, 32, 6, 368, 366],⟨areaIndex (3,4,8),true,(36919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[302, 13, 373, 18, 4, 391],⟨areaIndex (1,5,8),true,(7247/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 27, 28, 374, 378, 295],⟨areaIndex (4,5,8),true,(23777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[342, 361, 366, 370, 15, 0, 359],⟨areaIndex (5,7,8),true,(55013/500000)⟩⟩, .regular ⟨.polynomial 37,[368, 0],⟨areaIndex (2,3,5),true,(177469/250000)⟩⟩,
   .regular ⟨.polynomial 54,[404, 402, 4],⟨areaIndex (0,3,4),true,(83419/250000)⟩⟩, .regular ⟨.polynomial 51,[4, 16, 362],⟨areaIndex (1,5,9),true,(450061/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[379, 7, 363],⟨areaIndex (2,5,9),true,(315849/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 0, 23, 11, 13, 380, 309],⟨areaIndex (1,8,9),true,(8493/40000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 367, 1, 376, 386, 302, 347],⟨areaIndex (2,4,7),true,(135381/1000000)⟩⟩, .regular ⟨.polynomial 49,[422, 366, 409, 3, 298, 14, 359],⟨areaIndex (1,3,8),true,(118129/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(118129/1000000)⟩, ⟨areaIndex (2,4,7),true,(135381/1000000)⟩, ⟨areaIndex (1,8,9),true,(8493/40000)⟩,
   ⟨areaIndex (2,5,9),true,(315849/1000000)⟩, ⟨areaIndex (1,5,9),true,(450061/1000000)⟩, ⟨areaIndex (0,3,4),true,(83419/250000)⟩,
   ⟨areaIndex (2,3,5),true,(177469/250000)⟩, ⟨areaIndex (5,7,8),true,(55013/500000)⟩, ⟨areaIndex (4,5,8),true,(23777/250000)⟩,
   ⟨areaIndex (1,5,8),true,(7247/50000)⟩, ⟨areaIndex (3,4,8),true,(36919/250000)⟩, ⟨areaIndex (2,8,9),true,(129849/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 53,[0, 395, 10],⟨areaIndex (1,3,4),true,(71761/200000)⟩⟩, .regular ⟨.polynomial 25,[391, 2, 379],⟨areaIndex (2,3,4),true,(321381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[366, 386, 409, 417, 7, 0, 381],⟨areaIndex (3,4,6),true,(7461/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[357, 370, 5, 12, 2, 382, 380],⟨areaIndex (3,4,8),true,(147709/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[414, 412, 0],⟨areaIndex (0,3,4),true,(333709/1000000)⟩⟩, .regular ⟨.polynomial 17,[39, 374, 0, 385, 422, 379, 358],⟨areaIndex (0,7,9),true,(195777/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 386, 392, 380, 35, 375, 359],⟨areaIndex (6,7,9),true,(124343/1000000)⟩⟩, .regular ⟨.polynomial 56,[383, 381, 0],⟨areaIndex (3,6,9),true,(310343/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(310343/1000000)⟩, ⟨areaIndex (6,7,9),true,(124343/1000000)⟩, ⟨areaIndex (0,7,9),true,(195777/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(333709/1000000)⟩, ⟨areaIndex (3,4,8),true,(147709/1000000)⟩, ⟨areaIndex (3,4,6),true,(7461/50000)⟩,
   ⟨areaIndex (2,3,4),true,(321381/1000000)⟩, ⟨areaIndex (1,3,4),true,(71761/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(195777/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(90787/250000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(310343/1000000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlStage0
