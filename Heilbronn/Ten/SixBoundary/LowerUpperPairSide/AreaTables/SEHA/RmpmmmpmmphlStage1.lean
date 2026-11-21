module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(5677/16000)), ((21139/200000),(201211/500000)), ((557907/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(678767/1000000)), ((614811/1000000),(1)), ((21133/200000),(523493/1000000)), ((154179/1000000),(774649/1000000)), ((9622/15625),(881851/1000000)), ((7891/25000),(683183/1000000)), ((150967/500000),(308079/500000)), ((179831/500000),(748769/1000000)), ((359433/500000),(1)), ((119863/1000000),(475941/1000000))]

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
   Bracket.fact (2,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (0,2,6) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (1,4,6) true, Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(274736788521/500000000000)⟩, ⟨areaIndex (3,5,9),false,(406641231/500000000)⟩, ⟨areaIndex (3,4,9),false,(100826093913/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(707623815487/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(948114649/1000000000)⟩, ⟨areaIndex (2,3,4),false,(73985733/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(188921916799/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,3),false,(2693146559/3200000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(41165358509/200000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(24886292167/200000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(14109132283/50000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩, ⟨areaIndex (1,3,4),true,(69386617/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(249654503/500000000)⟩,
   ⟨areaIndex (0,2,3),true,(195558133793/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(94505244319/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (14109132283/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (244515923/400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (94505244319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation13 : Relation := .six 4 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 9 1 2 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 2 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 1 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 8 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,9)]), ((-93/125),[])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,4,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 3 1 4 7 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 5 9 0 1 3 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,5,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[66, 38, 58, 50, 16],⟨areaIndex (1,2,5),true,(169179/1000000)⟩⟩, .regular ⟨.polynomial 1,[40, 32, 36, 35, 5],⟨areaIndex (2,4,9),true,(193/1600)⟩⟩,
   .regular ⟨.polynomial 2,[67, 26, 55, 46, 15],⟨areaIndex (1,3,8),true,(93663/1000000)⟩⟩, .regular ⟨.polynomial 3,[49, 40, 48, 41, 14],⟨areaIndex (3,5,7),true,(43729/250000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 31, 39, 33, 9],⟨areaIndex (3,5,9),true,(170873/500000)⟩⟩, .regular ⟨.polynomial 5,[43, 23, 37, 0, 8],⟨areaIndex (3,5,8),true,(136123/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 59, 39, 71, 47, 66, 21],⟨areaIndex (1,2,8),true,(1774/15625)⟩⟩, .regular ⟨.polynomial 7,[39, 59, 25, 67, 38, 60, 21],⟨areaIndex (2,8,9),true,(1567/15625)⟩⟩,
   .regular ⟨.polynomial 8,[63, 49, 2, 72, 61, 51, 17],⟨areaIndex (0,5,8),true,(6183/62500)⟩⟩, .regular ⟨.polynomial 9,[27, 56, 33, 52, 4, 50, 16],⟨areaIndex (3,5,8),true,(83019/500000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 45, 30, 48, 31, 47, 15],⟨areaIndex (5,7,9),true,(20117/125000)⟩⟩, .regular ⟨.polynomial 11,[64, 42, 35, 69, 63, 43, 15],⟨areaIndex (0,8,9),true,(68417/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(68417/500000)⟩, ⟨areaIndex (5,7,9),true,(20117/125000)⟩, ⟨areaIndex (3,5,8),true,(83019/500000)⟩,
   ⟨areaIndex (0,5,8),true,(6183/62500)⟩, ⟨areaIndex (2,8,9),true,(1567/15625)⟩, ⟨areaIndex (1,2,8),true,(1774/15625)⟩,
   ⟨areaIndex (3,5,8),true,(136123/1000000)⟩, ⟨areaIndex (3,5,9),true,(170873/500000)⟩, ⟨areaIndex (3,5,7),true,(43729/250000)⟩,
   ⟨areaIndex (1,3,8),true,(93663/1000000)⟩, ⟨areaIndex (2,4,9),true,(193/1600)⟩, ⟨areaIndex (1,2,5),true,(169179/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 43, 36, 11, 56, 44, 16],⟨areaIndex (1,8,9),true,(13089/125000)⟩⟩, .regular ⟨.polynomial 13,[51, 33, 44, 41, 48, 36, 14],⟨areaIndex (2,4,7),true,(31373/250000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 34, 51, 54, 59, 12, 16],⟨areaIndex (1,2,7),true,(12519/100000)⟩⟩, .regular ⟨.polynomial 15,[52, 33, 41, 46, 51, 4, 16],⟨areaIndex (2,7,8),true,(24437/250000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 36, 72, 46, 75, 41, 21],⟨areaIndex (0,7,9),true,(36749/200000)⟩⟩, .regular ⟨.polynomial 17,[67, 37, 64, 47, 66, 42, 22],⟨areaIndex (1,7,9),true,(142187/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 48, 52, 43, 56, 38, 23],⟨areaIndex (5,7,9),true,(23171/125000)⟩⟩, .regular ⟨.polynomial 19,[58, 37, 48, 11, 53, 43, 23],⟨areaIndex (4,8,9),true,(152779/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 65, 57],⟨areaIndex (1,2,3),true,(31119/100000)⟩⟩, .regular ⟨.polynomial 21,[14, 62, 54],⟨areaIndex (1,2,4),true,(18721/62500)⟩⟩,
   .regular ⟨.polynomial 22,[67, 4, 47],⟨areaIndex (1,3,9),true,(328187/1000000)⟩⟩, .regular ⟨.polynomial 23,[64, 10, 3],⟨areaIndex (1,4,9),true,(350491/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(350491/1000000)⟩, ⟨areaIndex (1,3,9),true,(328187/1000000)⟩, ⟨areaIndex (1,2,4),true,(18721/62500)⟩,
   ⟨areaIndex (1,2,3),true,(31119/100000)⟩, ⟨areaIndex (4,8,9),true,(152779/1000000)⟩, ⟨areaIndex (5,7,9),true,(23171/125000)⟩,
   ⟨areaIndex (1,7,9),true,(142187/1000000)⟩, ⟨areaIndex (0,7,9),true,(36749/200000)⟩, ⟨areaIndex (2,7,8),true,(24437/250000)⟩,
   ⟨areaIndex (1,2,7),true,(12519/100000)⟩, ⟨areaIndex (2,4,7),true,(31373/250000)⟩, ⟨areaIndex (1,8,9),true,(13089/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[61, 10, 52],⟨areaIndex (2,3,4),true,(77873/250000)⟩⟩, .regular ⟨.polynomial 25,[62, 9, 51],⟨areaIndex (2,3,8),true,(70937/250000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 10, 45],⟨areaIndex (2,5,7),true,(70937/250000)⟩⟩, .regular ⟨.polynomial 27,[59, 19, 45],⟨areaIndex (2,5,9),true,(17893/62500)⟩⟩,
   .regular ⟨.polynomial 28,[24, 53, 9],⟨areaIndex (3,5,9),true,(113321/250000)⟩⟩, .regular ⟨.polynomial 29,[46],⟨areaIndex (1,5,7),true,(389813/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[47],⟨areaIndex (1,5,9),true,(389813/1000000)⟩⟩, .support 31 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [58, 31] ⟨areaIndex (3,4,8),true,(129143/1000000)⟩,
   .regular ⟨.polynomial 32,[11],⟨areaIndex (1,2,5),true,(31119/100000)⟩⟩, .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (2,4,5),false,(172127/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[50, 3, 86, 88, 96, 12, 11],⟨areaIndex (1,8,9),true,(159483/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(159483/1000000)⟩, ⟨areaIndex (2,4,5),false,(172127/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(31119/100000)⟩, ⟨areaIndex (3,4,8),true,(129143/1000000)⟩, ⟨areaIndex (1,5,9),true,(389813/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(389813/1000000)⟩, ⟨areaIndex (3,5,9),true,(113321/250000)⟩, ⟨areaIndex (2,5,9),true,(17893/62500)⟩,
   ⟨areaIndex (2,5,7),true,(70937/250000)⟩, ⟨areaIndex (2,3,8),true,(70937/250000)⟩, ⟨areaIndex (2,3,4),true,(77873/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[50, 26, 27, 89, 101, 82],⟨areaIndex (1,3,8),true,(48449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[51, 27, 28, 90, 99, 82, 7],⟨areaIndex (1,7,8),true,(62323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[51, 63, 21, 92, 104, 17, 86],⟨areaIndex (1,2,7),true,(143933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[51, 57, 27, 30, 95, 68, 66],⟨areaIndex (3,4,8),true,(3339/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[51, 77, 85, 1, 50, 48],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[52, 78, 86, 2, 84, 75, 70],⟨areaIndex (4,5,7),true,(3963/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[51, 2, 83, 5, 88, 85],⟨areaIndex (1,5,8),true,(116881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 62, 5, 0, 91, 15, 73],⟨areaIndex (2,8,9),true,(12207/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[50, 62, 8, 1, 86, 2, 64],⟨areaIndex (4,7,8),true,(61187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 41, 18, 82, 111, 110, 108],⟨areaIndex (0,1,7),true,(2937/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 36, 78, 20, 112, 111, 109],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 69, 79, 80, 77, 67, 28],⟨areaIndex (7,8,9),true,(26369/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(26369/250000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(2937/25000)⟩,
   ⟨areaIndex (4,7,8),true,(61187/500000)⟩, ⟨areaIndex (2,8,9),true,(12207/100000)⟩, ⟨areaIndex (1,5,8),true,(116881/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3963/25000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (3,4,8),true,(3339/25000)⟩,
   ⟨areaIndex (1,2,7),true,(143933/1000000)⟩, ⟨areaIndex (1,7,8),true,(62323/500000)⟩, ⟨areaIndex (1,3,8),true,(48449/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[51, 66, 4, 80, 23, 77, 75],⟨areaIndex (3,4,8),true,(1827/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[51, 69, 74, 77, 109, 108, 106],⟨areaIndex (0,2,7),true,(222949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[52, 70, 75, 78, 29, 28, 98],⟨areaIndex (1,2,7),true,(171351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[53, 71, 76, 79, 89, 85, 23],⟨areaIndex (2,5,7),true,(381141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[54, 72, 77, 80, 26, 85, 8],⟨areaIndex (2,7,8),true,(133551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 73, 78, 81, 43, 75, 71],⟨areaIndex (5,7,8),true,(106473/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 0],⟨areaIndex (2,3,5),true,(706323/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 109, 92],⟨areaIndex (0,2,3),true,(408949/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 101, 93],⟨areaIndex (1,2,3),true,(357351/1000000)⟩⟩, .regular ⟨.polynomial 38,[98, 19, 12],⟨areaIndex (1,4,7),true,(17001/50000)⟩⟩,
   .regular ⟨.polynomial 39,[99, 22, 38],⟨areaIndex (1,4,9),true,(202631/500000)⟩⟩, .regular ⟨.polynomial 40,[96, 6, 85],⟨areaIndex (2,3,8),true,(319551/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(319551/1000000)⟩, ⟨areaIndex (1,4,9),true,(202631/500000)⟩, ⟨areaIndex (1,4,7),true,(17001/50000)⟩,
   ⟨areaIndex (1,2,3),true,(357351/1000000)⟩, ⟨areaIndex (0,2,3),true,(408949/1000000)⟩, ⟨areaIndex (2,3,5),true,(706323/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(106473/1000000)⟩, ⟨areaIndex (2,7,8),true,(133551/1000000)⟩, ⟨areaIndex (2,5,7),true,(381141/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(171351/1000000)⟩, ⟨areaIndex (0,2,7),true,(222949/1000000)⟩, ⟨areaIndex (3,4,8),true,(1827/12500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[92, 16, 78],⟨areaIndex (2,5,9),true,(30807/100000)⟩⟩, .regular ⟨.polynomial 42,[87, 86, 13],⟨areaIndex (3,8,9),true,(72869/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 10, 29, 99, 28],⟨areaIndex (1,2,7),true,(91037/500000)⟩⟩, .regular ⟨.polynomial 44,[128, 3, 116, 6, 79],⟨areaIndex (1,3,8),true,(10451/100000)⟩⟩,
   .regular ⟨.polynomial 3,[110, 101, 109, 9, 75],⟨areaIndex (3,5,7),true,(176567/1000000)⟩⟩, .regular ⟨.polynomial 9,[83, 112, 3, 108, 36, 106, 72],⟨areaIndex (3,5,8),true,(36439/200000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 101, 86, 9, 7, 103, 71],⟨areaIndex (1,7,9),true,(173251/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 5, 34, 44, 99, 33],⟨areaIndex (1,8,9),true,(169153/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 88, 7, 96, 103, 26, 69],⟨areaIndex (2,4,7),true,(33531/250000)⟩⟩, .regular ⟨.polynomial 46,[134, 87, 122, 38, 22, 40, 81],⟨areaIndex (1,3,8),true,(111313/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[99, 100, 104, 95, 15, 90, 75],⟨areaIndex (5,7,9),true,(37461/200000)⟩⟩, .regular ⟨.polynomial 19,[46, 89, 100, 27, 105, 9, 37],⟨areaIndex (4,8,9),true,(10667/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(10667/62500)⟩, ⟨areaIndex (5,7,9),true,(37461/200000)⟩, ⟨areaIndex (1,3,8),true,(111313/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(33531/250000)⟩, ⟨areaIndex (1,8,9),true,(169153/1000000)⟩, ⟨areaIndex (1,7,9),true,(173251/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(36439/200000)⟩, ⟨areaIndex (3,5,7),true,(176567/1000000)⟩, ⟨areaIndex (1,3,8),true,(10451/100000)⟩,
   ⟨areaIndex (1,2,7),true,(91037/500000)⟩, ⟨areaIndex (3,8,9),true,(72869/250000)⟩, ⟨areaIndex (2,5,9),true,(30807/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[9, 117, 109],⟨areaIndex (1,2,3),true,(184037/500000)⟩⟩, .regular ⟨.polynomial 22,[118, 6, 98],⟨areaIndex (1,3,9),true,(359251/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[115, 6, 2],⟨areaIndex (1,4,9),true,(17313/40000)⟩⟩, .regular ⟨.polynomial 24,[112, 6, 103],⟨areaIndex (2,3,4),true,(80031/250000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 101, 5],⟨areaIndex (3,5,9),true,(57109/125000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(184037/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(169969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[94, 30, 130, 132, 33, 124, 21],⟨areaIndex (1,7,8),true,(5261/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[95, 31, 131, 133, 141, 6, 5],⟨areaIndex (1,8,9),true,(34957/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[92, 118, 126, 18, 3, 47],⟨areaIndex (2,5,7),false,(61459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[91, 33, 123, 12, 128, 125],⟨areaIndex (1,5,8),true,(3829/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[42, 29, 3, 0, 131, 22, 113],⟨areaIndex (2,8,9),true,(127131/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(127131/1000000)⟩, ⟨areaIndex (1,5,8),true,(3829/31250)⟩, ⟨areaIndex (2,5,7),false,(61459/100000)⟩,
   ⟨areaIndex (1,8,9),true,(34957/200000)⟩, ⟨areaIndex (1,7,8),true,(5261/40000)⟩, ⟨areaIndex (2,4,5),false,(169969/250000)⟩,
   ⟨areaIndex (1,2,5),true,(184037/500000)⟩, ⟨areaIndex (3,5,9),true,(57109/125000)⟩, ⟨areaIndex (2,3,4),true,(80031/250000)⟩,
   ⟨areaIndex (1,4,9),true,(17313/40000)⟩, ⟨areaIndex (1,3,9),true,(359251/1000000)⟩, ⟨areaIndex (1,2,3),true,(184037/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[90, 102, 3, 1, 26, 42, 104],⟨areaIndex (4,7,8),true,(129443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[51, 20, 33, 122, 151, 150, 148],⟨areaIndex (0,1,7),true,(125883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[52, 21, 34, 123, 13, 8],⟨areaIndex (1,2,7),true,(192413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[53, 21, 119, 27, 9, 133],⟨areaIndex (1,5,8),true,(17077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 110, 120, 121, 118, 108, 17],⟨areaIndex (7,8,9),true,(105899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[92, 107, 5, 121, 13, 118, 116],⟨areaIndex (3,4,8),true,(29459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[92, 110, 115, 118, 34, 149, 147],⟨areaIndex (0,2,7),true,(226239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[93, 111, 116, 119, 36, 125, 30],⟨areaIndex (2,5,7),true,(9929/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[94, 112, 117, 120, 32, 125, 8],⟨areaIndex (2,7,8),true,(141089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[95, 113, 118, 121, 27, 115, 111],⟨areaIndex (5,7,8),true,(54727/500000)⟩⟩,
   .regular ⟨.polynomial 35,[120, 0],⟨areaIndex (2,3,5),true,(88663/125000)⟩⟩, .regular ⟨.polynomial 36,[4, 149, 132],⟨areaIndex (0,2,3),true,(412239/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(412239/1000000)⟩, ⟨areaIndex (2,3,5),true,(88663/125000)⟩, ⟨areaIndex (5,7,8),true,(54727/500000)⟩,
   ⟨areaIndex (2,7,8),true,(141089/1000000)⟩, ⟨areaIndex (2,5,7),true,(9929/25000)⟩, ⟨areaIndex (0,2,7),true,(226239/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(29459/200000)⟩, ⟨areaIndex (7,8,9),true,(105899/1000000)⟩, ⟨areaIndex (1,5,8),true,(17077/125000)⟩,
   ⟨areaIndex (1,2,7),true,(192413/1000000)⟩, ⟨areaIndex (0,1,7),true,(125883/1000000)⟩, ⟨areaIndex (4,7,8),true,(129443/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[9, 141, 133],⟨areaIndex (1,2,3),true,(378413/1000000)⟩⟩, .regular ⟨.polynomial 47,[27, 138, 7],⟨areaIndex (1,3,4),true,(43951/125000)⟩⟩,
   .regular ⟨.polynomial 38,[139, 18, 13],⟨areaIndex (1,4,7),true,(22123/62500)⟩⟩, .regular ⟨.polynomial 39,[140, 18, 27],⟨areaIndex (1,4,9),true,(438457/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 19, 118],⟨areaIndex (1,5,9),true,(404401/1000000)⟩⟩, .regular ⟨.polynomial 40,[138, 8, 127],⟨areaIndex (2,3,8),true,(327089/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[134, 18, 120],⟨areaIndex (2,5,9),true,(313131/1000000)⟩⟩, .regular ⟨.polynomial 42,[129, 128, 14],⟨areaIndex (3,8,9),true,(291899/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 12, 26, 141, 70],⟨areaIndex (1,2,7),true,(203441/1000000)⟩⟩, .regular ⟨.polynomial 3,[151, 142, 150, 10, 116],⟨areaIndex (3,5,7),true,(176967/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[140, 12, 138, 64, 24],⟨areaIndex (4,5,8),true,(46967/500000)⟩⟩, .regular ⟨.polynomial 9,[125, 9, 3, 150, 30, 148, 114],⟨areaIndex (3,5,8),true,(45807/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(45807/250000)⟩, ⟨areaIndex (4,5,8),true,(46967/500000)⟩, ⟨areaIndex (3,5,7),true,(176967/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(203441/1000000)⟩, ⟨areaIndex (3,8,9),true,(291899/1000000)⟩, ⟨areaIndex (2,5,9),true,(313131/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(327089/1000000)⟩, ⟨areaIndex (1,5,9),true,(404401/1000000)⟩, ⟨areaIndex (1,4,9),true,(438457/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(22123/62500)⟩, ⟨areaIndex (1,3,4),true,(43951/125000)⟩, ⟨areaIndex (1,2,3),true,(378413/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 45,[9, 143, 128, 11, 8, 145, 113],⟨areaIndex (1,7,9),true,(183967/1000000)⟩⟩, .regular ⟨.polynomial 12,[39, 6, 5, 31, 35, 141, 75],⟨areaIndex (1,8,9),true,(96861/500000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 130, 7, 138, 145, 68, 111],⟨areaIndex (2,4,7),true,(135043/1000000)⟩⟩, .regular ⟨.polynomial 46,[176, 129, 164, 10, 64, 34, 123],⟨areaIndex (1,3,8),true,(56633/500000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 142, 146, 137, 17, 132, 117],⟨areaIndex (5,7,9),true,(187773/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 131, 142, 29, 147, 9, 79],⟨areaIndex (4,8,9),true,(172259/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 159, 151],⟨areaIndex (1,2,3),true,(389441/1000000)⟩⟩, .regular ⟨.polynomial 22,[160, 6, 140],⟨areaIndex (1,3,9),true,(369967/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[157, 6, 2],⟨areaIndex (1,4,9),true,(458981/1000000)⟩⟩, .regular ⟨.polynomial 24,[154, 6, 145],⟨areaIndex (2,3,4),true,(321043/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 143, 5],⟨areaIndex (3,5,9),true,(22887/50000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(389441/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(389441/1000000)⟩, ⟨areaIndex (3,5,9),true,(22887/50000)⟩, ⟨areaIndex (2,3,4),true,(321043/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(458981/1000000)⟩, ⟨areaIndex (1,3,9),true,(369967/1000000)⟩, ⟨areaIndex (1,2,3),true,(389441/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(172259/1000000)⟩, ⟨areaIndex (5,7,9),true,(187773/1000000)⟩, ⟨areaIndex (1,3,8),true,(56633/500000)⟩,
   ⟨areaIndex (2,4,7),true,(135043/1000000)⟩, ⟨areaIndex (1,8,9),true,(96861/500000)⟩, ⟨areaIndex (1,7,9),true,(183967/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(678957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[136, 31, 172, 174, 35, 166, 22],⟨areaIndex (1,7,8),true,(135243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[133, 159, 167, 17, 2, 88],⟨areaIndex (2,5,7),false,(611727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[82, 29, 1, 35, 171, 20, 153],⟨areaIndex (2,8,9),true,(64461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[130, 142, 14, 36, 25, 82, 144],⟨areaIndex (4,7,8),true,(13213/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[91, 19, 33, 162, 191, 190, 188],⟨areaIndex (0,1,7),true,(25453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[92, 20, 34, 163, 11, 6],⟨areaIndex (1,2,7),true,(210461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[93, 19, 159, 25, 7, 173],⟨areaIndex (1,5,8),true,(17669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 21, 160, 161, 158, 148, 15],⟨areaIndex (7,8,9),true,(105981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 35, 36, 161, 163, 87],⟨areaIndex (4,5,8),true,(94373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[133, 148, 6, 162, 12, 159, 157],⟨areaIndex (3,4,8),true,(29483/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[133, 151, 156, 159, 35, 190, 188],⟨areaIndex (0,2,7),true,(113423/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(113423/500000)⟩, ⟨areaIndex (3,4,8),true,(29483/200000)⟩, ⟨areaIndex (4,5,8),true,(94373/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(105981/1000000)⟩, ⟨areaIndex (1,5,8),true,(17669/125000)⟩, ⟨areaIndex (1,2,7),true,(210461/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25453/200000)⟩, ⟨areaIndex (4,7,8),true,(13213/100000)⟩, ⟨areaIndex (2,8,9),true,(64461/500000)⟩,
   ⟨areaIndex (2,5,7),false,(611727/1000000)⟩, ⟨areaIndex (1,7,8),true,(135243/1000000)⟩, ⟨areaIndex (2,4,5),false,(678957/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[134, 152, 157, 160, 37, 166, 29],⟨areaIndex (2,5,7),true,(50113/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[135, 153, 158, 161, 31, 166, 9],⟨areaIndex (2,7,8),true,(14281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[136, 154, 159, 162, 26, 4, 152],⟨areaIndex (5,7,8),true,(54949/500000)⟩⟩, .regular ⟨.polynomial 35,[161, 0],⟨areaIndex (2,3,5),true,(177437/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 190, 173],⟨areaIndex (0,2,3),true,(206423/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 182, 174],⟨areaIndex (1,2,3),true,(396461/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 179, 7],⟨areaIndex (1,3,4),true,(353681/1000000)⟩⟩, .regular ⟨.polynomial 38,[180, 17, 14],⟨areaIndex (1,4,7),true,(360373/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 30, 158],⟨areaIndex (1,5,9),true,(214037/500000)⟩⟩, .regular ⟨.polynomial 40,[178, 7, 167],⟨areaIndex (2,3,8),true,(32881/100000)⟩⟩,
   .regular ⟨.polynomial 41,[174, 18, 160],⟨areaIndex (2,5,9),true,(157461/500000)⟩⟩, .regular ⟨.polynomial 42,[169, 168, 14],⟨areaIndex (3,8,9),true,(291981/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(291981/1000000)⟩, ⟨areaIndex (2,5,9),true,(157461/500000)⟩, ⟨areaIndex (2,3,8),true,(32881/100000)⟩,
   ⟨areaIndex (1,5,9),true,(214037/500000)⟩, ⟨areaIndex (1,4,7),true,(360373/1000000)⟩, ⟨areaIndex (1,3,4),true,(353681/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(396461/1000000)⟩, ⟨areaIndex (0,2,3),true,(206423/500000)⟩, ⟨areaIndex (2,3,5),true,(177437/250000)⟩,
   ⟨areaIndex (5,7,8),true,(54949/500000)⟩, ⟨areaIndex (2,7,8),true,(14281/100000)⟩, ⟨areaIndex (2,5,7),true,(50113/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[6, 11, 24, 181, 110],⟨areaIndex (1,2,7),true,(215171/1000000)⟩⟩, .regular ⟨.polynomial 3,[191, 182, 190, 9, 156],⟨areaIndex (3,5,7),true,(88513/500000)⟩⟩,
   .regular ⟨.polynomial 49,[180, 11, 178, 104, 23],⟨areaIndex (4,5,8),true,(47329/500000)⟩⟩, .regular ⟨.polynomial 9,[165, 8, 3, 190, 28, 188, 154],⟨areaIndex (3,5,8),true,(183573/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 183, 168, 10, 31, 185, 153],⟨areaIndex (1,7,9),true,(95517/500000)⟩⟩, .regular ⟨.polynomial 12,[37, 6, 5, 29, 33, 181, 115],⟨areaIndex (1,8,9),true,(20263/100000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 170, 7, 178, 185, 108, 151],⟨areaIndex (2,4,7),true,(135299/1000000)⟩⟩, .regular ⟨.polynomial 46,[216, 169, 204, 10, 104, 32, 163],⟨areaIndex (1,3,8),true,(115867/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[181, 182, 186, 177, 16, 172, 157],⟨areaIndex (5,7,9),true,(187843/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 171, 182, 29, 187, 9, 119],⟨areaIndex (4,8,9),true,(172573/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 199, 191],⟨areaIndex (1,2,3),true,(401171/1000000)⟩⟩, .regular ⟨.polynomial 22,[200, 6, 180],⟨areaIndex (1,3,9),true,(188517/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(188517/500000)⟩, ⟨areaIndex (1,2,3),true,(401171/1000000)⟩, ⟨areaIndex (4,8,9),true,(172573/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(187843/1000000)⟩, ⟨areaIndex (1,3,8),true,(115867/1000000)⟩, ⟨areaIndex (2,4,7),true,(135299/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(20263/100000)⟩, ⟨areaIndex (1,7,9),true,(95517/500000)⟩, ⟨areaIndex (3,5,8),true,(183573/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47329/500000)⟩, ⟨areaIndex (3,5,7),true,(88513/500000)⟩, ⟨areaIndex (1,2,7),true,(215171/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[197, 6, 2],⟨areaIndex (1,4,9),true,(468203/1000000)⟩⟩, .regular ⟨.polynomial 24,[194, 6, 185],⟨areaIndex (2,3,4),true,(321299/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 183, 5],⟨areaIndex (3,5,9),true,(457869/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(401171/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(678701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[176, 30, 212, 214, 35, 206, 21],⟨areaIndex (1,7,8),true,(136409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[173, 199, 207, 17, 2, 128],⟨areaIndex (2,5,7),false,(122031/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[122, 28, 1, 35, 211, 20, 193],⟨areaIndex (2,8,9),true,(64763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[170, 182, 14, 36, 24, 122, 184],⟨areaIndex (4,7,8),true,(66689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[131, 19, 32, 202, 231, 230, 228],⟨areaIndex (0,1,7),true,(31897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[132, 20, 33, 203, 11, 6],⟨areaIndex (1,2,7),true,(27307/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[133, 19, 199, 25, 7, 213],⟨areaIndex (1,5,8),true,(71937/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(71937/500000)⟩, ⟨areaIndex (1,2,7),true,(27307/125000)⟩, ⟨areaIndex (0,1,7),true,(31897/250000)⟩,
   ⟨areaIndex (4,7,8),true,(66689/500000)⟩, ⟨areaIndex (2,8,9),true,(64763/500000)⟩, ⟨areaIndex (2,5,7),false,(122031/200000)⟩,
   ⟨areaIndex (1,7,8),true,(136409/1000000)⟩, ⟨areaIndex (2,4,5),false,(678701/1000000)⟩, ⟨areaIndex (1,2,5),true,(401171/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(457869/1000000)⟩, ⟨areaIndex (2,3,4),true,(321299/1000000)⟩, ⟨areaIndex (1,4,9),true,(468203/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 21, 200, 201, 198, 188, 15],⟨areaIndex (7,8,9),true,(26499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 34, 35, 201, 203, 127],⟨areaIndex (4,5,8),true,(47451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[173, 188, 6, 202, 12, 199, 197],⟨areaIndex (3,4,8),true,(147449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[173, 191, 196, 199, 34, 230, 228],⟨areaIndex (0,2,7),true,(113479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[174, 192, 197, 200, 36, 206, 29],⟨areaIndex (2,5,7),true,(100529/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[175, 193, 198, 201, 31, 206, 9],⟨areaIndex (2,7,8),true,(143239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[176, 194, 199, 202, 26, 4, 192],⟨areaIndex (5,7,8),true,(110059/1000000)⟩⟩, .regular ⟨.polynomial 35,[201, 0],⟨areaIndex (2,3,5),true,(709909/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 230, 213],⟨areaIndex (0,2,3),true,(206479/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 222, 214],⟨areaIndex (1,2,3),true,(50557/125000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 219, 7],⟨areaIndex (1,3,4),true,(89079/250000)⟩⟩, .regular ⟨.polynomial 38,[220, 17, 14],⟨areaIndex (1,4,7),true,(362787/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(362787/1000000)⟩, ⟨areaIndex (1,3,4),true,(89079/250000)⟩, ⟨areaIndex (1,2,3),true,(50557/125000)⟩,
   ⟨areaIndex (0,2,3),true,(206479/500000)⟩, ⟨areaIndex (2,3,5),true,(709909/1000000)⟩, ⟨areaIndex (5,7,8),true,(110059/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(143239/1000000)⟩, ⟨areaIndex (2,5,7),true,(100529/250000)⟩, ⟨areaIndex (0,2,7),true,(113479/500000)⟩,
   ⟨areaIndex (3,4,8),true,(147449/1000000)⟩, ⟨areaIndex (4,5,8),true,(47451/500000)⟩, ⟨areaIndex (7,8,9),true,(26499/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[12, 30, 198],⟨areaIndex (1,5,9),true,(27469/62500)⟩⟩, .regular ⟨.polynomial 40,[218, 7, 207],⟨areaIndex (2,3,8),true,(329239/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[214, 18, 200],⟨areaIndex (2,5,9),true,(157763/500000)⟩⟩, .regular ⟨.polynomial 42,[209, 208, 14],⟨areaIndex (3,8,9),true,(72999/250000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 11, 24, 221, 150],⟨areaIndex (1,2,7),true,(6889/31250)⟩⟩, .regular ⟨.polynomial 3,[231, 222, 230, 9, 196],⟨areaIndex (3,5,7),true,(22131/125000)⟩⟩,
   .regular ⟨.polynomial 49,[220, 11, 218, 144, 23],⟨areaIndex (4,5,8),true,(47503/500000)⟩⟩, .regular ⟨.polynomial 9,[205, 8, 3, 230, 28, 228, 194],⟨areaIndex (3,5,8),true,(183877/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 223, 208, 10, 31, 225, 193],⟨areaIndex (1,7,9),true,(194119/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 6, 5, 29, 33, 221, 155],⟨areaIndex (1,8,9),true,(104059/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 210, 7, 218, 225, 148, 191],⟨areaIndex (2,4,7),true,(67693/500000)⟩⟩, .regular ⟨.polynomial 46,[256, 209, 244, 10, 144, 32, 203],⟨areaIndex (1,3,8),true,(11709/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(11709/100000)⟩, ⟨areaIndex (2,4,7),true,(67693/500000)⟩, ⟨areaIndex (1,8,9),true,(104059/500000)⟩,
   ⟨areaIndex (1,7,9),true,(194119/1000000)⟩, ⟨areaIndex (3,5,8),true,(183877/1000000)⟩, ⟨areaIndex (4,5,8),true,(47503/500000)⟩,
   ⟨areaIndex (3,5,7),true,(22131/125000)⟩, ⟨areaIndex (1,2,7),true,(6889/31250)⟩, ⟨areaIndex (3,8,9),true,(72999/250000)⟩,
   ⟨areaIndex (2,5,9),true,(157763/500000)⟩, ⟨areaIndex (2,3,8),true,(329239/1000000)⟩, ⟨areaIndex (1,5,9),true,(27469/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[221, 222, 226, 217, 16, 212, 197],⟨areaIndex (5,7,9),true,(46967/250000)⟩⟩, .regular ⟨.polynomial 19,[35, 211, 222, 29, 227, 9, 159],⟨areaIndex (4,8,9),true,(172667/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 239, 231],⟨areaIndex (1,2,3),true,(25403/62500)⟩⟩, .regular ⟨.polynomial 22,[240, 6, 220],⟨areaIndex (1,3,9),true,(380119/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[237, 6, 2],⟨areaIndex (1,4,9),true,(94757/200000)⟩⟩, .regular ⟨.polynomial 24,[234, 6, 225],⟨areaIndex (2,3,4),true,(160693/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 223, 5],⟨areaIndex (3,5,9),true,(114479/250000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(25403/62500)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(339307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[216, 30, 252, 254, 35, 246, 21],⟨areaIndex (1,7,8),true,(27361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[213, 239, 247, 17, 2, 168],⟨areaIndex (2,5,7),false,(76181/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[162, 28, 1, 35, 251, 20, 233],⟨areaIndex (2,8,9),true,(32433/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(32433/250000)⟩, ⟨areaIndex (2,5,7),false,(76181/125000)⟩, ⟨areaIndex (1,7,8),true,(27361/200000)⟩,
   ⟨areaIndex (2,4,5),false,(339307/500000)⟩, ⟨areaIndex (1,2,5),true,(25403/62500)⟩, ⟨areaIndex (3,5,9),true,(114479/250000)⟩,
   ⟨areaIndex (2,3,4),true,(160693/500000)⟩, ⟨areaIndex (1,4,9),true,(94757/200000)⟩, ⟨areaIndex (1,3,9),true,(380119/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(25403/62500)⟩, ⟨areaIndex (4,8,9),true,(172667/1000000)⟩, ⟨areaIndex (5,7,9),true,(46967/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[210, 222, 14, 36, 24, 162, 224],⟨areaIndex (4,7,8),true,(33499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[171, 19, 32, 242, 271, 270, 268],⟨areaIndex (0,1,7),true,(31923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[172, 20, 33, 243, 11, 6],⟨areaIndex (1,2,7),true,(221873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[173, 19, 239, 25, 7, 253],⟨areaIndex (1,5,8),true,(72539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 21, 240, 241, 238, 228, 15],⟨areaIndex (7,8,9),true,(106001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 34, 35, 241, 243, 167],⟨areaIndex (4,5,8),true,(23779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[213, 228, 6, 242, 12, 239, 237],⟨areaIndex (3,4,8),true,(7373/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[213, 231, 236, 239, 34, 270, 268],⟨areaIndex (0,2,7),true,(113489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[214, 232, 237, 240, 36, 246, 29],⟨areaIndex (2,5,7),true,(402527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[215, 233, 238, 241, 31, 246, 9],⟨areaIndex (2,7,8),true,(35839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[216, 234, 239, 242, 26, 4, 232],⟨areaIndex (5,7,8),true,(55077/500000)⟩⟩, .regular ⟨.polynomial 35,[241, 0],⟨areaIndex (2,3,5),true,(177501/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(177501/250000)⟩, ⟨areaIndex (5,7,8),true,(55077/500000)⟩, ⟨areaIndex (2,7,8),true,(35839/250000)⟩,
   ⟨areaIndex (2,5,7),true,(402527/1000000)⟩, ⟨areaIndex (0,2,7),true,(113489/500000)⟩, ⟨areaIndex (3,4,8),true,(7373/50000)⟩,
   ⟨areaIndex (4,5,8),true,(23779/250000)⟩, ⟨areaIndex (7,8,9),true,(106001/1000000)⟩, ⟨areaIndex (1,5,8),true,(72539/500000)⟩,
   ⟨areaIndex (1,2,7),true,(221873/1000000)⟩, ⟨areaIndex (0,1,7),true,(31923/250000)⟩, ⟨areaIndex (4,7,8),true,(33499/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[4, 270, 253],⟨areaIndex (0,2,3),true,(206489/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 262, 254],⟨areaIndex (1,2,3),true,(407873/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 259, 7],⟨areaIndex (1,3,4),true,(7151/20000)⟩⟩, .regular ⟨.polynomial 38,[260, 17, 14],⟨areaIndex (1,4,7),true,(363801/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 30, 238],⟨areaIndex (1,5,9),true,(111549/250000)⟩⟩, .regular ⟨.polynomial 40,[258, 7, 247],⟨areaIndex (2,3,8),true,(82339/250000)⟩⟩,
   .regular ⟨.polynomial 41,[254, 18, 240],⟨areaIndex (2,5,9),true,(78933/250000)⟩⟩, .regular ⟨.polynomial 42,[249, 248, 14],⟨areaIndex (3,8,9),true,(292001/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 11, 24, 261, 190],⟨areaIndex (1,2,7),true,(222689/1000000)⟩⟩, .regular ⟨.polynomial 3,[271, 262, 270, 9, 236],⟨areaIndex (3,5,7),true,(8853/50000)⟩⟩,
   .regular ⟨.polynomial 49,[260, 11, 258, 184, 23],⟨areaIndex (4,5,8),true,(95177/1000000)⟩⟩, .regular ⟨.polynomial 9,[245, 8, 3, 270, 28, 268, 234],⟨areaIndex (3,5,8),true,(184017/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(184017/1000000)⟩, ⟨areaIndex (4,5,8),true,(95177/1000000)⟩, ⟨areaIndex (3,5,7),true,(8853/50000)⟩,
   ⟨areaIndex (1,2,7),true,(222689/1000000)⟩, ⟨areaIndex (3,8,9),true,(292001/1000000)⟩, ⟨areaIndex (2,5,9),true,(78933/250000)⟩,
   ⟨areaIndex (2,3,8),true,(82339/250000)⟩, ⟨areaIndex (1,5,9),true,(111549/250000)⟩, ⟨areaIndex (1,4,7),true,(363801/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(7151/20000)⟩, ⟨areaIndex (1,2,3),true,(407873/1000000)⟩, ⟨areaIndex (0,2,3),true,(206489/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[8, 263, 248, 10, 31, 265, 233],⟨areaIndex (1,7,9),true,(48923/250000)⟩⟩, .regular ⟨.polynomial 12,[37, 6, 5, 29, 33, 261, 195],⟨areaIndex (1,8,9),true,(52647/250000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 250, 7, 258, 265, 188, 231],⟨areaIndex (2,4,7),true,(135421/1000000)⟩⟩, .regular ⟨.polynomial 46,[296, 249, 284, 10, 184, 32, 243],⟨areaIndex (1,3,8),true,(58901/500000)⟩⟩,
   .regular ⟨.polynomial 18,[261, 262, 266, 257, 16, 252, 237],⟨areaIndex (5,7,9),true,(187883/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 251, 262, 29, 267, 9, 199],⟨areaIndex (4,8,9),true,(172699/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 279, 271],⟨areaIndex (1,2,3),true,(408689/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 276, 24],⟨areaIndex (1,3,4),true,(179131/500000)⟩⟩,
   .regular ⟨.polynomial 22,[281, 7, 261],⟨areaIndex (1,3,9),true,(95423/250000)⟩⟩, .regular ⟨.polynomial 23,[278, 7, 3],⟨areaIndex (1,4,9),true,(476287/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[275, 7, 266],⟨areaIndex (2,3,4),true,(321421/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 264, 6],⟨areaIndex (3,5,9),true,(457943/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(457943/1000000)⟩, ⟨areaIndex (2,3,4),true,(321421/1000000)⟩, ⟨areaIndex (1,4,9),true,(476287/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(95423/250000)⟩, ⟨areaIndex (1,3,4),true,(179131/500000)⟩, ⟨areaIndex (1,2,3),true,(408689/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(172699/1000000)⟩, ⟨areaIndex (5,7,9),true,(187883/1000000)⟩, ⟨areaIndex (1,3,8),true,(58901/500000)⟩,
   ⟨areaIndex (2,4,7),true,(135421/1000000)⟩, ⟨areaIndex (1,8,9),true,(52647/250000)⟩, ⟨areaIndex (1,7,9),true,(48923/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(408689/1000000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(678579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[257, 31, 293, 295, 36, 287, 22],⟨areaIndex (1,7,8),true,(27393/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[254, 280, 288, 18, 2, 209],⟨areaIndex (2,5,7),false,(609147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[203, 29, 1, 36, 292, 21, 274],⟨areaIndex (2,8,9),true,(129809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[251, 263, 15, 37, 9, 274, 272],⟨areaIndex (3,4,8),true,(73841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[252, 264, 16, 38, 26, 204, 266],⟨areaIndex (4,7,8),true,(33567/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[213, 21, 34, 284, 313, 312, 310],⟨areaIndex (0,1,7),true,(7983/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[214, 22, 35, 285, 13, 7],⟨areaIndex (1,2,7),true,(223281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[215, 21, 281, 27, 8, 295],⟨areaIndex (1,5,8),true,(36399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 282, 283, 280, 270, 17],⟨areaIndex (7,8,9),true,(106003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 36, 37, 283, 285, 209],⟨areaIndex (4,5,8),true,(11903/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(11903/125000)⟩, ⟨areaIndex (7,8,9),true,(106003/1000000)⟩, ⟨areaIndex (1,5,8),true,(36399/250000)⟩,
   ⟨areaIndex (1,2,7),true,(223281/1000000)⟩, ⟨areaIndex (0,1,7),true,(7983/62500)⟩, ⟨areaIndex (4,7,8),true,(33567/250000)⟩,
   ⟨areaIndex (3,4,8),true,(73841/500000)⟩, ⟨areaIndex (2,8,9),true,(129809/1000000)⟩, ⟨areaIndex (2,5,7),false,(609147/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(27393/200000)⟩, ⟨areaIndex (2,4,5),false,(678579/1000000)⟩, ⟨areaIndex (1,2,5),true,(408689/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[254, 272, 277, 280, 35, 311, 309],⟨areaIndex (0,2,7),true,(113491/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[255, 273, 278, 281, 37, 287, 30],⟨areaIndex (2,5,7),true,(201337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[256, 274, 279, 282, 32, 287, 9],⟨areaIndex (2,7,8),true,(4481/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[257, 275, 280, 283, 27, 3, 273],⟨areaIndex (5,7,8),true,(551/5000)⟩⟩,
   .regular ⟨.polynomial 35,[282, 0],⟨areaIndex (2,3,5),true,(14201/20000)⟩⟩, .regular ⟨.polynomial 36,[4, 311, 294],⟨areaIndex (0,2,3),true,(206491/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 303, 295],⟨areaIndex (1,2,3),true,(409281/1000000)⟩⟩, .regular ⟨.polynomial 47,[27, 300, 13],⟨areaIndex (1,3,4),true,(89621/250000)⟩⟩,
   .regular ⟨.polynomial 38,[301, 17, 13],⟨areaIndex (1,4,7),true,(364233/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 31, 279],⟨areaIndex (1,5,9),true,(14037/31250)⟩⟩,
   .regular ⟨.polynomial 40,[299, 7, 288],⟨areaIndex (2,3,8),true,(20587/62500)⟩⟩, .regular ⟨.polynomial 41,[295, 18, 281],⟨areaIndex (2,5,9),true,(315809/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(315809/1000000)⟩, ⟨areaIndex (2,3,8),true,(20587/62500)⟩, ⟨areaIndex (1,5,9),true,(14037/31250)⟩,
   ⟨areaIndex (1,4,7),true,(364233/1000000)⟩, ⟨areaIndex (1,3,4),true,(89621/250000)⟩, ⟨areaIndex (1,2,3),true,(409281/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(206491/500000)⟩, ⟨areaIndex (2,3,5),true,(14201/20000)⟩, ⟨areaIndex (5,7,8),true,(551/5000)⟩,
   ⟨areaIndex (2,7,8),true,(4481/31250)⟩, ⟨areaIndex (2,5,7),true,(201337/500000)⟩, ⟨areaIndex (0,2,7),true,(113491/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[290, 289, 13],⟨areaIndex (3,8,9),true,(292003/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 11, 24, 302, 231],⟨areaIndex (1,2,7),true,(22361/100000)⟩⟩,
   .regular ⟨.polynomial 3,[312, 303, 311, 9, 277],⟨areaIndex (3,5,7),true,(177067/1000000)⟩⟩, .regular ⟨.polynomial 49,[301, 11, 299, 225, 23],⟨areaIndex (4,5,8),true,(47627/500000)⟩⟩,
   .regular ⟨.polynomial 9,[286, 8, 3, 311, 28, 309, 275],⟨areaIndex (3,5,8),true,(184121/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 304, 289, 10, 31, 306, 274],⟨areaIndex (1,7,9),true,(98187/500000)⟩⟩,
   .regular ⟨.polynomial 12,[38, 6, 5, 29, 33, 302, 236],⟨areaIndex (1,8,9),true,(211729/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 291, 7, 299, 306, 229, 272],⟨areaIndex (2,4,7),true,(27087/200000)⟩⟩,
   .regular ⟨.polynomial 46,[337, 290, 325, 10, 225, 32, 284],⟨areaIndex (1,3,8),true,(118121/1000000)⟩⟩, .regular ⟨.polynomial 18,[302, 303, 307, 298, 16, 293, 278],⟨areaIndex (5,7,9),true,(18789/100000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 292, 303, 29, 308, 9, 240],⟨areaIndex (4,8,9),true,(21589/125000)⟩⟩, .regular ⟨.polynomial 20,[9, 320, 312],⟨areaIndex (1,2,3),true,(40961/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(40961/100000)⟩, ⟨areaIndex (4,8,9),true,(21589/125000)⟩, ⟨areaIndex (5,7,9),true,(18789/100000)⟩,
   ⟨areaIndex (1,3,8),true,(118121/1000000)⟩, ⟨areaIndex (2,4,7),true,(27087/200000)⟩, ⟨areaIndex (1,8,9),true,(211729/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(98187/500000)⟩, ⟨areaIndex (3,5,8),true,(184121/1000000)⟩, ⟨areaIndex (4,5,8),true,(47627/500000)⟩,
   ⟨areaIndex (3,5,7),true,(177067/1000000)⟩, ⟨areaIndex (1,2,7),true,(22361/100000)⟩, ⟨areaIndex (3,8,9),true,(292003/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[3, 317, 30],⟨areaIndex (1,3,4),true,(358803/1000000)⟩⟩, .regular ⟨.polynomial 22,[322, 7, 302],⟨areaIndex (1,3,9),true,(191187/500000)⟩⟩,
   .regular ⟨.polynomial 23,[319, 7, 3],⟨areaIndex (1,4,9),true,(477441/1000000)⟩⟩, .regular ⟨.polynomial 24,[316, 7, 307],⟨areaIndex (2,3,4),true,(64287/200000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 305, 6],⟨areaIndex (3,5,9),true,(457957/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(40961/100000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(135713/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[298, 37, 334, 336, 35, 328, 22],⟨areaIndex (1,7,8),true,(68521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[295, 321, 329, 18, 2, 250],⟨areaIndex (2,5,7),false,(9516/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[244, 29, 1, 35, 333, 21, 315],⟨areaIndex (2,8,9),true,(64921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[292, 304, 15, 36, 9, 315, 313],⟨areaIndex (3,4,8),true,(73919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[293, 305, 16, 37, 26, 245, 307],⟨areaIndex (4,7,8),true,(134389/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(134389/1000000)⟩, ⟨areaIndex (3,4,8),true,(73919/500000)⟩, ⟨areaIndex (2,8,9),true,(64921/500000)⟩,
   ⟨areaIndex (2,5,7),false,(9516/15625)⟩, ⟨areaIndex (1,7,8),true,(68521/500000)⟩, ⟨areaIndex (2,4,5),false,(135713/200000)⟩,
   ⟨areaIndex (1,2,5),true,(40961/100000)⟩, ⟨areaIndex (3,5,9),true,(457957/1000000)⟩, ⟨areaIndex (2,3,4),true,(64287/200000)⟩,
   ⟨areaIndex (1,4,9),true,(477441/1000000)⟩, ⟨areaIndex (1,3,9),true,(191187/500000)⟩, ⟨areaIndex (1,3,4),true,(358803/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[254, 21, 34, 325, 354, 353, 351],⟨areaIndex (0,1,7),true,(6387/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[255, 22, 35, 326, 13, 7],⟨areaIndex (1,2,7),true,(223851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[256, 21, 322, 27, 8, 336],⟨areaIndex (1,5,8),true,(145829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 323, 324, 321, 311, 17],⟨areaIndex (7,8,9),true,(21201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 36, 37, 324, 326, 250],⟨areaIndex (4,5,8),true,(95273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[295, 313, 318, 321, 35, 352, 350],⟨areaIndex (0,2,7),true,(226983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[296, 314, 319, 322, 37, 328, 30],⟨areaIndex (2,5,7),true,(402731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[297, 315, 320, 323, 32, 328, 9],⟨areaIndex (2,7,8),true,(28681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[298, 316, 321, 324, 27, 3, 314],⟨areaIndex (5,7,8),true,(27557/250000)⟩⟩, .regular ⟨.polynomial 35,[323, 0],⟨areaIndex (2,3,5),true,(355039/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 352, 335],⟨areaIndex (0,2,3),true,(412983/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 344, 336],⟨areaIndex (1,2,3),true,(409851/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(409851/1000000)⟩, ⟨areaIndex (0,2,3),true,(412983/1000000)⟩, ⟨areaIndex (2,3,5),true,(355039/500000)⟩,
   ⟨areaIndex (5,7,8),true,(27557/250000)⟩, ⟨areaIndex (2,7,8),true,(28681/200000)⟩, ⟨areaIndex (2,5,7),true,(402731/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(226983/1000000)⟩, ⟨areaIndex (4,5,8),true,(95273/1000000)⟩, ⟨areaIndex (7,8,9),true,(21201/200000)⟩,
   ⟨areaIndex (1,5,8),true,(145829/1000000)⟩, ⟨areaIndex (1,2,7),true,(223851/1000000)⟩, ⟨areaIndex (0,1,7),true,(6387/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[27, 341, 13],⟨areaIndex (1,3,4),true,(358959/1000000)⟩⟩, .regular ⟨.polynomial 38,[342, 17, 13],⟨areaIndex (1,4,7),true,(364431/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 31, 320],⟨areaIndex (1,5,9),true,(225279/500000)⟩⟩, .regular ⟨.polynomial 40,[340, 7, 329],⟨areaIndex (2,3,8),true,(65881/200000)⟩⟩,
   .regular ⟨.polynomial 41,[336, 18, 322],⟨areaIndex (2,5,9),true,(157921/500000)⟩⟩, .regular ⟨.polynomial 42,[331, 330, 13],⟨areaIndex (3,8,9),true,(58401/200000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 11, 24, 343, 272],⟨areaIndex (1,2,7),true,(223983/1000000)⟩⟩, .regular ⟨.polynomial 3,[353, 344, 352, 9, 318],⟨areaIndex (3,5,7),true,(17707/100000)⟩⟩,
   .regular ⟨.polynomial 9,[326, 7, 2, 351, 27, 349, 315],⟨areaIndex (3,5,8),true,(7367/40000)⟩⟩, .regular ⟨.polynomial 45,[7, 344, 329, 9, 30, 346, 314],⟨areaIndex (1,7,9),true,(49169/250000)⟩⟩,
   .regular ⟨.polynomial 12,[37, 5, 4, 28, 32, 342, 276],⟨areaIndex (1,8,9),true,(53053/250000)⟩⟩, .regular ⟨.polynomial 46,[376, 329, 364, 8, 264, 30, 323],⟨areaIndex (1,3,8),true,(29567/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(29567/250000)⟩, ⟨areaIndex (1,8,9),true,(53053/250000)⟩, ⟨areaIndex (1,7,9),true,(49169/250000)⟩,
   ⟨areaIndex (3,5,8),true,(7367/40000)⟩, ⟨areaIndex (3,5,7),true,(17707/100000)⟩, ⟨areaIndex (1,2,7),true,(223983/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(58401/200000)⟩, ⟨areaIndex (2,5,9),true,(157921/500000)⟩, ⟨areaIndex (2,3,8),true,(65881/200000)⟩,
   ⟨areaIndex (1,5,9),true,(225279/500000)⟩, ⟨areaIndex (1,4,7),true,(364431/1000000)⟩, ⟨areaIndex (1,3,4),true,(358959/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 18,[341, 342, 346, 337, 14, 332, 317],⟨areaIndex (5,7,9),true,(37579/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 358, 350],⟨areaIndex (1,2,3),true,(409983/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 355, 27],⟨areaIndex (1,3,4),true,(179553/500000)⟩⟩, .regular ⟨.polynomial 22,[360, 5, 340],⟨areaIndex (1,3,9),true,(95669/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 341, 3],⟨areaIndex (3,5,9),true,(91593/200000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (1,2,5),true,(409983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[333, 31, 369, 371, 29, 363, 16],⟨areaIndex (1,7,8),true,(137079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[330, 356, 364, 12, 1, 285],⟨areaIndex (2,5,7),false,(304487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[279, 23, 1, 29, 368, 15, 350],⟨areaIndex (2,8,9),true,(64929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[327, 339, 10, 30, 6, 350, 348],⟨areaIndex (3,4,8),true,(147913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[328, 340, 11, 31, 20, 280, 342],⟨areaIndex (4,7,8),true,(67221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[289, 15, 28, 360, 389, 388, 386],⟨areaIndex (0,1,7),true,(25549/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25549/200000)⟩, ⟨areaIndex (4,7,8),true,(67221/500000)⟩, ⟨areaIndex (3,4,8),true,(147913/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(64929/500000)⟩, ⟨areaIndex (2,5,7),false,(304487/500000)⟩, ⟨areaIndex (1,7,8),true,(137079/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(409983/1000000)⟩, ⟨areaIndex (3,5,9),true,(91593/200000)⟩, ⟨areaIndex (1,3,9),true,(95669/250000)⟩,
   ⟨areaIndex (1,3,4),true,(179553/500000)⟩, ⟨areaIndex (1,2,3),true,(409983/1000000)⟩, ⟨areaIndex (5,7,9),true,(37579/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[290, 16, 29, 361, 10, 6],⟨areaIndex (1,2,7),true,(2801/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[291, 16, 357, 21, 7, 371],⟨areaIndex (1,5,8),true,(14593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 29, 30, 358, 360, 284],⟨areaIndex (4,5,8),true,(95299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[329, 347, 352, 355, 29, 361, 22],⟨areaIndex (2,5,7),true,(402757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[330, 348, 353, 356, 24, 361, 7],⟨areaIndex (2,7,8),true,(14341/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[331, 349, 354, 357, 20, 2, 347],⟨areaIndex (5,7,8),true,(110243/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[356, 0],⟨areaIndex (2,3,5),true,(710093/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 376, 368],⟨areaIndex (1,2,3),true,(2563/6250)⟩⟩,
   .regular ⟨.polynomial 47,[20, 373, 10],⟨areaIndex (1,3,4),true,(359181/1000000)⟩⟩, .regular ⟨.polynomial 38,[374, 14, 10],⟨areaIndex (1,4,7),true,(364521/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 23, 352],⟨areaIndex (1,5,9),true,(225571/500000)⟩⟩, .regular ⟨.polynomial 40,[372, 6, 361],⟨areaIndex (2,3,8),true,(32941/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(32941/100000)⟩, ⟨areaIndex (1,5,9),true,(225571/500000)⟩, ⟨areaIndex (1,4,7),true,(364521/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(359181/1000000)⟩, ⟨areaIndex (1,2,3),true,(2563/6250)⟩, ⟨areaIndex (2,3,5),true,(710093/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(110243/1000000)⟩, ⟨areaIndex (2,7,8),true,(14341/100000)⟩, ⟨areaIndex (2,5,7),true,(402757/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(95299/1000000)⟩, ⟨areaIndex (1,5,8),true,(14593/100000)⟩, ⟨areaIndex (1,2,7),true,(2801/12500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[368, 15, 354],⟨areaIndex (2,5,9),true,(157929/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 9, 19, 374, 303],⟨areaIndex (1,2,7),true,(44827/200000)⟩⟩,
   .regular ⟨.polynomial 3,[384, 375, 383, 7, 349],⟨areaIndex (3,5,7),true,(11067/62500)⟩⟩, .regular ⟨.polynomial 9,[357, 6, 33, 382, 22, 380, 346],⟨areaIndex (3,5,8),true,(921/5000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 3, 34, 22, 24, 372, 306],⟨areaIndex (1,8,9),true,(3319/15625)⟩⟩, .regular ⟨.polynomial 46,[406, 359, 394, 6, 294, 24, 353],⟨areaIndex (1,3,8),true,(118331/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 387, 379],⟨areaIndex (1,2,3),true,(82027/200000)⟩⟩, .regular ⟨.polynomial 50,[1, 384, 21],⟨areaIndex (1,3,4),true,(89811/250000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (1,2,5),true,(82027/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[360, 23, 396, 398, 21, 390, 11],⟨areaIndex (1,7,8),true,(17137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[357, 383, 391, 8, 1, 312],⟨areaIndex (2,5,7),false,(304477/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[306, 17, 1, 21, 395, 10, 377],⟨areaIndex (2,8,9),true,(25973/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(25973/200000)⟩, ⟨areaIndex (2,5,7),false,(304477/500000)⟩, ⟨areaIndex (1,7,8),true,(17137/125000)⟩,
   ⟨areaIndex (1,2,5),true,(82027/200000)⟩, ⟨areaIndex (1,3,4),true,(89811/250000)⟩, ⟨areaIndex (1,2,3),true,(82027/200000)⟩,
   ⟨areaIndex (1,3,8),true,(118331/1000000)⟩, ⟨areaIndex (1,8,9),true,(3319/15625)⟩, ⟨areaIndex (3,5,8),true,(921/5000)⟩,
   ⟨areaIndex (3,5,7),true,(11067/62500)⟩, ⟨areaIndex (1,2,7),true,(44827/200000)⟩, ⟨areaIndex (2,5,9),true,(157929/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[354, 366, 7, 22, 4, 377, 375],⟨areaIndex (3,4,8),true,(147947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[315, 10, 21, 386, 6, 4],⟨areaIndex (1,2,7),true,(8967/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 20, 21, 382, 384, 308],⟨areaIndex (4,5,8),true,(5957/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[353, 371, 376, 379, 20, 385, 14],⟨areaIndex (2,5,7),true,(40277/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[354, 372, 377, 380, 16, 385, 4],⟨areaIndex (2,7,8),true,(35853/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[355, 373, 378, 381, 13, 2, 371],⟨areaIndex (5,7,8),true,(441/4000)⟩⟩,
   .regular ⟨.polynomial 35,[380, 0],⟨areaIndex (2,3,5),true,(7101/10000)⟩⟩, .regular ⟨.polynomial 51,[408, 406, 6],⟨areaIndex (0,3,4),true,(333947/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 401, 393],⟨areaIndex (1,2,3),true,(16407/40000)⟩⟩, .regular ⟨.polynomial 40,[394, 4, 383],⟨areaIndex (2,3,8),true,(82353/250000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 6, 13, 395, 324],⟨areaIndex (1,2,7),true,(224199/1000000)⟩⟩, .regular ⟨.polynomial 3,[405, 396, 404, 4, 370],⟨areaIndex (3,5,7),true,(177073/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(177073/1000000)⟩, ⟨areaIndex (1,2,7),true,(224199/1000000)⟩, ⟨areaIndex (2,3,8),true,(82353/250000)⟩,
   ⟨areaIndex (1,2,3),true,(16407/40000)⟩, ⟨areaIndex (0,3,4),true,(333947/1000000)⟩, ⟨areaIndex (2,3,5),true,(7101/10000)⟩,
   ⟨areaIndex (5,7,8),true,(441/4000)⟩, ⟨areaIndex (2,7,8),true,(35853/250000)⟩, ⟨areaIndex (2,5,7),true,(40277/100000)⟩,
   ⟨areaIndex (4,5,8),true,(5957/62500)⟩, ⟨areaIndex (1,2,7),true,(8967/40000)⟩, ⟨areaIndex (3,4,8),true,(147947/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 16,[61, 380, 4, 390, 419, 385, 365],⟨areaIndex (0,7,9),true,(39163/200000)⟩⟩, .regular ⟨.polynomial 18,[390, 391, 395, 386, 6, 381, 366],⟨areaIndex (5,7,9),true,(93949/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 407, 399],⟨areaIndex (1,2,3),true,(410199/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 388, 1],⟨areaIndex (3,5,9),true,(457971/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(457971/1000000)⟩, ⟨areaIndex (1,2,3),true,(410199/1000000)⟩, ⟨areaIndex (5,7,9),true,(93949/500000)⟩,
   ⟨areaIndex (0,7,9),true,(39163/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(39163/200000)⟩, ⟨areaIndex (1,2,3),true,(410199/1000000)⟩, ⟨areaIndex (2,3,8),true,(82353/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(457971/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlStage1
