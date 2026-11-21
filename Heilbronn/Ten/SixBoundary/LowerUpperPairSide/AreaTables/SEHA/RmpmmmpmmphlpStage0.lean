module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(5677/16000)), ((21139/200000),(201211/500000)), ((278977/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(678767/1000000)), ((614811/1000000),(1)), ((21133/200000),(523493/1000000)), ((154179/1000000),(774649/1000000)), ((615823/1000000),(881851/1000000)), ((157839/500000),(683183/1000000)), ((150967/500000),(308061/500000)), ((179831/500000),(748537/1000000)), ((718907/1000000),(1)), ((119863/1000000),(475171/1000000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (4,6,7) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (0,6,8) false, Bracket.fact (1,6,8) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(813278649/1000000000)⟩, ⟨areaIndex (3,4,9),false,(100825331313/200000000000)⟩, ⟨areaIndex (2,3,5),false,(474055139/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(591881493/1000000000)⟩, ⟨areaIndex (1,5,9),false,(188905639769/200000000000)⟩, ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(349621186631/500000000000)⟩,
   ⟨areaIndex (0,4,5),false,(597407951079/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(85726758497/100000000000)⟩, ⟨areaIndex (0,2,3),false,(2693146559/3200000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(41225842779/200000000000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(14109132283/50000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩, ⟨areaIndex (1,3,4),true,(69386617/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(183070154759/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(7989429277/16000000000)⟩, ⟨areaIndex (0,2,3),true,(97784779723/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (813278649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100825331313/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474055139/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (591881493/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188905639769/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (169673005437/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (349621186631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (597407951079/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (85726758497/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (41225842779/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (14109132283/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (183070154759/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7989429277/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (97784779723/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 2 0 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 3 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 3 0 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 3 4 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 4 0 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 7 2 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 9 1 2 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 7 0 1 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 0 2 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 9 2 3 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 1 2 3 4

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 8 9 2 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,7,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((105741/100000),[(0,5,7)]), ((-105741/100000),[(1,5,7)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 7 5 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((105741/100000),[(0,5,9)]), ((-105741/100000),[(1,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 5 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((20164/15625),[(0,5,7)]), ((-20164/15625),[(1,5,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((20164/15625),[(0,5,9)]), ((-20164/15625),[(1,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,2,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,5,8) 6

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,4,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,4,9) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,5,9) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (3,8,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 8 1 2 3 5

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 3 1 4 7 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 0 1 3 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,2,3,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,3,4,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,3,4) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (1,5,9) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,4) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (3,4,7,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (0,3,4) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 6 1 2 3 5

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 0 6 2 3 4 5

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (0,4,7) 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨0,4,5,6,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (1,2,4) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,5,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 60, 55],⟨areaIndex (3,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 44, 39],⟨areaIndex (3,5,7),false,(576111/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 58, 73, 67, 20],⟨areaIndex (0,1,7),true,(841/8000)⟩⟩, .regular ⟨.polynomial 3,[77, 57, 74, 67, 21],⟨areaIndex (0,1,9),true,(94329/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 59, 64, 60, 21],⟨areaIndex (0,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[79, 49, 71, 58, 25],⟨areaIndex (1,2,5),true,(169179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 42, 47, 46, 8],⟨areaIndex (2,4,9),true,(60313/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 50, 55, 51, 19],⟨areaIndex (3,5,7),true,(43729/250000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 40, 49, 42, 11],⟨areaIndex (3,5,9),true,(341749/1000000)⟩⟩, .regular ⟨.polynomial 9,[68, 1, 65, 43, 26],⟨areaIndex (4,5,7),true,(128779/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 32, 65, 1, 23],⟨areaIndex (3,5,8),true,(5677/31250)⟩⟩, .regular ⟨.polynomial 11,[67, 33, 66, 34, 24],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (3,5,8),true,(5677/31250)⟩, ⟨areaIndex (4,5,7),true,(128779/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(341749/1000000)⟩, ⟨areaIndex (3,5,7),true,(43729/250000)⟩, ⟨areaIndex (2,4,9),true,(60313/500000)⟩,
   ⟨areaIndex (1,2,5),true,(169179/1000000)⟩, ⟨areaIndex (0,7,8),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(94329/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(841/8000)⟩, ⟨areaIndex (3,5,7),false,(576111/1000000)⟩, ⟨areaIndex (3,5,8),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 4, 68, 60, 17],⟨areaIndex (0,3,7),true,(12219/125000)⟩⟩, .regular ⟨.polynomial 13,[0, 36, 69, 43, 11],⟨areaIndex (0,7,9),true,(12781/100000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 39, 0, 4, 28],⟨areaIndex (5,7,9),true,(115841/1000000)⟩⟩, .regular ⟨.polynomial 15,[75, 37, 70, 44, 14],⟨areaIndex (0,8,9),true,(17021/100000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 38, 53, 45, 15],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 53, 71, 68, 21],⟨areaIndex (0,2,9),true,(19239/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 92, 73, 71, 78, 12, 35],⟨areaIndex (1,2,8),true,(125513/1000000)⟩⟩, .regular ⟨.polynomial 19,[41, 69, 48, 66, 10, 65, 18],⟨areaIndex (1,4,9),true,(14049/50000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 61, 5, 88, 74, 63, 22],⟨areaIndex (0,7,9),true,(91969/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 62, 46, 65, 48, 64, 24],⟨areaIndex (5,7,9),true,(40417/250000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 54, 44, 85, 6, 56, 35],⟨areaIndex (3,4,8),true,(135907/1000000)⟩⟩, .regular ⟨.polynomial 23,[67, 48, 59, 56, 64, 13, 23],⟨areaIndex (2,4,7),true,(12599/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(12599/100000)⟩, ⟨areaIndex (3,4,8),true,(135907/1000000)⟩, ⟨areaIndex (5,7,9),true,(40417/250000)⟩,
   ⟨areaIndex (0,7,9),true,(91969/500000)⟩, ⟨areaIndex (1,4,9),true,(14049/50000)⟩, ⟨areaIndex (1,2,8),true,(125513/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(19239/200000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩, ⟨areaIndex (0,8,9),true,(17021/100000)⟩,
   ⟨areaIndex (5,7,9),true,(115841/1000000)⟩, ⟨areaIndex (0,7,9),true,(12781/100000)⟩, ⟨areaIndex (0,3,7),true,(12219/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[77, 49, 67, 4, 72, 17, 25],⟨areaIndex (1,2,7),true,(31389/250000)⟩⟩, .regular ⟨.polynomial 25,[97, 13, 71, 81, 94, 15, 30],⟨areaIndex (0,4,8),true,(53587/500000)⟩⟩,
   .regular ⟨.polynomial 26,[94, 4, 69, 80, 13, 62, 26],⟨areaIndex (0,2,7),true,(190647/1000000)⟩⟩, .regular ⟨.polynomial 27,[70, 49, 58, 63, 69, 5, 27],⟨areaIndex (2,7,8),true,(49/500)⟩⟩,
   .regular ⟨.polynomial 28,[81, 53, 78, 63, 80, 58, 31],⟨areaIndex (1,7,9),true,(35547/250000)⟩⟩, .regular ⟨.polynomial 29,[63, 64, 69, 59, 73, 54, 32],⟨areaIndex (5,7,9),true,(18537/100000)⟩⟩,
   .regular ⟨.polynomial 30,[75, 52, 64, 13, 70, 59, 32],⟨areaIndex (4,8,9),true,(478/3125)⟩⟩, .regular ⟨.polynomial 31,[91, 5, 8],⟨areaIndex (0,3,4),true,(336081/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 11, 62],⟨areaIndex (0,3,9),true,(37469/100000)⟩⟩, .regular ⟨.polynomial 33,[7, 28, 59],⟨areaIndex (0,4,7),true,(151493/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 18, 3],⟨areaIndex (0,4,9),true,(53793/125000)⟩⟩, .regular ⟨.polynomial 35,[10, 83, 78],⟨areaIndex (1,2,3),true,(77889/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(77889/250000)⟩, ⟨areaIndex (0,4,9),true,(53793/125000)⟩, ⟨areaIndex (0,4,7),true,(151493/500000)⟩,
   ⟨areaIndex (0,3,9),true,(37469/100000)⟩, ⟨areaIndex (0,3,4),true,(336081/1000000)⟩, ⟨areaIndex (4,8,9),true,(478/3125)⟩,
   ⟨areaIndex (5,7,9),true,(18537/100000)⟩, ⟨areaIndex (1,7,9),true,(35547/250000)⟩, ⟨areaIndex (2,7,8),true,(49/500)⟩,
   ⟨areaIndex (0,2,7),true,(190647/1000000)⟩, ⟨areaIndex (0,4,8),true,(53587/500000)⟩, ⟨areaIndex (1,2,7),true,(31389/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[17, 82, 75],⟨areaIndex (1,2,4),true,(311513/1000000)⟩⟩, .regular ⟨.polynomial 37,[85, 8, 67],⟨areaIndex (1,3,9),true,(82047/250000)⟩⟩,
   .regular ⟨.polynomial 38,[81, 14, 71],⟨areaIndex (2,3,4),true,(31199/100000)⟩⟩, .regular ⟨.polynomial 39,[82, 11, 70],⟨areaIndex (2,3,8),true,(71/250)⟩⟩,
   .regular ⟨.polynomial 40,[77, 12, 28],⟨areaIndex (2,5,7),true,(73453/250000)⟩⟩, .regular ⟨.polynomial 41,[78, 24, 63],⟨areaIndex (2,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 72, 12],⟨areaIndex (3,5,9),true,(226643/500000)⟩⟩, .support 43 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (105741/100000)⟩ [99, 64] ⟨areaIndex (1,5,7),true,(23077/50000)⟩,
   .support 44 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (105741/100000)⟩ [98, 65] ⟨areaIndex (1,5,9),true,(23077/50000)⟩, .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [100, 66] ⟨areaIndex (1,5,8),true,(182403/1000000)⟩,
   .regular ⟨.polynomial 46,[10],⟨areaIndex (1,2,5),true,(77889/250000)⟩⟩, .regular ⟨.polynomial 47,[81],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(77889/250000)⟩, ⟨areaIndex (1,5,8),true,(182403/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(23077/50000)⟩, ⟨areaIndex (1,5,7),true,(23077/50000)⟩, ⟨areaIndex (3,5,9),true,(226643/500000)⟩,
   ⟨areaIndex (2,5,9),true,(144063/500000)⟩, ⟨areaIndex (2,5,7),true,(73453/250000)⟩, ⟨areaIndex (2,3,8),true,(71/250)⟩,
   ⟨areaIndex (2,3,4),true,(31199/100000)⟩, ⟨areaIndex (1,3,9),true,(82047/250000)⟩, ⟨areaIndex (1,2,4),true,(311513/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[9],⟨areaIndex (2,4,5),false,(68801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[69, 92, 36, 22, 108, 89, 83],⟨areaIndex (4,5,7),true,(148369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[67, 39, 105, 110, 17, 104],⟨areaIndex (0,8,9),true,(192107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[68, 40, 106, 111, 48, 99, 7],⟨areaIndex (1,7,8),true,(33611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[69, 41, 107, 112, 48, 14, 7],⟨areaIndex (1,8,9),true,(103631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[69, 83, 32, 40, 127, 17, 104],⟨areaIndex (1,2,7),true,(18009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[69, 82, 111, 112, 19, 108],⟨areaIndex (0,6,9),true,(175029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[68, 77, 4, 110, 23, 89, 87],⟨areaIndex (3,4,8),true,(88823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[69, 78, 5, 111, 118, 13],⟨areaIndex (3,5,8),true,(217021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[70, 79, 6, 112, 23, 7, 82],⟨areaIndex (4,7,8),true,(127273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[71, 80, 7, 113, 114, 28],⟨areaIndex (5,7,8),true,(132093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[71, 102, 107, 5, 69, 67],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (5,7,8),true,(132093/1000000)⟩, ⟨areaIndex (4,7,8),true,(127273/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(217021/1000000)⟩, ⟨areaIndex (3,4,8),true,(88823/500000)⟩, ⟨areaIndex (0,6,9),true,(175029/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(18009/125000)⟩, ⟨areaIndex (1,8,9),true,(103631/500000)⟩, ⟨areaIndex (1,7,8),true,(33611/250000)⟩,
   ⟨areaIndex (0,8,9),true,(192107/1000000)⟩, ⟨areaIndex (4,5,7),true,(148369/1000000)⟩, ⟨areaIndex (2,4,5),false,(68801/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[72, 103, 108, 6, 107, 100, 94],⟨areaIndex (4,5,7),true,(3963/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[68, 91, 32, 109, 130, 121, 10],⟨areaIndex (0,7,8),true,(106093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[68, 31, 9, 108, 132, 120, 7],⟨areaIndex (0,6,8),true,(101871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[3, 4, 11, 17, 114, 21, 98],⟨areaIndex (2,8,9),true,(124653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[67, 97, 40, 107, 75, 73],⟨areaIndex (1,4,7),false,(321073/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 57, 24, 108, 139, 138, 136],⟨areaIndex (0,1,7),true,(29587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 9, 103, 26, 140, 139, 137],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[19, 10, 104, 27, 107, 101],⟨areaIndex (4,5,8),true,(103511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[19, 0, 105, 107, 103, 93, 38],⟨areaIndex (7,8,9),true,(21097/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[70, 94, 99, 102, 137, 136, 51],⟨areaIndex (0,2,7),true,(14061/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[71, 95, 100, 103, 34, 33, 121],⟨areaIndex (1,2,7),true,(173629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[72, 96, 101, 104, 115, 111, 29],⟨areaIndex (2,5,7),true,(191151/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(191151/500000)⟩, ⟨areaIndex (1,2,7),true,(173629/1000000)⟩, ⟨areaIndex (0,2,7),true,(14061/62500)⟩,
   ⟨areaIndex (7,8,9),true,(21097/200000)⟩, ⟨areaIndex (4,5,8),true,(103511/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29587/250000)⟩, ⟨areaIndex (1,4,7),false,(321073/500000)⟩, ⟨areaIndex (2,8,9),true,(124653/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(101871/1000000)⟩, ⟨areaIndex (0,7,8),true,(106093/1000000)⟩, ⟨areaIndex (4,5,7),true,(3963/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[73, 97, 102, 105, 32, 111, 8],⟨areaIndex (2,7,8),true,(67037/500000)⟩⟩, .support 49 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (20164/15625)⟩ [129, 94] ⟨areaIndex (1,5,7),true,(251763/500000)⟩,
   .support 50 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (20164/15625)⟩ [128, 95] ⟨areaIndex (1,5,9),true,(251763/500000)⟩, .regular ⟨.polynomial 51,[106, 16],⟨areaIndex (2,3,5),true,(731943/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 63, 119],⟨areaIndex (0,2,3),true,(25983/62500)⟩⟩, .regular ⟨.polynomial 53,[134, 14, 101],⟨areaIndex (0,5,8),true,(287871/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 126, 121],⟨areaIndex (1,2,3),true,(359629/1000000)⟩⟩, .regular ⟨.polynomial 55,[125, 27, 21],⟨areaIndex (1,4,7),true,(354717/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[126, 27, 49],⟨areaIndex (1,4,9),true,(226611/500000)⟩⟩, .regular ⟨.polynomial 1,[33, 124, 9],⟨areaIndex (3,5,7),false,(215849/500000)⟩⟩,
   .regular ⟨.polynomial 57,[125, 9, 113],⟨areaIndex (2,3,8),true,(160037/500000)⟩⟩, .regular ⟨.polynomial 58,[120, 19, 105],⟨areaIndex (2,5,9),true,(310653/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(310653/1000000)⟩, ⟨areaIndex (2,3,8),true,(160037/500000)⟩, ⟨areaIndex (3,5,7),false,(215849/500000)⟩,
   ⟨areaIndex (1,4,9),true,(226611/500000)⟩, ⟨areaIndex (1,4,7),true,(354717/1000000)⟩, ⟨areaIndex (1,2,3),true,(359629/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(287871/1000000)⟩, ⟨areaIndex (0,2,3),true,(25983/62500)⟩, ⟨areaIndex (2,3,5),true,(731943/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(251763/500000)⟩, ⟨areaIndex (1,5,7),true,(251763/500000)⟩, ⟨areaIndex (2,7,8),true,(67037/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 59,[115, 114, 15],⟨areaIndex (3,8,9),true,(58297/200000)⟩⟩, .regular ⟨.polynomial 3,[159, 139, 156, 67, 103],⟨areaIndex (0,1,9),true,(11839/125000)⟩⟩,
   .regular ⟨.polynomial 7,[135, 129, 134, 10, 98],⟨areaIndex (3,5,7),true,(9/50)⟩⟩, .regular ⟨.polynomial 10,[149, 109, 9, 44, 100],⟨areaIndex (3,5,8),true,(22159/100000)⟩⟩,
   .regular ⟨.polynomial 11,[144, 110, 10, 58, 101],⟨areaIndex (5,7,8),true,(133961/1000000)⟩⟩, .regular ⟨.polynomial 12,[23, 2, 145, 137, 29],⟨areaIndex (0,3,7),true,(103581/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 18, 146, 133, 8],⟨areaIndex (0,2,7),true,(60309/250000)⟩⟩, .regular ⟨.polynomial 61,[139, 19, 17, 134, 9],⟨areaIndex (1,2,7),true,(11927/62500)⟩⟩,
   .regular ⟨.polynomial 17,[6, 8, 146, 143, 96],⟨areaIndex (0,2,9),true,(99483/1000000)⟩⟩, .regular ⟨.polynomial 62,[14, 15, 17, 26, 46, 153, 101],⟨areaIndex (0,2,8),true,(208493/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[150, 135, 64, 17, 148, 137, 46],⟨areaIndex (0,7,9),true,(45457/200000)⟩⟩, .regular ⟨.polynomial 63,[15, 136, 120, 16, 14, 138, 98],⟨areaIndex (1,7,9),true,(36691/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(36691/200000)⟩, ⟨areaIndex (0,7,9),true,(45457/200000)⟩, ⟨areaIndex (0,2,8),true,(208493/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(99483/1000000)⟩, ⟨areaIndex (1,2,7),true,(11927/62500)⟩, ⟨areaIndex (0,2,7),true,(60309/250000)⟩,
   ⟨areaIndex (0,3,7),true,(103581/1000000)⟩, ⟨areaIndex (5,7,8),true,(133961/1000000)⟩, ⟨areaIndex (3,5,8),true,(22159/100000)⟩,
   ⟨areaIndex (3,5,7),true,(9/50)⟩, ⟨areaIndex (0,1,9),true,(11839/125000)⟩, ⟨areaIndex (3,8,9),true,(58297/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[20, 121, 12, 129, 137, 35, 96],⟨areaIndex (2,4,7),true,(137349/1000000)⟩⟩, .regular ⟨.polynomial 25,[169, 8, 143, 153, 30, 36, 37],⟨areaIndex (0,4,8),true,(59923/500000)⟩⟩,
   .regular ⟨.polynomial 64,[171, 120, 158, 23, 31, 55, 111],⟨areaIndex (1,3,8),true,(123329/1000000)⟩⟩, .regular ⟨.polynomial 29,[133, 134, 139, 129, 23, 124, 102],⟨areaIndex (5,7,9),true,(47833/250000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 122, 134, 36, 140, 15, 52],⟨areaIndex (4,8,9),true,(10687/62500)⟩⟩, .regular ⟨.polynomial 65,[10, 11, 144],⟨areaIndex (0,2,3),true,(437817/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[162, 4, 46],⟨areaIndex (0,3,4),true,(97623/250000)⟩⟩, .regular ⟨.polynomial 32,[13, 8, 133],⟨areaIndex (0,3,9),true,(211933/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 42, 46],⟨areaIndex (0,4,7),true,(88303/250000)⟩⟩, .regular ⟨.polynomial 35,[13, 153, 148],⟨areaIndex (1,2,3),true,(5888/15625)⟩⟩,
   .regular ⟨.polynomial 66,[7, 152, 50],⟨areaIndex (1,3,4),true,(15759/40000)⟩⟩, .regular ⟨.polynomial 37,[155, 11, 137],⟨areaIndex (1,3,9),true,(73891/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(73891/200000)⟩, ⟨areaIndex (1,3,4),true,(15759/40000)⟩, ⟨areaIndex (1,2,3),true,(5888/15625)⟩,
   ⟨areaIndex (0,4,7),true,(88303/250000)⟩, ⟨areaIndex (0,3,9),true,(211933/500000)⟩, ⟨areaIndex (0,3,4),true,(97623/250000)⟩,
   ⟨areaIndex (0,2,3),true,(437817/1000000)⟩, ⟨areaIndex (4,8,9),true,(10687/62500)⟩, ⟨areaIndex (5,7,9),true,(47833/250000)⟩,
   ⟨areaIndex (1,3,8),true,(123329/1000000)⟩, ⟨areaIndex (0,4,8),true,(59923/500000)⟩, ⟨areaIndex (2,4,7),true,(137349/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[151, 11, 141],⟨areaIndex (2,3,4),true,(323349/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 139, 9],⟨areaIndex (3,5,9),true,(116083/250000)⟩⟩,
   .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [32, 131] ⟨areaIndex (1,5,8),true,(188203/1000000)⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (1,2,5),true,(5888/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[131, 151, 14, 18, 17, 147, 137],⟨areaIndex (7,8,9),true,(107567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[130, 25, 35, 173, 9, 167],⟨areaIndex (0,8,9),true,(211967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[131, 26, 36, 174, 48, 162, 40],⟨areaIndex (1,7,8),true,(3569/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[132, 27, 37, 175, 29, 7, 40],⟨areaIndex (1,8,9),true,(227771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[131, 144, 173, 174, 11, 172],⟨areaIndex (0,6,7),true,(81511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[130, 139, 3, 39, 14, 151, 149],⟨areaIndex (3,4,8),true,(18527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[131, 140, 4, 40, 13, 57, 143],⟨areaIndex (4,7,8),true,(68137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[132, 141, 5, 41, 175, 19],⟨areaIndex (5,7,8),true,(135911/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(135911/1000000)⟩, ⟨areaIndex (4,7,8),true,(68137/500000)⟩, ⟨areaIndex (3,4,8),true,(18527/100000)⟩,
   ⟨areaIndex (0,6,7),true,(81511/500000)⟩, ⟨areaIndex (1,8,9),true,(227771/1000000)⟩, ⟨areaIndex (1,7,8),true,(3569/25000)⟩,
   ⟨areaIndex (0,8,9),true,(211967/1000000)⟩, ⟨areaIndex (7,8,9),true,(107567/1000000)⟩, ⟨areaIndex (1,2,5),true,(5888/15625)⟩,
   ⟨areaIndex (1,5,8),true,(188203/1000000)⟩, ⟨areaIndex (3,5,9),true,(116083/250000)⟩, ⟨areaIndex (2,3,4),true,(323349/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[132, 163, 168, 28, 13, 11],⟨areaIndex (3,4,7),true,(769/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[128, 151, 25, 169, 54, 181, 7],⟨areaIndex (0,7,8),true,(109777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[57, 3, 7, 168, 192, 180, 5],⟨areaIndex (0,6,8),true,(103141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[63, 3, 8, 12, 174, 39, 158],⟨areaIndex (2,8,9),true,(32623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[127, 3, 27, 167, 135, 133],⟨areaIndex (1,4,7),false,(16027/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[77, 38, 53, 168, 199, 198, 196],⟨areaIndex (0,1,7),true,(125983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[78, 39, 54, 169, 20, 14],⟨areaIndex (1,2,7),true,(98737/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[128, 152, 157, 6, 51, 167, 43],⟨areaIndex (2,5,7),true,(403517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[129, 153, 158, 7, 45, 167, 4],⟨areaIndex (2,7,8),true,(71019/500000)⟩⟩, .regular ⟨.polynomial 51,[160, 9],⟨areaIndex (2,3,5),true,(735761/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[187, 7, 154],⟨areaIndex (0,5,8),true,(289141/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 179, 174],⟨areaIndex (1,2,3),true,(191737/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(191737/500000)⟩, ⟨areaIndex (0,5,8),true,(289141/1000000)⟩, ⟨areaIndex (2,3,5),true,(735761/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(71019/500000)⟩, ⟨areaIndex (2,5,7),true,(403517/1000000)⟩, ⟨areaIndex (1,2,7),true,(98737/500000)⟩,
   ⟨areaIndex (0,1,7),true,(125983/1000000)⟩, ⟨areaIndex (1,4,7),false,(16027/25000)⟩, ⟨areaIndex (2,8,9),true,(32623/250000)⟩,
   ⟨areaIndex (0,6,8),true,(103141/1000000)⟩, ⟨areaIndex (0,7,8),true,(109777/1000000)⟩, ⟨areaIndex (3,4,7),true,(769/8000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 67,[33, 178, 14],⟨areaIndex (1,3,4),true,(401599/1000000)⟩⟩, .regular ⟨.polynomial 55,[179, 18, 14],⟨areaIndex (1,4,7),true,(186017/500000)⟩⟩,
   .regular ⟨.polynomial 56,[180, 18, 33],⟨areaIndex (1,4,9),true,(491763/1000000)⟩⟩, .regular ⟨.polynomial 68,[24, 19, 157],⟨areaIndex (1,5,9),true,(254487/500000)⟩⟩,
   .regular ⟨.polynomial 69,[179, 39, 15],⟨areaIndex (2,3,4),true,(163237/500000)⟩⟩, .regular ⟨.polynomial 1,[89, 180, 9],⟨areaIndex (3,5,7),false,(410483/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[181, 9, 169],⟨areaIndex (2,3,8),true,(164019/500000)⟩⟩, .regular ⟨.polynomial 58,[176, 15, 161],⟨areaIndex (2,5,9),true,(79123/250000)⟩⟩,
   .regular ⟨.polynomial 59,[171, 170, 27],⟨areaIndex (3,8,9),true,(293567/1000000)⟩⟩, .regular ⟨.polynomial 3,[215, 195, 212, 48, 159],⟨areaIndex (0,1,9),true,(47553/500000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 14, 30, 185, 94],⟨areaIndex (1,2,7),true,(209243/1000000)⟩⟩, .regular ⟨.polynomial 71,[10, 186, 191, 6, 155],⟨areaIndex (3,4,7),true,(19513/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(19513/200000)⟩, ⟨areaIndex (1,2,7),true,(209243/1000000)⟩, ⟨areaIndex (0,1,9),true,(47553/500000)⟩,
   ⟨areaIndex (3,8,9),true,(293567/1000000)⟩, ⟨areaIndex (2,5,9),true,(79123/250000)⟩, ⟨areaIndex (2,3,8),true,(164019/500000)⟩,
   ⟨areaIndex (3,5,7),false,(410483/1000000)⟩, ⟨areaIndex (2,3,4),true,(163237/500000)⟩, ⟨areaIndex (1,5,9),true,(254487/500000)⟩,
   ⟨areaIndex (1,4,9),true,(491763/1000000)⟩, ⟨areaIndex (1,4,7),true,(186017/500000)⟩, ⟨areaIndex (1,3,4),true,(401599/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[193, 187, 192, 14, 156],⟨areaIndex (3,5,7),true,(5641/31250)⟩⟩, .regular ⟨.polynomial 10,[207, 167, 14, 35, 158],⟨areaIndex (3,5,8),true,(225873/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[202, 168, 15, 46, 159],⟨areaIndex (5,7,8),true,(136187/1000000)⟩⟩, .regular ⟨.polynomial 12,[21, 2, 203, 195, 87],⟨areaIndex (0,3,7),true,(105317/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 20, 204, 191, 10],⟨areaIndex (0,2,7),true,(65191/250000)⟩⟩, .regular ⟨.polynomial 17,[7, 9, 203, 200, 153],⟨areaIndex (0,2,9),true,(501/5000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 19, 20, 83, 38, 210, 158],⟨areaIndex (0,2,8),true,(111219/500000)⟩⟩, .regular ⟨.polynomial 20,[207, 192, 51, 49, 205, 194, 103],⟨areaIndex (0,7,9),true,(234677/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 193, 177, 20, 17, 195, 155],⟨areaIndex (1,7,9),true,(97989/500000)⟩⟩, .regular ⟨.polynomial 23,[23, 178, 13, 9, 194, 92, 153],⟨areaIndex (2,4,7),true,(14023/100000)⟩⟩,
   .regular ⟨.polynomial 25,[226, 7, 200, 210, 87, 93, 94],⟨areaIndex (0,4,8),true,(60111/500000)⟩⟩, .regular ⟨.polynomial 64,[228, 177, 215, 19, 88, 45, 168],⟨areaIndex (1,3,8),true,(31293/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(31293/250000)⟩, ⟨areaIndex (0,4,8),true,(60111/500000)⟩, ⟨areaIndex (2,4,7),true,(14023/100000)⟩,
   ⟨areaIndex (1,7,9),true,(97989/500000)⟩, ⟨areaIndex (0,7,9),true,(234677/1000000)⟩, ⟨areaIndex (0,2,8),true,(111219/500000)⟩,
   ⟨areaIndex (0,2,9),true,(501/5000)⟩, ⟨areaIndex (0,2,7),true,(65191/250000)⟩, ⟨areaIndex (0,3,7),true,(105317/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(136187/1000000)⟩, ⟨areaIndex (3,5,8),true,(225873/1000000)⟩, ⟨areaIndex (3,5,7),true,(5641/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[190, 191, 196, 186, 26, 181, 159],⟨areaIndex (5,7,9),true,(191931/1000000)⟩⟩, .regular ⟨.polynomial 30,[20, 179, 191, 33, 197, 16, 109],⟨areaIndex (4,8,9),true,(173977/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 10, 201],⟨areaIndex (0,2,3),true,(459081/1000000)⟩⟩, .regular ⟨.polynomial 31,[219, 4, 41],⟨areaIndex (0,3,4),true,(99623/250000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 8, 190],⟨areaIndex (0,3,9),true,(216497/500000)⟩⟩, .regular ⟨.polynomial 33,[6, 39, 42],⟨areaIndex (0,4,7),true,(366273/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 210, 205],⟨areaIndex (1,2,3),true,(395243/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 209, 45],⟨areaIndex (1,3,4),true,(201721/500000)⟩⟩,
   .regular ⟨.polynomial 37,[212, 11, 194],⟨areaIndex (1,3,9),true,(190989/500000)⟩⟩, .regular ⟨.polynomial 38,[208, 11, 21],⟨areaIndex (2,3,4),true,(66159/200000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 196, 191],⟨areaIndex (3,4,9),true,(56713/200000)⟩⟩, .regular ⟨.polynomial 42,[22, 197, 10],⟨areaIndex (3,5,9),true,(465443/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(465443/1000000)⟩, ⟨areaIndex (3,4,9),true,(56713/200000)⟩, ⟨areaIndex (2,3,4),true,(66159/200000)⟩,
   ⟨areaIndex (1,3,9),true,(190989/500000)⟩, ⟨areaIndex (1,3,4),true,(201721/500000)⟩, ⟨areaIndex (1,2,3),true,(395243/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(366273/1000000)⟩, ⟨areaIndex (0,3,9),true,(216497/500000)⟩, ⟨areaIndex (0,3,4),true,(99623/250000)⟩,
   ⟨areaIndex (0,2,3),true,(459081/1000000)⟩, ⟨areaIndex (4,8,9),true,(173977/1000000)⟩, ⟨areaIndex (5,7,9),true,(191931/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [37, 189] ⟨areaIndex (1,5,8),true,(189033/1000000)⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(395243/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4],⟨areaIndex (2,4,5),false,(133841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[190, 210, 16, 20, 19, 206, 196],⟨areaIndex (7,8,9),true,(108369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[189, 26, 41, 232, 11, 226],⟨areaIndex (0,8,9),true,(107789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[190, 27, 42, 233, 47, 221, 99],⟨areaIndex (1,7,8),true,(72421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[191, 28, 43, 234, 32, 9, 38],⟨areaIndex (1,8,9),true,(5827/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[190, 203, 232, 233, 13, 231],⟨areaIndex (0,6,7),true,(33011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[189, 198, 3, 45, 16, 210, 9],⟨areaIndex (3,4,8),true,(187883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[190, 199, 4, 46, 15, 116, 202],⟨areaIndex (4,7,8),true,(137923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[191, 200, 5, 47, 234, 21],⟨areaIndex (5,7,8),true,(2131/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[191, 222, 227, 36, 112, 28, 239],⟨areaIndex (0,7,8),true,(5571/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5571/50000)⟩, ⟨areaIndex (5,7,8),true,(2131/15625)⟩, ⟨areaIndex (4,7,8),true,(137923/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(187883/1000000)⟩, ⟨areaIndex (0,6,7),true,(33011/200000)⟩, ⟨areaIndex (1,8,9),true,(5827/25000)⟩,
   ⟨areaIndex (1,7,8),true,(72421/500000)⟩, ⟨areaIndex (0,8,9),true,(107789/500000)⟩, ⟨areaIndex (7,8,9),true,(108369/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(133841/200000)⟩, ⟨areaIndex (1,2,5),true,(395243/1000000)⟩, ⟨areaIndex (1,5,8),true,(189033/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[192, 223, 228, 37, 16, 14],⟨areaIndex (3,4,7),true,(98391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[56, 3, 7, 227, 251, 239, 5],⟨areaIndex (0,6,8),true,(25863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[122, 3, 8, 13, 233, 42, 217],⟨areaIndex (2,8,9),true,(132059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[186, 2, 29, 226, 194, 192],⟨areaIndex (1,4,7),false,(64081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[136, 39, 56, 227, 258, 257, 255],⟨areaIndex (0,1,7),true,(127813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[137, 40, 57, 228, 22, 15],⟨areaIndex (1,2,7),true,(108183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[187, 211, 216, 5, 56, 226, 46],⟨areaIndex (2,5,7),true,(203953/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[188, 212, 217, 6, 48, 226, 4],⟨areaIndex (2,7,8),true,(71991/500000)⟩⟩,
   .regular ⟨.polynomial 51,[219, 9],⟨areaIndex (2,3,5),true,(368117/500000)⟩⟩, .regular ⟨.polynomial 73,[249, 34, 12],⟨areaIndex (0,3,4),true,(80221/200000)⟩⟩,
   .regular ⟨.polynomial 53,[247, 8, 214],⟨areaIndex (0,5,8),true,(72363/250000)⟩⟩, .regular ⟨.polynomial 54,[5, 239, 234],⟨areaIndex (1,2,3),true,(201183/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(201183/500000)⟩, ⟨areaIndex (0,5,8),true,(72363/250000)⟩, ⟨areaIndex (0,3,4),true,(80221/200000)⟩,
   ⟨areaIndex (2,3,5),true,(368117/500000)⟩, ⟨areaIndex (2,7,8),true,(71991/500000)⟩, ⟨areaIndex (2,5,7),true,(203953/500000)⟩,
   ⟨areaIndex (1,2,7),true,(108183/500000)⟩, ⟨areaIndex (0,1,7),true,(127813/1000000)⟩, ⟨areaIndex (1,4,7),false,(64081/100000)⟩,
   ⟨areaIndex (2,8,9),true,(132059/1000000)⟩, ⟨areaIndex (0,6,8),true,(25863/250000)⟩, ⟨areaIndex (3,4,7),true,(98391/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[36, 238, 15],⟨areaIndex (1,3,4),true,(81211/200000)⟩⟩, .regular ⟨.polynomial 55,[239, 19, 15],⟨areaIndex (1,4,7),true,(75153/200000)⟩⟩,
   .regular ⟨.polynomial 56,[240, 19, 36],⟨areaIndex (1,4,9),true,(500057/1000000)⟩⟩, .regular ⟨.polynomial 68,[26, 20, 217],⟨areaIndex (1,5,9),true,(515113/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[239, 42, 15],⟨areaIndex (2,3,4),true,(331621/1000000)⟩⟩, .regular ⟨.polynomial 1,[149, 240, 10],⟨areaIndex (3,5,7),false,(203047/500000)⟩⟩,
   .regular ⟨.polynomial 57,[241, 10, 229],⟨areaIndex (2,3,8),true,(164991/500000)⟩⟩, .regular ⟨.polynomial 58,[236, 16, 221],⟨areaIndex (2,5,9),true,(318059/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[231, 230, 28],⟨areaIndex (3,8,9),true,(294369/1000000)⟩⟩, .regular ⟨.polynomial 3,[275, 255, 272, 51, 219],⟨areaIndex (0,1,9),true,(11899/125000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 259, 264, 260, 217],⟨areaIndex (0,3,6),true,(170477/1000000)⟩⟩, .regular ⟨.polynomial 70,[11, 16, 33, 246, 155],⟨areaIndex (1,2,7),true,(221483/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(221483/1000000)⟩, ⟨areaIndex (0,3,6),true,(170477/1000000)⟩, ⟨areaIndex (0,1,9),true,(11899/125000)⟩,
   ⟨areaIndex (3,8,9),true,(294369/1000000)⟩, ⟨areaIndex (2,5,9),true,(318059/1000000)⟩, ⟨areaIndex (2,3,8),true,(164991/500000)⟩,
   ⟨areaIndex (3,5,7),false,(203047/500000)⟩, ⟨areaIndex (2,3,4),true,(331621/1000000)⟩, ⟨areaIndex (1,5,9),true,(515113/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(500057/1000000)⟩, ⟨areaIndex (1,4,7),true,(75153/200000)⟩, ⟨areaIndex (1,3,4),true,(81211/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 71,[11, 247, 252, 7, 216],⟨areaIndex (3,4,7),true,(24713/250000)⟩⟩, .regular ⟨.polynomial 7,[254, 248, 253, 16, 217],⟨areaIndex (3,5,7),true,(7223/40000)⟩⟩,
   .regular ⟨.polynomial 10,[268, 228, 15, 38, 219],⟨areaIndex (3,5,8),true,(113201/500000)⟩⟩, .regular ⟨.polynomial 11,[263, 229, 16, 50, 220],⟨areaIndex (5,7,8),true,(34113/250000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 2, 264, 256, 148],⟨areaIndex (0,3,7),true,(4229/40000)⟩⟩, .regular ⟨.polynomial 60,[0, 22, 265, 252, 11],⟨areaIndex (0,2,7),true,(26513/100000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 10, 264, 261, 214],⟨areaIndex (0,2,9),true,(100387/1000000)⟩⟩, .regular ⟨.polynomial 75,[19, 268, 22, 281, 41, 8, 219],⟨areaIndex (0,2,6),true,(174989/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 269, 246, 0, 23, 270, 41],⟨areaIndex (0,3,6),true,(172719/1000000)⟩⟩, .regular ⟨.polynomial 62,[21, 22, 24, 146, 43, 273, 221],⟨areaIndex (0,2,8),true,(229859/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[270, 255, 57, 55, 268, 257, 166],⟨areaIndex (0,7,9),true,(119733/500000)⟩⟩, .regular ⟨.polynomial 63,[21, 256, 240, 23, 20, 258, 218],⟨areaIndex (1,7,9),true,(50209/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(50209/250000)⟩, ⟨areaIndex (0,7,9),true,(119733/500000)⟩, ⟨areaIndex (0,2,8),true,(229859/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(172719/1000000)⟩, ⟨areaIndex (0,2,6),true,(174989/1000000)⟩, ⟨areaIndex (0,2,9),true,(100387/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26513/100000)⟩, ⟨areaIndex (0,3,7),true,(4229/40000)⟩, ⟨areaIndex (5,7,8),true,(34113/250000)⟩,
   ⟨areaIndex (3,5,8),true,(113201/500000)⟩, ⟨areaIndex (3,5,7),true,(7223/40000)⟩, ⟨areaIndex (3,4,7),true,(24713/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[27, 241, 16, 11, 257, 155, 216],⟨areaIndex (2,4,7),true,(8811/62500)⟩⟩, .regular ⟨.polynomial 25,[289, 9, 263, 273, 150, 156, 157],⟨areaIndex (0,4,8),true,(120267/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[291, 240, 278, 22, 151, 50, 231],⟨areaIndex (1,3,8),true,(31487/250000)⟩⟩, .regular ⟨.polynomial 29,[253, 254, 259, 249, 30, 244, 222],⟨areaIndex (5,7,9),true,(96003/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 242, 254, 37, 260, 19, 172],⟨areaIndex (4,8,9),true,(175013/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 12, 264],⟨areaIndex (0,2,3),true,(92771/200000)⟩⟩,
   .regular ⟨.polynomial 31,[282, 4, 45],⟨areaIndex (0,3,4),true,(8023/20000)⟩⟩, .regular ⟨.polynomial 32,[14, 8, 253],⟨areaIndex (0,3,9),true,(438191/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 44, 46],⟨areaIndex (0,4,7),true,(36961/100000)⟩⟩, .regular ⟨.polynomial 35,[21, 273, 268],⟨areaIndex (1,2,3),true,(407483/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 272, 49],⟨areaIndex (1,3,4),true,(406831/1000000)⟩⟩, .regular ⟨.polynomial 37,[275, 11, 257],⟨areaIndex (1,3,9),true,(96709/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(96709/250000)⟩, ⟨areaIndex (1,3,4),true,(406831/1000000)⟩, ⟨areaIndex (1,2,3),true,(407483/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(36961/100000)⟩, ⟨areaIndex (0,3,9),true,(438191/1000000)⟩, ⟨areaIndex (0,3,4),true,(8023/20000)⟩,
   ⟨areaIndex (0,2,3),true,(92771/200000)⟩, ⟨areaIndex (4,8,9),true,(175013/1000000)⟩, ⟨areaIndex (5,7,9),true,(96003/500000)⟩,
   ⟨areaIndex (1,3,8),true,(31487/250000)⟩, ⟨areaIndex (0,4,8),true,(120267/1000000)⟩, ⟨areaIndex (2,4,7),true,(8811/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[271, 11, 23],⟨areaIndex (2,3,4),true,(83207/250000)⟩⟩, .regular ⟨.polynomial 72,[24, 259, 254],⟨areaIndex (3,4,9),true,(71213/250000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 260, 10],⟨areaIndex (3,5,9),true,(465581/1000000)⟩⟩, .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [40, 252] ⟨areaIndex (1,5,8),true,(47309/250000)⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(407483/1000000)⟩⟩, .regular ⟨.polynomial 48,[4],⟨areaIndex (2,4,5),false,(166793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[253, 273, 16, 20, 19, 269, 259],⟨areaIndex (7,8,9),true,(108889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[252, 28, 44, 295, 11, 289],⟨areaIndex (0,8,9),true,(1359/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[253, 29, 45, 296, 51, 284, 162],⟨areaIndex (1,7,8),true,(145333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[254, 30, 46, 297, 35, 9, 41],⟨areaIndex (1,8,9),true,(58869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[253, 266, 295, 296, 13, 294],⟨areaIndex (0,6,7),true,(82787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[252, 261, 3, 48, 16, 273, 9],⟨areaIndex (3,4,8),true,(37731/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(37731/200000)⟩, ⟨areaIndex (0,6,7),true,(82787/500000)⟩, ⟨areaIndex (1,8,9),true,(58869/250000)⟩,
   ⟨areaIndex (1,7,8),true,(145333/1000000)⟩, ⟨areaIndex (0,8,9),true,(1359/6250)⟩, ⟨areaIndex (7,8,9),true,(108889/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(166793/250000)⟩, ⟨areaIndex (1,2,5),true,(407483/1000000)⟩, ⟨areaIndex (1,5,8),true,(47309/250000)⟩,
   ⟨areaIndex (3,5,9),true,(465581/1000000)⟩, ⟨areaIndex (3,4,9),true,(71213/250000)⟩, ⟨areaIndex (2,3,4),true,(83207/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[253, 262, 4, 49, 15, 179, 265],⟨areaIndex (4,7,8),true,(69207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[254, 263, 5, 50, 297, 21],⟨areaIndex (5,7,8),true,(136477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[254, 285, 290, 38, 175, 28, 302],⟨areaIndex (0,7,8),true,(22483/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[255, 286, 291, 39, 16, 14],⟨areaIndex (3,4,7),true,(49559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[60, 3, 7, 290, 314, 302, 5],⟨areaIndex (0,6,8),true,(25883/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[185, 3, 8, 13, 296, 45, 280],⟨areaIndex (2,8,9),true,(66233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[249, 2, 29, 289, 257, 255],⟨areaIndex (1,4,7),false,(640739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[199, 41, 60, 290, 321, 320, 318],⟨areaIndex (0,1,7),true,(2003/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[200, 42, 61, 291, 22, 15],⟨areaIndex (1,2,7),true,(225039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[250, 274, 279, 5, 60, 289, 49],⟨areaIndex (2,5,7),true,(204491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[251, 275, 280, 6, 51, 289, 4],⟨areaIndex (2,7,8),true,(144477/1000000)⟩⟩, .regular ⟨.polynomial 51,[282, 9],⟨areaIndex (2,3,5),true,(736327/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(736327/1000000)⟩, ⟨areaIndex (2,7,8),true,(144477/1000000)⟩, ⟨areaIndex (2,5,7),true,(204491/500000)⟩,
   ⟨areaIndex (1,2,7),true,(225039/1000000)⟩, ⟨areaIndex (0,1,7),true,(2003/15625)⟩, ⟨areaIndex (1,4,7),false,(640739/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(66233/500000)⟩, ⟨areaIndex (0,6,8),true,(25883/250000)⟩, ⟨areaIndex (3,4,7),true,(49559/500000)⟩,
   ⟨areaIndex (0,7,8),true,(22483/200000)⟩, ⟨areaIndex (5,7,8),true,(136477/1000000)⟩, ⟨areaIndex (4,7,8),true,(69207/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[309, 7, 276],⟨areaIndex (0,5,8),true,(72383/250000)⟩⟩, .regular ⟨.polynomial 54,[4, 301, 296],⟨areaIndex (1,2,3),true,(411039/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[35, 300, 14],⟨areaIndex (1,3,4),true,(407603/1000000)⟩⟩, .regular ⟨.polynomial 55,[301, 18, 14],⟨areaIndex (1,4,7),true,(376747/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[302, 18, 35],⟨areaIndex (1,4,9),true,(503489/1000000)⟩⟩, .regular ⟨.polynomial 68,[25, 19, 279],⟨areaIndex (1,5,9),true,(32357/62500)⟩⟩,
   .regular ⟨.polynomial 69,[301, 41, 14],⟨areaIndex (2,3,4),true,(166547/500000)⟩⟩, .regular ⟨.polynomial 1,[211, 302, 9],⟨areaIndex (3,5,7),false,(202509/500000)⟩⟩,
   .regular ⟨.polynomial 57,[303, 9, 291],⟨areaIndex (2,3,8),true,(330477/1000000)⟩⟩, .regular ⟨.polynomial 58,[298, 15, 283],⟨areaIndex (2,5,9),true,(159233/500000)⟩⟩,
   .regular ⟨.polynomial 59,[293, 292, 27],⟨areaIndex (3,8,9),true,(294889/1000000)⟩⟩, .regular ⟨.polynomial 3,[337, 317, 334, 52, 281],⟨areaIndex (0,1,9),true,(47607/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(47607/500000)⟩, ⟨areaIndex (3,8,9),true,(294889/1000000)⟩, ⟨areaIndex (2,5,9),true,(159233/500000)⟩,
   ⟨areaIndex (2,3,8),true,(330477/1000000)⟩, ⟨areaIndex (3,5,7),false,(202509/500000)⟩, ⟨areaIndex (2,3,4),true,(166547/500000)⟩,
   ⟨areaIndex (1,5,9),true,(32357/62500)⟩, ⟨areaIndex (1,4,9),true,(503489/1000000)⟩, ⟨areaIndex (1,4,7),true,(376747/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(407603/1000000)⟩, ⟨areaIndex (1,2,3),true,(411039/1000000)⟩, ⟨areaIndex (0,5,8),true,(72383/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 70,[10, 14, 31, 307, 216],⟨areaIndex (1,2,7),true,(113563/500000)⟩⟩, .regular ⟨.polynomial 71,[10, 308, 313, 6, 277],⟨areaIndex (3,4,7),true,(99257/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[315, 309, 314, 14, 278],⟨areaIndex (3,5,7),true,(45147/250000)⟩⟩, .regular ⟨.polynomial 10,[329, 289, 14, 36, 280],⟨areaIndex (3,5,8),true,(22649/100000)⟩⟩,
   .regular ⟨.polynomial 11,[324, 290, 15, 48, 281],⟨areaIndex (5,7,8),true,(68247/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 2, 325, 317, 209],⟨areaIndex (0,3,7),true,(10581/100000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 20, 326, 313, 10],⟨areaIndex (0,2,7),true,(266201/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 9, 325, 322, 275],⟨areaIndex (0,2,9),true,(20087/200000)⟩⟩,
   .regular ⟨.polynomial 75,[18, 329, 20, 342, 39, 59, 280],⟨areaIndex (0,2,6),true,(178843/1000000)⟩⟩, .regular ⟨.polynomial 76,[14, 330, 307, 0, 21, 331, 39],⟨areaIndex (0,3,6),true,(87/500)⟩⟩,
   .regular ⟨.polynomial 62,[20, 21, 22, 207, 41, 334, 282],⟨areaIndex (0,2,8),true,(116793/500000)⟩⟩, .regular ⟨.polynomial 20,[331, 316, 55, 53, 329, 318, 227],⟨areaIndex (0,7,9),true,(120257/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(120257/500000)⟩, ⟨areaIndex (0,2,8),true,(116793/500000)⟩, ⟨areaIndex (0,3,6),true,(87/500)⟩,
   ⟨areaIndex (0,2,6),true,(178843/1000000)⟩, ⟨areaIndex (0,2,9),true,(20087/200000)⟩, ⟨areaIndex (0,2,7),true,(266201/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(10581/100000)⟩, ⟨areaIndex (5,7,8),true,(68247/500000)⟩, ⟨areaIndex (3,5,8),true,(22649/100000)⟩,
   ⟨areaIndex (3,5,7),true,(45147/250000)⟩, ⟨areaIndex (3,4,7),true,(99257/1000000)⟩, ⟨areaIndex (1,2,7),true,(113563/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 63,[20, 317, 301, 22, 19, 319, 279],⟨areaIndex (1,7,9),true,(50723/250000)⟩⟩, .regular ⟨.polynomial 23,[25, 302, 15, 11, 318, 216, 277],⟨areaIndex (2,4,7),true,(70597/500000)⟩⟩,
   .regular ⟨.polynomial 25,[350, 9, 324, 334, 211, 217, 218],⟨areaIndex (0,4,8),true,(60137/500000)⟩⟩, .regular ⟨.polynomial 64,[352, 301, 339, 21, 212, 48, 292],⟨areaIndex (1,3,8),true,(126239/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[314, 315, 320, 310, 28, 305, 283],⟨areaIndex (5,7,9),true,(9601/50000)⟩⟩, .regular ⟨.polynomial 30,[22, 303, 315, 35, 321, 18, 233],⟨areaIndex (4,8,9),true,(175431/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 12, 325],⟨areaIndex (0,2,3),true,(465011/1000000)⟩⟩, .regular ⟨.polynomial 31,[343, 4, 43],⟨areaIndex (0,3,4),true,(401929/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 8, 314],⟨areaIndex (0,3,9),true,(109831/250000)⟩⟩, .regular ⟨.polynomial 33,[6, 42, 44],⟨areaIndex (0,4,7),true,(371103/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 334, 329],⟨areaIndex (1,2,3),true,(206563/500000)⟩⟩, .regular ⟨.polynomial 66,[7, 333, 47],⟨areaIndex (1,3,4),true,(203947/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(203947/500000)⟩, ⟨areaIndex (1,2,3),true,(206563/500000)⟩, ⟨areaIndex (0,4,7),true,(371103/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(109831/250000)⟩, ⟨areaIndex (0,3,4),true,(401929/1000000)⟩, ⟨areaIndex (0,2,3),true,(465011/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(175431/1000000)⟩, ⟨areaIndex (5,7,9),true,(9601/50000)⟩, ⟨areaIndex (1,3,8),true,(126239/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(60137/500000)⟩, ⟨areaIndex (2,4,7),true,(70597/500000)⟩, ⟨areaIndex (1,7,9),true,(50723/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[336, 11, 318],⟨areaIndex (1,3,9),true,(97223/250000)⟩⟩, .regular ⟨.polynomial 38,[332, 11, 23],⟨areaIndex (2,3,4),true,(333451/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[24, 320, 315],⟨areaIndex (3,4,9),true,(285257/1000000)⟩⟩, .regular ⟨.polynomial 42,[24, 321, 10],⟨areaIndex (3,5,9),true,(58201/125000)⟩⟩,
   .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [39, 313] ⟨areaIndex (1,5,8),true,(189289/1000000)⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(206563/500000)⟩⟩,
   .regular ⟨.polynomial 48,[4],⟨areaIndex (2,4,5),false,(666549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[314, 334, 16, 20, 19, 330, 320],⟨areaIndex (7,8,9),true,(54501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[313, 28, 43, 356, 11, 350],⟨areaIndex (0,8,9),true,(54463/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[314, 29, 44, 357, 49, 345, 223],⟨areaIndex (1,7,8),true,(72717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[315, 30, 45, 358, 34, 9, 40],⟨areaIndex (1,8,9),true,(118233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[314, 327, 356, 357, 13, 355],⟨areaIndex (0,6,7),true,(165807/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(165807/1000000)⟩, ⟨areaIndex (1,8,9),true,(118233/500000)⟩, ⟨areaIndex (1,7,8),true,(72717/500000)⟩,
   ⟨areaIndex (0,8,9),true,(54463/250000)⟩, ⟨areaIndex (7,8,9),true,(54501/500000)⟩, ⟨areaIndex (2,4,5),false,(666549/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(206563/500000)⟩, ⟨areaIndex (1,5,8),true,(189289/1000000)⟩, ⟨areaIndex (3,5,9),true,(58201/125000)⟩,
   ⟨areaIndex (3,4,9),true,(285257/1000000)⟩, ⟨areaIndex (2,3,4),true,(333451/1000000)⟩, ⟨areaIndex (1,3,9),true,(97223/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[313, 322, 3, 47, 16, 334, 9],⟨areaIndex (3,4,8),true,(23611/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[314, 323, 4, 48, 15, 240, 326],⟨areaIndex (4,7,8),true,(138603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[315, 324, 5, 49, 358, 21],⟨areaIndex (5,7,8),true,(136499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[315, 346, 351, 38, 236, 28, 363],⟨areaIndex (0,7,8),true,(56457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[316, 347, 352, 39, 16, 14],⟨areaIndex (3,4,7),true,(6209/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[58, 3, 7, 351, 375, 363, 5],⟨areaIndex (0,6,8),true,(103567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[246, 3, 8, 13, 357, 44, 341],⟨areaIndex (2,8,9),true,(26513/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[310, 2, 29, 350, 318, 316],⟨areaIndex (1,4,7),false,(640719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[260, 41, 58, 351, 382, 381, 379],⟨areaIndex (0,1,7),true,(25657/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[261, 42, 59, 352, 22, 15],⟨areaIndex (1,2,7),true,(45729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[311, 335, 340, 5, 58, 350, 48],⟨areaIndex (2,5,7),true,(51157/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[312, 336, 341, 6, 50, 350, 4],⟨areaIndex (2,7,8),true,(28921/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(28921/200000)⟩, ⟨areaIndex (2,5,7),true,(51157/125000)⟩, ⟨areaIndex (1,2,7),true,(45729/200000)⟩,
   ⟨areaIndex (0,1,7),true,(25657/200000)⟩, ⟨areaIndex (1,4,7),false,(640719/1000000)⟩, ⟨areaIndex (2,8,9),true,(26513/200000)⟩,
   ⟨areaIndex (0,6,8),true,(103567/1000000)⟩, ⟨areaIndex (3,4,7),true,(6209/62500)⟩, ⟨areaIndex (0,7,8),true,(56457/500000)⟩,
   ⟨areaIndex (5,7,8),true,(136499/1000000)⟩, ⟨areaIndex (4,7,8),true,(138603/1000000)⟩, ⟨areaIndex (3,4,8),true,(23611/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 51,[343, 9],⟨areaIndex (2,3,5),true,(736349/1000000)⟩⟩, .regular ⟨.polynomial 77,[34, 9, 11],⟨areaIndex (0,4,7),true,(371791/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[371, 8, 338],⟨areaIndex (0,5,8),true,(289567/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 363, 358],⟨areaIndex (1,2,3),true,(82929/200000)⟩⟩,
   .regular ⟨.polynomial 67,[36, 362, 15],⟨areaIndex (1,3,4),true,(408127/1000000)⟩⟩, .regular ⟨.polynomial 55,[363, 19, 15],⟨areaIndex (1,4,7),true,(377037/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[364, 19, 36],⟨areaIndex (1,4,9),true,(504897/1000000)⟩⟩, .regular ⟨.polynomial 68,[26, 20, 341],⟨areaIndex (1,5,9),true,(103751/200000)⟩⟩,
   .regular ⟨.polynomial 69,[363, 42, 15],⟨areaIndex (2,3,4),true,(166769/500000)⟩⟩, .regular ⟨.polynomial 1,[273, 364, 10],⟨areaIndex (3,5,7),false,(50593/125000)⟩⟩,
   .regular ⟨.polynomial 57,[365, 10, 353],⟨areaIndex (2,3,8),true,(66121/200000)⟩⟩, .regular ⟨.polynomial 58,[360, 16, 345],⟨areaIndex (2,5,9),true,(63713/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(63713/200000)⟩, ⟨areaIndex (2,3,8),true,(66121/200000)⟩, ⟨areaIndex (3,5,7),false,(50593/125000)⟩,
   ⟨areaIndex (2,3,4),true,(166769/500000)⟩, ⟨areaIndex (1,5,9),true,(103751/200000)⟩, ⟨areaIndex (1,4,9),true,(504897/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(377037/1000000)⟩, ⟨areaIndex (1,3,4),true,(408127/1000000)⟩, ⟨areaIndex (1,2,3),true,(82929/200000)⟩,
   ⟨areaIndex (0,5,8),true,(289567/1000000)⟩, ⟨areaIndex (0,4,7),true,(371791/1000000)⟩, ⟨areaIndex (2,3,5),true,(736349/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 59,[355, 354, 28],⟨areaIndex (3,8,9),true,(147501/500000)⟩⟩, .regular ⟨.polynomial 3,[399, 379, 396, 53, 343],⟨areaIndex (0,1,9),true,(4761/50000)⟩⟩,
   .regular ⟨.polynomial 78,[384, 382, 12, 383, 341],⟨areaIndex (0,6,7),true,(82957/500000)⟩⟩, .regular ⟨.polynomial 70,[11, 16, 33, 370, 279],⟨areaIndex (1,2,7),true,(14341/62500)⟩⟩,
   .regular ⟨.polynomial 71,[11, 371, 376, 7, 340],⟨areaIndex (3,4,7),true,(99387/1000000)⟩⟩, .regular ⟨.polynomial 7,[378, 372, 377, 16, 341],⟨areaIndex (3,5,7),true,(180591/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[392, 352, 15, 38, 343],⟨areaIndex (3,5,8),true,(226517/1000000)⟩⟩, .regular ⟨.polynomial 11,[387, 353, 16, 50, 344],⟨areaIndex (5,7,8),true,(68253/500000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 2, 388, 380, 272],⟨areaIndex (0,3,7),true,(10583/100000)⟩⟩, .regular ⟨.polynomial 60,[0, 22, 389, 376, 11],⟨areaIndex (0,2,7),true,(266473/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 10, 388, 385, 338],⟨areaIndex (0,2,9),true,(100447/1000000)⟩⟩, .regular ⟨.polynomial 75,[19, 392, 22, 405, 41, 61, 343],⟨areaIndex (0,2,6),true,(90351/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(90351/500000)⟩, ⟨areaIndex (0,2,9),true,(100447/1000000)⟩, ⟨areaIndex (0,2,7),true,(266473/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(10583/100000)⟩, ⟨areaIndex (5,7,8),true,(68253/500000)⟩, ⟨areaIndex (3,5,8),true,(226517/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(180591/1000000)⟩, ⟨areaIndex (3,4,7),true,(99387/1000000)⟩, ⟨areaIndex (1,2,7),true,(14341/62500)⟩,
   ⟨areaIndex (0,6,7),true,(82957/500000)⟩, ⟨areaIndex (0,1,9),true,(4761/50000)⟩, ⟨areaIndex (3,8,9),true,(147501/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 76,[15, 393, 370, 0, 23, 394, 41],⟨areaIndex (0,3,6),true,(174487/1000000)⟩⟩, .regular ⟨.polynomial 62,[21, 22, 24, 270, 43, 397, 345],⟨areaIndex (0,2,8),true,(58797/250000)⟩⟩,
   .regular ⟨.polynomial 20,[394, 379, 57, 55, 392, 381, 290],⟨areaIndex (0,7,9),true,(120383/500000)⟩⟩, .regular ⟨.polynomial 63,[21, 380, 364, 23, 20, 382, 342],⟨areaIndex (1,7,9),true,(101863/500000)⟩⟩,
   .regular ⟨.polynomial 23,[27, 365, 16, 11, 381, 279, 340],⟨areaIndex (2,4,7),true,(7063/50000)⟩⟩, .regular ⟨.polynomial 25,[413, 9, 387, 397, 274, 280, 281],⟨areaIndex (0,4,8),true,(30069/250000)⟩⟩,
   .regular ⟨.polynomial 64,[415, 364, 402, 22, 275, 50, 355],⟨areaIndex (1,3,8),true,(7897/62500)⟩⟩, .regular ⟨.polynomial 29,[377, 378, 383, 373, 30, 368, 346],⟨areaIndex (5,7,9),true,(24003/125000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 366, 378, 37, 384, 19, 296],⟨areaIndex (4,8,9),true,(35107/200000)⟩⟩, .regular ⟨.polynomial 65,[11, 12, 388],⟨areaIndex (0,2,3),true,(465303/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[406, 4, 45],⟨areaIndex (0,3,4),true,(100541/250000)⟩⟩, .regular ⟨.polynomial 32,[14, 8, 377],⟨areaIndex (0,3,9),true,(109899/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(109899/250000)⟩, ⟨areaIndex (0,3,4),true,(100541/250000)⟩, ⟨areaIndex (0,2,3),true,(465303/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(35107/200000)⟩, ⟨areaIndex (5,7,9),true,(24003/125000)⟩, ⟨areaIndex (1,3,8),true,(7897/62500)⟩,
   ⟨areaIndex (0,4,8),true,(30069/250000)⟩, ⟨areaIndex (2,4,7),true,(7063/50000)⟩, ⟨areaIndex (1,7,9),true,(101863/500000)⟩,
   ⟨areaIndex (0,7,9),true,(120383/500000)⟩, ⟨areaIndex (0,2,8),true,(58797/250000)⟩, ⟨areaIndex (0,3,6),true,(174487/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[6, 44, 46],⟨areaIndex (0,4,7),true,(371793/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 397, 392],⟨areaIndex (1,2,3),true,(12983/31250)⟩⟩,
   .regular ⟨.polynomial 66,[7, 396, 49],⟨areaIndex (1,3,4),true,(5103/12500)⟩⟩, .regular ⟨.polynomial 37,[399, 11, 381],⟨areaIndex (1,3,9),true,(194863/500000)⟩⟩,
   .regular ⟨.polynomial 38,[395, 11, 23],⟨areaIndex (2,3,4),true,(333647/1000000)⟩⟩, .regular ⟨.polynomial 72,[24, 383, 378],⟨areaIndex (3,4,9),true,(285387/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 384, 10],⟨areaIndex (3,5,9),true,(93123/200000)⟩⟩, .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [40, 376] ⟨areaIndex (1,5,8),true,(2958/15625)⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(12983/31250)⟩⟩, .regular ⟨.polynomial 48,[4],⟨areaIndex (2,4,5),false,(666353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[377, 397, 16, 20, 19, 393, 383],⟨areaIndex (7,8,9),true,(10903/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[376, 28, 44, 419, 11, 413],⟨areaIndex (0,8,9),true,(217959/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(217959/1000000)⟩, ⟨areaIndex (7,8,9),true,(10903/100000)⟩, ⟨areaIndex (2,4,5),false,(666353/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12983/31250)⟩, ⟨areaIndex (1,5,8),true,(2958/15625)⟩, ⟨areaIndex (3,5,9),true,(93123/200000)⟩,
   ⟨areaIndex (3,4,9),true,(285387/1000000)⟩, ⟨areaIndex (2,3,4),true,(333647/1000000)⟩, ⟨areaIndex (1,3,9),true,(194863/500000)⟩,
   ⟨areaIndex (1,3,4),true,(5103/12500)⟩, ⟨areaIndex (1,2,3),true,(12983/31250)⟩, ⟨areaIndex (0,4,7),true,(371793/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[377, 29, 45, 420, 51, 408, 286],⟨areaIndex (1,7,8),true,(145459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[378, 30, 46, 421, 35, 9, 41],⟨areaIndex (1,8,9),true,(118433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[375, 384, 2, 47, 15, 396, 8],⟨areaIndex (3,4,8),true,(188963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[376, 385, 3, 48, 14, 302, 388],⟨areaIndex (4,7,8),true,(34671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[377, 386, 4, 49, 420, 20],⟨areaIndex (5,7,8),true,(34127/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[377, 408, 413, 37, 298, 27, 425],⟨areaIndex (0,7,8),true,(113129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[378, 409, 414, 38, 15, 13],⟨areaIndex (3,4,7),true,(99417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[59, 3, 6, 413, 437, 425, 40],⟨areaIndex (0,6,8),true,(103583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[308, 3, 7, 12, 419, 44, 403],⟨areaIndex (2,8,9),true,(132589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[321, 39, 58, 412, 443, 442, 440],⟨areaIndex (0,1,7),true,(32077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[322, 40, 59, 413, 388, 387],⟨areaIndex (0,5,7),false,(769139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[323, 41, 60, 414, 21, 14],⟨areaIndex (1,2,7),true,(11503/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11503/50000)⟩, ⟨areaIndex (0,5,7),false,(769139/1000000)⟩, ⟨areaIndex (0,1,7),true,(32077/250000)⟩,
   ⟨areaIndex (2,8,9),true,(132589/1000000)⟩, ⟨areaIndex (0,6,8),true,(103583/1000000)⟩, ⟨areaIndex (3,4,7),true,(99417/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113129/1000000)⟩, ⟨areaIndex (5,7,8),true,(34127/250000)⟩, ⟨areaIndex (4,7,8),true,(34671/250000)⟩,
   ⟨areaIndex (3,4,8),true,(188963/1000000)⟩, ⟨areaIndex (1,8,9),true,(118433/500000)⟩, ⟨areaIndex (1,7,8),true,(145459/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[373, 397, 402, 5, 59, 412, 48],⟨areaIndex (2,5,7),true,(409323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[374, 398, 403, 6, 50, 412, 4],⟨areaIndex (2,7,8),true,(144639/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[405, 9],⟨areaIndex (2,3,5),true,(368179/500000)⟩⟩, .regular ⟨.polynomial 53,[432, 7, 399],⟨areaIndex (0,5,8),true,(289583/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 424, 419],⟨areaIndex (1,2,3),true,(20803/50000)⟩⟩, .regular ⟨.polynomial 67,[34, 423, 14],⟨areaIndex (1,3,4),true,(81663/200000)⟩⟩,
   .regular ⟨.polynomial 55,[424, 17, 14],⟨areaIndex (1,4,7),true,(377143/1000000)⟩⟩, .regular ⟨.polynomial 56,[425, 17, 34],⟨areaIndex (1,4,9),true,(505401/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 18, 402],⟨areaIndex (1,5,9),true,(259589/500000)⟩⟩, .regular ⟨.polynomial 69,[424, 40, 14],⟨areaIndex (2,3,4),true,(333677/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[334, 425, 9],⟨areaIndex (3,5,7),false,(404677/1000000)⟩⟩, .regular ⟨.polynomial 57,[426, 9, 414],⟨areaIndex (2,3,8),true,(330639/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(330639/1000000)⟩, ⟨areaIndex (3,5,7),false,(404677/1000000)⟩, ⟨areaIndex (2,3,4),true,(333677/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(259589/500000)⟩, ⟨areaIndex (1,4,9),true,(505401/1000000)⟩, ⟨areaIndex (1,4,7),true,(377143/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(81663/200000)⟩, ⟨areaIndex (1,2,3),true,(20803/50000)⟩, ⟨areaIndex (0,5,8),true,(289583/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(368179/500000)⟩, ⟨areaIndex (2,7,8),true,(144639/1000000)⟩, ⟨areaIndex (2,5,7),true,(409323/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 58,[421, 15, 406],⟨areaIndex (2,5,9),true,(318589/1000000)⟩⟩, .regular ⟨.polynomial 59,[416, 415, 26],⟨areaIndex (3,8,9),true,(29503/100000)⟩⟩,
   .regular ⟨.polynomial 3,[460, 440, 457, 51, 404],⟨areaIndex (0,1,9),true,(47611/500000)⟩⟩, .regular ⟨.polynomial 70,[10, 14, 30, 430, 339],⟨areaIndex (1,2,7),true,(57591/250000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 431, 436, 6, 400],⟨areaIndex (3,4,7),true,(99431/1000000)⟩⟩, .regular ⟨.polynomial 7,[438, 432, 437, 14, 401],⟨areaIndex (3,5,7),true,(11287/62500)⟩⟩,
   .regular ⟨.polynomial 10,[452, 412, 14, 35, 403],⟨areaIndex (3,5,8),true,(7079/31250)⟩⟩, .regular ⟨.polynomial 11,[447, 413, 15, 47, 404],⟨areaIndex (5,7,8),true,(136511/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 2, 448, 440, 332],⟨areaIndex (0,3,7),true,(26459/250000)⟩⟩, .regular ⟨.polynomial 60,[0, 20, 449, 436, 10],⟨areaIndex (0,2,7),true,(266541/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[17, 451, 19, 464, 37, 57, 402],⟨areaIndex (0,2,6),true,(3629/20000)⟩⟩, .regular ⟨.polynomial 76,[13, 452, 429, 0, 20, 453, 37],⟨areaIndex (0,3,6),true,(21833/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(21833/125000)⟩, ⟨areaIndex (0,2,6),true,(3629/20000)⟩, ⟨areaIndex (0,2,7),true,(266541/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(26459/250000)⟩, ⟨areaIndex (5,7,8),true,(136511/1000000)⟩, ⟨areaIndex (3,5,8),true,(7079/31250)⟩,
   ⟨areaIndex (3,5,7),true,(11287/62500)⟩, ⟨areaIndex (3,4,7),true,(99431/1000000)⟩, ⟨areaIndex (1,2,7),true,(57591/250000)⟩,
   ⟨areaIndex (0,1,9),true,(47611/500000)⟩, ⟨areaIndex (3,8,9),true,(29503/100000)⟩, ⟨areaIndex (2,5,9),true,(318589/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 20,[452, 437, 52, 50, 450, 439, 348],⟨areaIndex (0,7,9),true,(24083/100000)⟩⟩, .regular ⟨.polynomial 63,[18, 438, 422, 20, 17, 440, 400],⟨areaIndex (1,7,9),true,(51011/250000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 423, 13, 9, 439, 337, 398],⟨areaIndex (2,4,7),true,(141281/1000000)⟩⟩, .regular ⟨.polynomial 25,[471, 7, 445, 455, 332, 338, 339],⟨areaIndex (0,4,8),true,(120277/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[473, 422, 460, 19, 333, 45, 413],⟨areaIndex (1,3,8),true,(63199/500000)⟩⟩, .regular ⟨.polynomial 29,[435, 436, 441, 431, 26, 426, 404],⟨areaIndex (5,7,9),true,(7681/40000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 424, 436, 33, 442, 16, 354],⟨areaIndex (4,8,9),true,(43891/250000)⟩⟩, .regular ⟨.polynomial 65,[9, 10, 446],⟨areaIndex (0,2,3),true,(465377/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[464, 4, 41],⟨areaIndex (0,3,4),true,(1257/3125)⟩⟩, .regular ⟨.polynomial 32,[12, 8, 435],⟨areaIndex (0,3,9),true,(219833/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 40, 42],⟨areaIndex (0,4,7),true,(37209/100000)⟩⟩, .regular ⟨.polynomial 35,[19, 455, 450],⟨areaIndex (1,2,3),true,(104091/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(104091/250000)⟩, ⟨areaIndex (0,4,7),true,(37209/100000)⟩, ⟨areaIndex (0,3,9),true,(219833/500000)⟩,
   ⟨areaIndex (0,3,4),true,(1257/3125)⟩, ⟨areaIndex (0,2,3),true,(465377/1000000)⟩, ⟨areaIndex (4,8,9),true,(43891/250000)⟩,
   ⟨areaIndex (5,7,9),true,(7681/40000)⟩, ⟨areaIndex (1,3,8),true,(63199/500000)⟩, ⟨areaIndex (0,4,8),true,(120277/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(141281/1000000)⟩, ⟨areaIndex (1,7,9),true,(51011/250000)⟩, ⟨areaIndex (0,7,9),true,(24083/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 66,[7, 454, 45],⟨areaIndex (1,3,4),true,(408361/1000000)⟩⟩, .regular ⟨.polynomial 37,[457, 11, 439],⟨areaIndex (1,3,9),true,(97511/250000)⟩⟩,
   .regular ⟨.polynomial 38,[453, 11, 21],⟨areaIndex (2,3,4),true,(20857/62500)⟩⟩, .regular ⟨.polynomial 72,[22, 441, 436],⟨areaIndex (3,4,9),true,(285431/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 442, 10],⟨areaIndex (3,5,9),true,(465617/1000000)⟩⟩, .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [37, 434] ⟨areaIndex (1,5,8),true,(94661/500000)⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(104091/250000)⟩⟩, .regular ⟨.polynomial 48,[4],⟨areaIndex (2,4,5),false,(41643/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[433, 25, 40, 476, 10, 470],⟨areaIndex (0,8,9),true,(21799/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[434, 26, 41, 477, 491, 9, 2],⟨areaIndex (1,2,8),true,(233561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[435, 27, 42, 478, 48, 466, 344],⟨areaIndex (1,7,8),true,(29093/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[436, 28, 43, 479, 32, 9, 38],⟨areaIndex (1,8,9),true,(237021/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(237021/1000000)⟩, ⟨areaIndex (1,7,8),true,(29093/200000)⟩, ⟨areaIndex (1,2,8),true,(233561/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(21799/100000)⟩, ⟨areaIndex (2,4,5),false,(41643/62500)⟩, ⟨areaIndex (1,2,5),true,(104091/250000)⟩,
   ⟨areaIndex (1,5,8),true,(94661/500000)⟩, ⟨areaIndex (3,5,9),true,(465617/1000000)⟩, ⟨areaIndex (3,4,9),true,(285431/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(20857/62500)⟩, ⟨areaIndex (1,3,9),true,(97511/250000)⟩, ⟨areaIndex (1,3,4),true,(408361/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[433, 442, 3, 44, 15, 454, 8],⟨areaIndex (3,4,8),true,(188989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[434, 443, 4, 45, 14, 360, 446],⟨areaIndex (4,7,8),true,(138717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[434, 465, 470, 34, 13, 11],⟨areaIndex (3,4,7),true,(49721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[434, 462, 469, 5, 493, 28, 481],⟨areaIndex (0,6,8),true,(103601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[364, 32, 5, 10, 475, 39, 459],⟨areaIndex (2,8,9),true,(26519/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[377, 35, 52, 468, 499, 498, 496],⟨areaIndex (0,1,7),true,(64157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[378, 36, 53, 469, 18, 11],⟨areaIndex (1,2,7),true,(115297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[428, 452, 457, 4, 52, 467, 42],⟨areaIndex (2,5,7),true,(409339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[429, 453, 458, 5, 44, 467, 3],⟨areaIndex (2,7,8),true,(144649/1000000)⟩⟩, .regular ⟨.polynomial 51,[460, 37],⟨areaIndex (2,3,5),true,(736361/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[490, 30, 9],⟨areaIndex (0,3,4),true,(201133/500000)⟩⟩, .regular ⟨.polynomial 53,[488, 7, 455],⟨areaIndex (0,5,8),true,(289601/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(289601/1000000)⟩, ⟨areaIndex (0,3,4),true,(201133/500000)⟩, ⟨areaIndex (2,3,5),true,(736361/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(144649/1000000)⟩, ⟨areaIndex (2,5,7),true,(409339/1000000)⟩, ⟨areaIndex (1,2,7),true,(115297/500000)⟩,
   ⟨areaIndex (0,1,7),true,(64157/500000)⟩, ⟨areaIndex (2,8,9),true,(26519/200000)⟩, ⟨areaIndex (0,6,8),true,(103601/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(49721/500000)⟩, ⟨areaIndex (4,7,8),true,(138717/1000000)⟩, ⟨areaIndex (3,4,8),true,(188989/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 54,[5, 480, 475],⟨areaIndex (1,2,3),true,(208297/500000)⟩⟩, .regular ⟨.polynomial 67,[32, 479, 12],⟨areaIndex (1,3,4),true,(408387/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[480, 15, 12],⟨areaIndex (1,4,7),true,(188591/500000)⟩⟩, .regular ⟨.polynomial 56,[481, 15, 32],⟨areaIndex (1,4,9),true,(101117/200000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 16, 458],⟨areaIndex (1,5,9),true,(519343/1000000)⟩⟩, .regular ⟨.polynomial 69,[480, 38, 14],⟨areaIndex (2,3,4),true,(333723/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[390, 481, 10],⟨areaIndex (3,5,7),false,(404661/1000000)⟩⟩, .regular ⟨.polynomial 57,[482, 10, 470],⟨areaIndex (2,3,8),true,(330649/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[477, 15, 462],⟨areaIndex (2,5,9),true,(63719/200000)⟩⟩, .regular ⟨.polynomial 70,[8, 13, 26, 484, 393],⟨areaIndex (1,2,7),true,(46141/200000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 485, 490, 4, 454],⟨areaIndex (3,4,7),true,(99447/1000000)⟩⟩, .regular ⟨.polynomial 10,[505, 465, 11, 30, 456],⟨areaIndex (3,5,8),true,(113269/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(113269/500000)⟩, ⟨areaIndex (3,4,7),true,(99447/1000000)⟩, ⟨areaIndex (1,2,7),true,(46141/200000)⟩,
   ⟨areaIndex (2,5,9),true,(63719/200000)⟩, ⟨areaIndex (2,3,8),true,(330649/1000000)⟩, ⟨areaIndex (3,5,7),false,(404661/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(333723/1000000)⟩, ⟨areaIndex (1,5,9),true,(519343/1000000)⟩, ⟨areaIndex (1,4,9),true,(101117/200000)⟩,
   ⟨areaIndex (1,4,7),true,(188591/500000)⟩, ⟨areaIndex (1,3,4),true,(408387/1000000)⟩, ⟨areaIndex (1,2,3),true,(208297/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 12,[18, 54, 500, 492, 384],⟨areaIndex (0,3,7),true,(105837/1000000)⟩⟩, .regular ⟨.polynomial 60,[0, 17, 501, 488, 6],⟨areaIndex (0,2,7),true,(66639/250000)⟩⟩,
   .regular ⟨.polynomial 75,[13, 503, 16, 516, 31, 50, 454],⟨areaIndex (0,2,6),true,(36347/200000)⟩⟩, .regular ⟨.polynomial 76,[9, 504, 481, 0, 17, 505, 31],⟨areaIndex (0,3,6),true,(174727/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[504, 489, 46, 44, 502, 491, 400],⟨areaIndex (0,7,9),true,(120423/500000)⟩⟩, .regular ⟨.polynomial 63,[14, 490, 474, 16, 13, 492, 452],⟨areaIndex (1,7,9),true,(204163/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 475, 9, 7, 491, 389, 450],⟨areaIndex (2,4,7),true,(17661/125000)⟩⟩, .regular ⟨.polynomial 64,[524, 473, 511, 14, 384, 38, 464],⟨areaIndex (1,3,8),true,(25283/200000)⟩⟩,
   .regular ⟨.polynomial 29,[486, 487, 492, 482, 22, 477, 455],⟨areaIndex (5,7,9),true,(96013/500000)⟩⟩, .regular ⟨.polynomial 65,[7, 8, 496],⟨areaIndex (0,2,3),true,(465393/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 5, 484],⟨areaIndex (0,3,9),true,(439683/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 503, 498],⟨areaIndex (1,2,3),true,(83341/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(83341/200000)⟩, ⟨areaIndex (0,3,9),true,(439683/1000000)⟩, ⟨areaIndex (0,2,3),true,(465393/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(96013/500000)⟩, ⟨areaIndex (1,3,8),true,(25283/200000)⟩, ⟨areaIndex (2,4,7),true,(17661/125000)⟩,
   ⟨areaIndex (1,7,9),true,(204163/1000000)⟩, ⟨areaIndex (0,7,9),true,(120423/500000)⟩, ⟨areaIndex (0,3,6),true,(174727/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(36347/200000)⟩, ⟨areaIndex (0,2,7),true,(66639/250000)⟩, ⟨areaIndex (0,3,7),true,(105837/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 66,[4, 502, 35],⟨areaIndex (1,3,4),true,(102101/250000)⟩⟩, .regular ⟨.polynomial 37,[505, 7, 487],⟨areaIndex (1,3,9),true,(390163/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[501, 7, 15],⟨areaIndex (2,3,4),true,(66747/200000)⟩⟩, .regular ⟨.polynomial 72,[16, 489, 484],⟨areaIndex (3,4,9),true,(285447/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[70, 490, 7],⟨areaIndex (3,5,9),true,(232809/500000)⟩⟩, .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [29, 482] ⟨areaIndex (1,5,8),true,(94667/500000)⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(83341/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[480, 19, 31, 523, 8, 517],⟨areaIndex (0,8,9),true,(43601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[481, 20, 32, 524, 538, 8, 1],⟨areaIndex (1,2,8),true,(58429/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[482, 21, 33, 525, 39, 513, 391],⟨areaIndex (1,7,8),true,(145467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[483, 22, 34, 526, 79, 8, 29],⟨areaIndex (1,8,9),true,(59271/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[480, 489, 3, 35, 36, 501, 7],⟨areaIndex (3,4,8),true,(189001/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(189001/1000000)⟩, ⟨areaIndex (1,8,9),true,(59271/250000)⟩, ⟨areaIndex (1,7,8),true,(145467/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(58429/250000)⟩, ⟨areaIndex (0,8,9),true,(43601/200000)⟩, ⟨areaIndex (1,2,5),true,(83341/200000)⟩,
   ⟨areaIndex (1,5,8),true,(94667/500000)⟩, ⟨areaIndex (3,5,9),true,(232809/500000)⟩, ⟨areaIndex (3,4,9),true,(285447/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(66747/200000)⟩, ⟨areaIndex (1,3,9),true,(390163/1000000)⟩, ⟨areaIndex (1,3,4),true,(102101/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[481, 490, 4, 36, 524, 15],⟨areaIndex (5,7,8),true,(34129/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[481, 512, 517, 27, 12, 10],⟨areaIndex (3,4,7),true,(1989/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[481, 509, 516, 5, 540, 23, 528],⟨areaIndex (0,6,8),true,(25909/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[411, 2, 5, 9, 522, 30, 506],⟨areaIndex (2,8,9),true,(33149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[424, 82, 44, 515, 546, 545, 543],⟨areaIndex (0,1,7),true,(25663/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[425, 83, 45, 516, 17, 10],⟨areaIndex (1,2,7),true,(23079/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[475, 499, 504, 4, 44, 514, 33],⟨areaIndex (2,5,7),true,(6396/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[476, 500, 505, 5, 35, 514, 3],⟨areaIndex (2,7,8),true,(36163/250000)⟩⟩,
   .regular ⟨.polynomial 51,[507, 7],⟨areaIndex (2,3,5),true,(368183/500000)⟩⟩, .regular ⟨.polynomial 53,[534, 6, 501],⟨areaIndex (0,5,8),true,(72409/250000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 526, 521],⟨areaIndex (1,2,3),true,(41679/100000)⟩⟩, .regular ⟨.polynomial 67,[27, 525, 11],⟨areaIndex (1,3,4),true,(12763/31250)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(12763/31250)⟩, ⟨areaIndex (1,2,3),true,(41679/100000)⟩, ⟨areaIndex (0,5,8),true,(72409/250000)⟩,
   ⟨areaIndex (2,3,5),true,(368183/500000)⟩, ⟨areaIndex (2,7,8),true,(36163/250000)⟩, ⟨areaIndex (2,5,7),true,(6396/15625)⟩,
   ⟨areaIndex (1,2,7),true,(23079/100000)⟩, ⟨areaIndex (0,1,7),true,(25663/200000)⟩, ⟨areaIndex (2,8,9),true,(33149/250000)⟩,
   ⟨areaIndex (0,6,8),true,(25909/250000)⟩, ⟨areaIndex (3,4,7),true,(1989/20000)⟩, ⟨areaIndex (5,7,8),true,(34129/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 68,[18, 13, 502],⟨areaIndex (1,5,9),true,(259709/500000)⟩⟩, .regular ⟨.polynomial 69,[524, 30, 11],⟨areaIndex (2,3,4),true,(166869/500000)⟩⟩,
   .regular ⟨.polynomial 1,[434, 525, 7],⟨areaIndex (3,5,7),false,(25291/62500)⟩⟩, .regular ⟨.polynomial 57,[526, 7, 514],⟨areaIndex (2,3,8),true,(82663/250000)⟩⟩,
   .regular ⟨.polynomial 58,[521, 12, 506],⟨areaIndex (2,5,9),true,(79649/250000)⟩⟩, .regular ⟨.polynomial 70,[6, 10, 22, 528, 437],⟨areaIndex (1,2,7),true,(230831/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[6, 529, 534, 4, 498],⟨areaIndex (3,4,7),true,(24863/250000)⟩⟩, .regular ⟨.polynomial 7,[536, 530, 535, 10, 499],⟨areaIndex (3,5,7),true,(180593/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[550, 510, 10, 27, 501],⟨areaIndex (3,5,8),true,(226557/1000000)⟩⟩, .regular ⟨.polynomial 11,[545, 511, 11, 36, 502],⟨areaIndex (5,7,8),true,(136523/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[45, 15, 546, 533, 7],⟨areaIndex (0,2,7),true,(266561/1000000)⟩⟩, .regular ⟨.polynomial 75,[12, 548, 14, 561, 28, 43, 499],⟨areaIndex (0,2,6),true,(2273/12500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(2273/12500)⟩, ⟨areaIndex (0,2,7),true,(266561/1000000)⟩, ⟨areaIndex (5,7,8),true,(136523/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(226557/1000000)⟩, ⟨areaIndex (3,5,7),true,(180593/1000000)⟩, ⟨areaIndex (3,4,7),true,(24863/250000)⟩,
   ⟨areaIndex (1,2,7),true,(230831/1000000)⟩, ⟨areaIndex (2,5,9),true,(79649/250000)⟩, ⟨areaIndex (2,3,8),true,(82663/250000)⟩,
   ⟨areaIndex (3,5,7),false,(25291/62500)⟩, ⟨areaIndex (2,3,4),true,(166869/500000)⟩, ⟨areaIndex (1,5,9),true,(259709/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 62,[13, 14, 15, 425, 29, 552, 500],⟨areaIndex (0,2,8),true,(118091/500000)⟩⟩, .regular ⟨.polynomial 20,[549, 534, 40, 39, 547, 536, 445],⟨areaIndex (0,7,9),true,(4817/20000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 519, 9, 7, 535, 433, 494],⟨areaIndex (2,4,7),true,(141291/1000000)⟩⟩, .regular ⟨.polynomial 25,[567, 5, 541, 551, 428, 434, 435],⟨areaIndex (0,4,8),true,(120279/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[569, 518, 556, 15, 429, 35, 509],⟨areaIndex (1,3,8),true,(126423/1000000)⟩⟩, .regular ⟨.polynomial 29,[531, 532, 537, 527, 20, 522, 500],⟨areaIndex (5,7,9),true,(192027/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 53, 541],⟨areaIndex (0,2,3),true,(232699/500000)⟩⟩, .regular ⟨.polynomial 31,[559, 3, 31],⟨areaIndex (0,3,4),true,(10057/25000)⟩⟩,
   .regular ⟨.polynomial 32,[55, 6, 530],⟨areaIndex (0,3,9),true,(439687/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 549, 544],⟨areaIndex (1,2,3),true,(416831/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[5, 548, 34],⟨areaIndex (1,3,4),true,(51053/125000)⟩⟩, .regular ⟨.polynomial 38,[546, 8, 16],⟨areaIndex (2,3,4),true,(333743/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(333743/1000000)⟩, ⟨areaIndex (1,3,4),true,(51053/125000)⟩, ⟨areaIndex (1,2,3),true,(416831/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(439687/1000000)⟩, ⟨areaIndex (0,3,4),true,(10057/25000)⟩, ⟨areaIndex (0,2,3),true,(232699/500000)⟩,
   ⟨areaIndex (5,7,9),true,(192027/1000000)⟩, ⟨areaIndex (1,3,8),true,(126423/1000000)⟩, ⟨areaIndex (0,4,8),true,(120279/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(141291/1000000)⟩, ⟨areaIndex (0,7,9),true,(4817/20000)⟩, ⟨areaIndex (0,2,8),true,(118091/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 72,[17, 534, 529],⟨areaIndex (3,4,9),true,(71363/250000)⟩⟩, .regular ⟨.polynomial 42,[17, 535, 7],⟨areaIndex (3,5,9),true,(23281/50000)⟩⟩,
   .support 45 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [28, 527] ⟨areaIndex (1,5,8),true,(189357/1000000)⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (1,2,5),true,(416831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[525, 19, 30, 568, 7, 562],⟨areaIndex (0,8,9),true,(27253/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[526, 20, 31, 569, 583, 7, 1],⟨areaIndex (1,2,8),true,(29223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[527, 21, 32, 570, 37, 558, 436],⟨areaIndex (1,7,8),true,(36367/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[524, 533, 2, 33, 11, 545, 6],⟨areaIndex (3,4,8),true,(47253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[525, 534, 3, 34, 568, 14],⟨areaIndex (5,7,8),true,(34131/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[525, 556, 561, 27, 446, 20, 573],⟨areaIndex (0,7,8),true,(56631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[526, 557, 562, 28, 11, 10],⟨areaIndex (3,4,7),true,(49727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[526, 554, 561, 5, 585, 23, 573],⟨areaIndex (0,6,8),true,(3239/31250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(3239/31250)⟩, ⟨areaIndex (3,4,7),true,(49727/500000)⟩, ⟨areaIndex (0,7,8),true,(56631/500000)⟩,
   ⟨areaIndex (5,7,8),true,(34131/250000)⟩, ⟨areaIndex (3,4,8),true,(47253/250000)⟩, ⟨areaIndex (1,7,8),true,(36367/250000)⟩,
   ⟨areaIndex (1,2,8),true,(29223/125000)⟩, ⟨areaIndex (0,8,9),true,(27253/125000)⟩, ⟨areaIndex (1,2,5),true,(416831/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(189357/1000000)⟩, ⟨areaIndex (3,5,9),true,(23281/50000)⟩, ⟨areaIndex (3,4,9),true,(71363/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[456, 3, 5, 9, 567, 31, 551],⟨areaIndex (2,8,9),true,(132597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[469, 29, 42, 560, 591, 590, 588],⟨areaIndex (0,1,7),true,(32079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[470, 30, 43, 561, 16, 10],⟨areaIndex (1,2,7),true,(115431/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[520, 544, 549, 4, 42, 559, 34],⟨areaIndex (2,5,7),true,(81869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[521, 545, 550, 5, 36, 559, 3],⟨areaIndex (2,7,8),true,(144653/1000000)⟩⟩, .regular ⟨.polynomial 51,[552, 8],⟨areaIndex (2,3,5),true,(368187/500000)⟩⟩,
   .regular ⟨.polynomial 53,[579, 6, 546],⟨areaIndex (0,5,8),true,(18103/62500)⟩⟩, .regular ⟨.polynomial 54,[4, 571, 566],⟨areaIndex (1,2,3),true,(208431/500000)⟩⟩,
   .regular ⟨.polynomial 79,[14, 570, 563],⟨areaIndex (1,2,4),true,(52473/125000)⟩⟩, .regular ⟨.polynomial 67,[28, 571, 13],⟨areaIndex (1,3,4),true,(81687/200000)⟩⟩,
   .regular ⟨.polynomial 69,[569, 31, 11],⟨areaIndex (2,3,4),true,(66749/200000)⟩⟩, .regular ⟨.polynomial 1,[479, 570, 7],⟨areaIndex (3,5,7),false,(80931/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(80931/200000)⟩, ⟨areaIndex (2,3,4),true,(66749/200000)⟩, ⟨areaIndex (1,3,4),true,(81687/200000)⟩,
   ⟨areaIndex (1,2,4),true,(52473/125000)⟩, ⟨areaIndex (1,2,3),true,(208431/500000)⟩, ⟨areaIndex (0,5,8),true,(18103/62500)⟩,
   ⟨areaIndex (2,3,5),true,(368187/500000)⟩, ⟨areaIndex (2,7,8),true,(144653/1000000)⟩, ⟨areaIndex (2,5,7),true,(81869/200000)⟩,
   ⟨areaIndex (1,2,7),true,(115431/500000)⟩, ⟨areaIndex (0,1,7),true,(32079/250000)⟩, ⟨areaIndex (2,8,9),true,(132597/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 57,[571, 7, 559],⟨areaIndex (2,3,8),true,(330653/1000000)⟩⟩, .regular ⟨.polynomial 70,[5, 9, 21, 572, 481],⟨areaIndex (1,2,7),true,(230877/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[4, 573, 578, 3, 542],⟨areaIndex (3,4,7),true,(1554/15625)⟩⟩, .regular ⟨.polynomial 7,[580, 574, 579, 9, 543],⟨areaIndex (3,5,7),true,(90297/500000)⟩⟩,
   .regular ⟨.polynomial 10,[594, 554, 9, 26, 545],⟨areaIndex (3,5,8),true,(56641/250000)⟩⟩, .regular ⟨.polynomial 11,[589, 555, 10, 35, 546],⟨areaIndex (5,7,8),true,(68263/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 2, 590, 582, 474],⟨areaIndex (0,3,7),true,(52919/500000)⟩⟩, .regular ⟨.polynomial 60,[0, 15, 591, 578, 7],⟨areaIndex (0,2,7),true,(266563/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 13, 14, 469, 28, 596, 544],⟨areaIndex (0,2,8),true,(236221/1000000)⟩⟩, .regular ⟨.polynomial 20,[593, 578, 39, 38, 591, 580, 489],⟨areaIndex (0,7,9),true,(60213/250000)⟩⟩,
   .regular ⟨.polynomial 29,[572, 573, 578, 568, 16, 563, 541],⟨areaIndex (5,7,9),true,(48007/250000)⟩⟩, .regular ⟨.polynomial 65,[3, 4, 582],⟨areaIndex (0,2,3),true,(465401/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(465401/1000000)⟩, ⟨areaIndex (5,7,9),true,(48007/250000)⟩, ⟨areaIndex (0,7,9),true,(60213/250000)⟩,
   ⟨areaIndex (0,2,8),true,(236221/1000000)⟩, ⟨areaIndex (0,2,7),true,(266563/1000000)⟩, ⟨areaIndex (0,3,7),true,(52919/500000)⟩,
   ⟨areaIndex (5,7,8),true,(68263/500000)⟩, ⟨areaIndex (3,5,8),true,(56641/250000)⟩, ⟨areaIndex (3,5,7),true,(90297/500000)⟩,
   ⟨areaIndex (3,4,7),true,(1554/15625)⟩, ⟨areaIndex (1,2,7),true,(230877/1000000)⟩, ⟨areaIndex (2,3,8),true,(330653/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 32,[5, 2, 570],⟨areaIndex (0,3,9),true,(43969/100000)⟩⟩, .regular ⟨.polynomial 80,[170, 27, 7],⟨areaIndex (0,5,8),false,(519351/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 590, 585],⟨areaIndex (1,2,3),true,(416877/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 573, 568],⟨areaIndex (3,4,9),true,(17841/62500)⟩⟩,
   .regular ⟨.polynomial 42,[12, 574, 5],⟨areaIndex (3,5,9),true,(232811/500000)⟩⟩, .regular ⟨.polynomial 46,[2],⟨areaIndex (1,2,5),true,(416877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[563, 13, 23, 606, 5, 600],⟨areaIndex (0,8,9),true,(218031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[562, 575, 604, 605, 621, 22, 1],⟨areaIndex (1,2,6),true,(19429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,2,3, false⟩,[6, 572, 32, 605, 8, 26, 19],⟨areaIndex (2,3,6),true,(54469/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[562, 571, 2, 26, 605, 10],⟨areaIndex (5,7,8),true,(136527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[562, 593, 598, 20, 483, 13, 610],⟨areaIndex (0,7,8),true,(113267/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(113267/1000000)⟩, ⟨areaIndex (5,7,8),true,(136527/1000000)⟩, ⟨areaIndex (2,3,6),true,(54469/125000)⟩,
   ⟨areaIndex (1,2,6),true,(19429/100000)⟩, ⟨areaIndex (0,8,9),true,(218031/1000000)⟩, ⟨areaIndex (1,2,5),true,(416877/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(232811/500000)⟩, ⟨areaIndex (3,4,9),true,(17841/62500)⟩, ⟨areaIndex (1,2,3),true,(416877/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(519351/1000000)⟩, ⟨areaIndex (0,3,9),true,(43969/100000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(43969/100000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(18103/62500)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(113267/1000000)⟩, ⟨areaIndex (0,7,9),true,(60213/250000)⟩,
   ⟨areaIndex (1,2,3),true,(416877/1000000)⟩, ⟨areaIndex (1,2,6),true,(19429/100000)⟩, ⟨areaIndex (2,3,6),true,(54469/125000)⟩,
   ⟨areaIndex (2,3,8),true,(330653/1000000)⟩, ⟨areaIndex (3,4,9),true,(17841/62500)⟩, ⟨areaIndex (3,5,9),true,(232811/500000)⟩,
   ⟨areaIndex (5,7,8),true,(136527/1000000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpStage0
