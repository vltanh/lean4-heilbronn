module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlmStage0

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,9) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(274736788521/500000000000)⟩, ⟨areaIndex (3,4,9),false,(100825331313/200000000000)⟩, ⟨areaIndex (2,3,5),false,(474055139/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(591881493/1000000000)⟩, ⟨areaIndex (1,5,9),false,(188905639769/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(349621186631/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(921835570709/2000000000000)⟩, ⟨areaIndex (0,2,8),false,(78509346273/125000000000)⟩, ⟨areaIndex (0,2,7),false,(75296954777/125000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(85726758497/100000000000)⟩, ⟨areaIndex (0,2,3),false,(2693146559/3200000000)⟩,
   ⟨areaIndex (0,1,9),false,(403247408287/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(890070542577/2000000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(1601512513/3200000000)⟩, ⟨areaIndex (0,1,3),false,(923239837/1600000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(41225842779/200000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(24886292167/200000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(14109132283/50000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩,
   ⟨areaIndex (1,3,4),true,(69386617/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(40846284347/400000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (921835570709/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (78509346273/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (75296954777/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (403247408287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (890070542577/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1601512513/3200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (923239837/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (41225842779/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (40846284347/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,6,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 2 1 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 2 1 3 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 2 3 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 4 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 1 2 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 4 0 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 3 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 6 0 2 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 8 0 2 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 3 4 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 4 1 5 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 8 0 2 3 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 9 1 2 3 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 0 1 3 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 2 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 1 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 6 8 0 1 2 3

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 6 8 0 1 3 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 6 8 0 2 4 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 0 2 3 4

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 1 2 3 4

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 8 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,3,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,1,4,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,6,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,2,3,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,3,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,4,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,5,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,5,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((1),[(0,1,8),(0,7,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,7)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((-1),[(0,7,9),(0,1,7)]), ((1023/1000),[(0,7,9)]), ((-1023/1000),[(1,7,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((1),[(0,1,8),(0,1,5)]), ((-1023/1000),[(0,1,8)]), ((-1023/1000),[(1,5,8)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 8) (c := 4) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-1),[(1,3,9),(3,8,9)]), ((20164/15625),[(1,3,9)]), ((-20164/15625),[(1,8,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 8)
        (c := 0) (d := 1) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms65 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-20164/15625),[(0,2,8)]), ((-20164/15625),[(0,8,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms66 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (0,1,4) 6

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,3,4) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,3,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (0,5,7) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (0,5,9) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (1,2,3) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,3,4) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,3,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (1,4,7) 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (1,4,9) 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (1,5,9) 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .fan (2,3,8) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (2,5,9) 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (3,8,9) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (5,6,7) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨1,0,2,3,8⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 1 4 0 5 7 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 4 5 6 7 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 3 1 4 7 9

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 5 9 0 1 4 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 5 9 0 1 7 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 8 9 0 1 2 3

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,2,4,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,5,8,9)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (3,4,7,9)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (5,6,8,9)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .fan (0,4,7) 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .fan (2,3,4) 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨2,0,1,3,6⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 2 5 1 3 8 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 5 9 0 3 6 8

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (1,3,5,8)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (1,5,8,9)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (4,6,8,9)

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .fan (0,2,5) 6

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .fan (3,5,9) 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 4 9 0 3 6 8

def clause109 : Clause := [(relation109.index facts false).getD []]

def terms110 : SignedPoly := [((1),[(1,2,3),(2,3,8)]), ((-20164/15625),[(1,2,3)]), ((20164/15625),[(1,2,8)])]

def clause110 : Clause := [(terms110.index facts).getD []]

theorem clause110_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause110).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms110 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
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
  norm_num [terms110,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation111 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 0 8 1 3 4 9

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 1 3 2 5 8 9

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .fan (4,6,7) 8

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 2 3 4 6 7 9

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (0,3,7,9)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (1,4,7,8)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .affine (3,4,6,8)

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .affine (3,6,7,9)

def clause120 : Clause := [(relation120.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   clause110_holds S hs,
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 80, 78],⟨areaIndex (2,3,6),false,(655609/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 40, 32],⟨areaIndex (3,4,7),false,(318127/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[91, 79, 87, 85, 21],⟨areaIndex (0,1,3),true,(64411/200000)⟩⟩, .regular ⟨.polynomial 2,[92, 80, 88, 86, 31],⟨areaIndex (0,2,8),true,(87637/250000)⟩⟩,
   .regular ⟨.polynomial 3,[86, 75, 84, 78, 23],⟨areaIndex (0,4,6),true,(29133/250000)⟩⟩, .regular ⟨.polynomial 4,[94, 57, 88, 72, 16],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 5,[88, 51, 0, 56, 26],⟨areaIndex (2,4,9),true,(123427/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 61, 90, 71, 18],⟨areaIndex (0,3,7),true,(136157/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 46, 85, 71, 23],⟨areaIndex (1,3,8),true,(29423/200000)⟩⟩, .regular ⟨.polynomial 8,[92, 51, 88, 61, 12],⟨areaIndex (0,3,9),true,(185487/500000)⟩⟩,
   .regular ⟨.polynomial 9,[75, 64, 74, 65, 21],⟨areaIndex (3,5,7),true,(43729/250000)⟩⟩, .regular ⟨.polynomial 10,[66, 53, 63, 55, 14],⟨areaIndex (3,5,9),true,(341749/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(341749/1000000)⟩, ⟨areaIndex (3,5,7),true,(43729/250000)⟩, ⟨areaIndex (0,3,9),true,(185487/500000)⟩,
   ⟨areaIndex (1,3,8),true,(29423/200000)⟩, ⟨areaIndex (0,3,7),true,(136157/1000000)⟩, ⟨areaIndex (2,4,9),true,(123427/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,4,6),true,(29133/250000)⟩, ⟨areaIndex (0,2,8),true,(87637/250000)⟩,
   ⟨areaIndex (0,1,3),true,(64411/200000)⟩, ⟨areaIndex (3,4,7),false,(318127/1000000)⟩, ⟨areaIndex (2,3,6),false,(655609/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[100, 61, 94, 71, 22],⟨areaIndex (0,4,8),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 12,[95, 44, 88, 6, 26],⟨areaIndex (2,4,7),true,(112457/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 0, 74, 68, 12],⟨areaIndex (1,2,7),true,(114437/1000000)⟩⟩, .regular ⟨.polynomial 14,[81, 9, 57, 104, 78, 97, 38],⟨areaIndex (1,4,9),true,(304371/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 10, 54, 105, 79, 12, 39],⟨areaIndex (1,8,9),true,(82737/500000)⟩⟩, .regular ⟨.polynomial 16,[60, 11, 48, 100, 56, 99, 18],⟨areaIndex (0,2,7),true,(27551/100000)⟩⟩,
   .regular ⟨.polynomial 17,[87, 95, 67, 15, 77, 101, 35],⟨areaIndex (1,2,8),true,(87379/500000)⟩⟩, .regular ⟨.polynomial 18,[50, 102, 64, 98, 12, 11, 34],⟨areaIndex (2,4,7),true,(136309/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[67, 10, 49, 103, 66, 97, 36],⟨areaIndex (2,8,9),true,(142011/1000000)⟩⟩, .regular ⟨.polynomial 20,[75, 106, 85, 17, 6, 98, 32],⟨areaIndex (0,7,8),true,(49849/500000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 18, 15, 99, 74, 9, 25],⟨areaIndex (0,8,9),true,(202959/1000000)⟩⟩, .regular ⟨.polynomial 22,[52, 111, 0, 85, 95, 82, 28],⟨areaIndex (0,5,8),true,(126951/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(126951/1000000)⟩, ⟨areaIndex (0,8,9),true,(202959/1000000)⟩, ⟨areaIndex (0,7,8),true,(49849/500000)⟩,
   ⟨areaIndex (2,8,9),true,(142011/1000000)⟩, ⟨areaIndex (2,4,7),true,(136309/1000000)⟩, ⟨areaIndex (1,2,8),true,(87379/500000)⟩,
   ⟨areaIndex (0,2,7),true,(27551/100000)⟩, ⟨areaIndex (1,8,9),true,(82737/500000)⟩, ⟨areaIndex (1,4,9),true,(304371/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114437/1000000)⟩, ⟨areaIndex (2,4,7),true,(112457/1000000)⟩, ⟨areaIndex (0,4,8),true,(116627/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[53, 90, 62, 86, 12, 83, 29],⟨areaIndex (3,5,8),true,(83019/500000)⟩⟩, .regular ⟨.polynomial 24,[108, 82, 78, 111, 102, 93, 44],⟨areaIndex (1,3,6),true,(39461/250000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 111, 102, 7, 107, 85, 48],⟨areaIndex (1,5,8),true,(178907/1000000)⟩⟩, .regular ⟨.polynomial 26,[64, 79, 58, 82, 62, 81, 30],⟨areaIndex (5,7,9),true,(32197/200000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 70, 57, 94, 11, 72, 32],⟨areaIndex (3,4,8),true,(103299/1000000)⟩⟩, .regular ⟨.polynomial 28,[112, 62, 107, 78, 109, 0, 28],⟨areaIndex (0,4,8),true,(126291/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[100, 61, 84, 14, 94, 23, 31],⟨areaIndex (1,2,7),true,(32597/250000)⟩⟩, .regular ⟨.polynomial 30,[28, 60, 108, 89, 116, 19, 43],⟨areaIndex (1,3,8),true,(171843/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 61, 10, 78, 28, 4, 44],⟨areaIndex (2,7,8),true,(62417/500000)⟩⟩, .regular ⟨.polynomial 32,[99, 62, 92, 21, 1, 68, 37],⟨areaIndex (3,4,8),true,(105311/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[123, 75, 104, 105, 117, 91, 62],⟨areaIndex (2,6,8),true,(5369/31250)⟩⟩, .regular ⟨.polynomial 34,[98, 106, 25, 92, 119, 76, 63],⟨areaIndex (6,8,9),true,(59873/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(59873/500000)⟩, ⟨areaIndex (2,6,8),true,(5369/31250)⟩, ⟨areaIndex (3,4,8),true,(105311/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(62417/500000)⟩, ⟨areaIndex (1,3,8),true,(171843/1000000)⟩, ⟨areaIndex (1,2,7),true,(32597/250000)⟩,
   ⟨areaIndex (0,4,8),true,(126291/1000000)⟩, ⟨areaIndex (3,4,8),true,(103299/1000000)⟩, ⟨areaIndex (5,7,9),true,(32197/200000)⟩,
   ⟨areaIndex (1,5,8),true,(178907/1000000)⟩, ⟨areaIndex (1,3,6),true,(39461/250000)⟩, ⟨areaIndex (3,5,8),true,(83019/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[87, 107, 112, 1, 117, 69, 58],⟨areaIndex (5,6,8),true,(4667/50000)⟩⟩, .regular ⟨.polynomial 36,[120, 68, 116, 82, 119, 76, 40],⟨areaIndex (0,7,9),true,(261929/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[108, 69, 104, 83, 107, 77, 41],⟨areaIndex (1,7,9),true,(35547/250000)⟩⟩, .regular ⟨.polynomial 38,[83, 84, 90, 78, 94, 70, 42],⟨areaIndex (5,7,9),true,(18537/100000)⟩⟩,
   .regular ⟨.polynomial 39,[96, 69, 84, 19, 91, 78, 42],⟨areaIndex (4,8,9),true,(19609/125000)⟩⟩, .regular ⟨.polynomial 40,[127, 119, 15],⟨areaIndex (0,1,3),true,(85961/250000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 37, 103],⟨areaIndex (0,1,4),true,(75633/250000)⟩⟩, .regular ⟨.polynomial 42,[123, 114, 8],⟨areaIndex (0,2,8),true,(22363/62500)⟩⟩,
   .regular ⟨.polynomial 43,[121, 20, 19],⟨areaIndex (0,3,5),true,(385989/1000000)⟩⟩, .regular ⟨.polynomial 44,[59, 15, 77],⟨areaIndex (0,7,8),false,(29997/62500)⟩⟩,
   .regular ⟨.polynomial 45,[16, 59, 5],⟨areaIndex (0,8,9),false,(298487/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 111, 101],⟨areaIndex (1,2,3),true,(79097/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(79097/250000)⟩, ⟨areaIndex (0,8,9),false,(298487/500000)⟩, ⟨areaIndex (0,7,8),false,(29997/62500)⟩,
   ⟨areaIndex (0,3,5),true,(385989/1000000)⟩, ⟨areaIndex (0,2,8),true,(22363/62500)⟩, ⟨areaIndex (0,1,4),true,(75633/250000)⟩,
   ⟨areaIndex (0,1,3),true,(85961/250000)⟩, ⟨areaIndex (4,8,9),true,(19609/125000)⟩, ⟨areaIndex (5,7,9),true,(18537/100000)⟩,
   ⟨areaIndex (1,7,9),true,(35547/250000)⟩, ⟨areaIndex (0,7,9),true,(261929/1000000)⟩, ⟨areaIndex (5,6,8),true,(4667/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[29, 107, 97],⟨areaIndex (1,2,4),true,(180379/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 108, 15],⟨areaIndex (1,3,4),true,(185077/500000)⟩⟩,
   .regular ⟨.polynomial 49,[114, 11, 89],⟨areaIndex (1,3,9),true,(82047/250000)⟩⟩, .regular ⟨.polynomial 50,[110, 34, 10],⟨areaIndex (1,4,9),true,(207673/500000)⟩⟩,
   .regular ⟨.polynomial 51,[106, 32, 95],⟨areaIndex (2,3,4),true,(322309/1000000)⟩⟩, .regular ⟨.polynomial 52,[107, 20, 93],⟨areaIndex (2,3,8),true,(155417/500000)⟩⟩,
   .regular ⟨.polynomial 53,[101, 33, 83],⟨areaIndex (2,5,9),true,(328011/1000000)⟩⟩, .regular ⟨.polynomial 54,[44, 94, 15],⟨areaIndex (3,5,9),true,(226643/500000)⟩⟩,
   .regular ⟨.polynomial 55,[82],⟨areaIndex (1,5,7),true,(389813/1000000)⟩⟩, .support 56 ⟨areaIndex (0,1,8), areaIndex (0,7,8), areaIndex (0,1,7), (1023/1000)⟩ [142, 11] ⟨areaIndex (0,1,7),true,(18513/125000)⟩,
   .support 57 ⟨areaIndex (0,7,9), areaIndex (0,1,7), areaIndex (1,7,9), (1023/1000)⟩ [20, 83] ⟨areaIndex (1,7,9),true,(73991/500000)⟩, .support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [144, 12] ⟨areaIndex (0,1,9),true,(29047/250000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(29047/250000)⟩, ⟨areaIndex (1,7,9),true,(73991/500000)⟩, ⟨areaIndex (0,1,7),true,(18513/125000)⟩,
   ⟨areaIndex (1,5,7),true,(389813/1000000)⟩, ⟨areaIndex (3,5,9),true,(226643/500000)⟩, ⟨areaIndex (2,5,9),true,(328011/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(155417/500000)⟩, ⟨areaIndex (2,3,4),true,(322309/1000000)⟩, ⟨areaIndex (1,4,9),true,(207673/500000)⟩,
   ⟨areaIndex (1,3,9),true,(82047/250000)⟩, ⟨areaIndex (1,3,4),true,(185077/500000)⟩, ⟨areaIndex (1,2,4),true,(180379/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 59 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [145, 85] ⟨areaIndex (0,7,8),true,(78813/500000)⟩, .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [146, 87] ⟨areaIndex (1,5,8),true,(182403/1000000)⟩,
   .support 61 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [104, 62] ⟨areaIndex (3,4,8),true,(129143/1000000)⟩, .regular ⟨.polynomial 62,[15],⟨areaIndex (1,2,5),true,(79097/250000)⟩⟩,
   .regular ⟨.polynomial 63,[108],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 6,3,9, false⟩,[93, 39, 143, 151, 80, 71],⟨areaIndex (3,6,9),false,(129373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[94, 40, 144, 152, 78, 70, 10],⟨areaIndex (5,6,9),false,(701627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,3,4, true⟩,[94, 128, 62, 153, 84, 75],⟨areaIndex (3,4,6),false,(580687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[91, 122, 60, 50, 89, 84],⟨areaIndex (0,5,7),false,(383009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[92, 123, 61, 51, 26, 79, 77],⟨areaIndex (1,4,7),false,(638529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[92, 119, 40, 26, 32, 115, 101],⟨areaIndex (7,8,9),true,(55663/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[90, 36, 142, 151, 153, 41],⟨areaIndex (0,4,6),true,(121461/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(121461/1000000)⟩, ⟨areaIndex (7,8,9),true,(55663/500000)⟩, ⟨areaIndex (1,4,7),false,(638529/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(383009/500000)⟩, ⟨areaIndex (3,4,6),false,(580687/1000000)⟩, ⟨areaIndex (5,6,9),false,(701627/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(129373/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(79097/250000)⟩,
   ⟨areaIndex (3,4,8),true,(129143/1000000)⟩, ⟨areaIndex (1,5,8),true,(182403/1000000)⟩, ⟨areaIndex (0,7,8),true,(78813/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[89, 9, 42, 149, 12, 21, 20],⟨areaIndex (1,8,9),true,(39081/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[89, 48, 49, 150, 15, 137, 16],⟨areaIndex (1,7,8),true,(67379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[89, 113, 36, 66, 163, 26, 141],⟨areaIndex (1,2,7),true,(83667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[6, 105, 14, 51, 69, 20, 120],⟨areaIndex (2,8,9),true,(142871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[88, 105, 53, 52, 102, 100],⟨areaIndex (0,1,8),false,(13973/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[88, 131, 141, 2, 35, 160],⟨areaIndex (0,3,7),true,(139077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[89, 132, 142, 3, 87, 85],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[90, 133, 143, 4, 141, 130, 123],⟨areaIndex (4,5,7),true,(3963/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[91, 134, 144, 5, 137, 45, 121],⟨areaIndex (6,7,8),true,(2589/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[85, 110, 8, 19, 31, 125, 123],⟨areaIndex (3,4,8),true,(9763/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,5, true⟩,[14, 115, 123, 0, 37, 158, 155],⟨areaIndex (0,5,8),true,(141383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, false⟩,[15, 116, 124, 1, 84, 17],⟨areaIndex (3,8,9),false,(260203/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(260203/500000)⟩, ⟨areaIndex (0,5,8),true,(141383/1000000)⟩, ⟨areaIndex (3,4,8),true,(9763/62500)⟩,
   ⟨areaIndex (6,7,8),true,(2589/25000)⟩, ⟨areaIndex (4,5,7),true,(3963/25000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (0,3,7),true,(139077/1000000)⟩, ⟨areaIndex (0,1,8),false,(13973/40000)⟩, ⟨areaIndex (2,8,9),true,(142871/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(83667/500000)⟩, ⟨areaIndex (1,7,8),true,(67379/500000)⟩, ⟨areaIndex (1,8,9),true,(39081/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[85, 115, 123, 127, 36, 35, 151],⟨areaIndex (1,2,7),true,(36721/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[86, 116, 124, 128, 140, 136, 30],⟨areaIndex (2,5,7),true,(407471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[87, 117, 125, 129, 32, 135, 10],⟨areaIndex (2,7,8),true,(28477/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[88, 118, 126, 130, 62, 123, 116],⟨areaIndex (5,7,8),true,(106473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[4, 17, 127, 128, 46, 173, 28],⟨areaIndex (0,1,7),true,(3031/15625)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 8,4,7, true⟩,[22, 53, 118, 52, 9, 123, 120],⟨areaIndex (4,7,8),true,(32209/250000)⟩⟩,
   .support 64 ⟨areaIndex (1,3,9), areaIndex (3,8,9), areaIndex (1,8,9), (20164/15625)⟩ [39, 6] ⟨areaIndex (1,8,9),true,(97921/500000)⟩, .support 65 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (20164/15625)⟩ [47, 109] ⟨areaIndex (0,8,9),true,(57503/250000)⟩,
   .regular ⟨.polynomial 66,[132, 4],⟨areaIndex (2,3,5),true,(706323/1000000)⟩⟩, .regular ⟨.polynomial 67,[179, 21, 154],⟨areaIndex (0,1,4),true,(307461/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[171, 64, 12],⟨areaIndex (0,3,4),true,(375499/1000000)⟩⟩, .regular ⟨.polynomial 69,[17, 57, 134],⟨areaIndex (0,3,9),true,(247003/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(247003/500000)⟩, ⟨areaIndex (0,3,4),true,(375499/1000000)⟩, ⟨areaIndex (0,1,4),true,(307461/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(706323/1000000)⟩, ⟨areaIndex (0,8,9),true,(57503/250000)⟩, ⟨areaIndex (1,8,9),true,(97921/500000)⟩,
   ⟨areaIndex (4,7,8),true,(32209/250000)⟩, ⟨areaIndex (0,1,7),true,(3031/15625)⟩, ⟨areaIndex (5,7,8),true,(106473/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28477/200000)⟩, ⟨areaIndex (2,5,7),true,(407471/1000000)⟩, ⟨areaIndex (1,2,7),true,(36721/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 70,[13, 35, 8],⟨areaIndex (0,5,7),true,(202741/500000)⟩⟩, .regular ⟨.polynomial 71,[14, 5, 126],⟨areaIndex (0,5,9),true,(92879/200000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 162, 152],⟨areaIndex (1,2,3),true,(73921/200000)⟩⟩, .regular ⟨.polynomial 73,[67, 158, 17],⟨areaIndex (1,3,4),true,(421051/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[164, 41, 139],⟨areaIndex (1,3,9),true,(166991/500000)⟩⟩, .regular ⟨.polynomial 75,[160, 27, 11],⟨areaIndex (1,4,7),true,(178297/500000)⟩⟩,
   .regular ⟨.polynomial 76,[161, 11, 61],⟨areaIndex (1,4,9),true,(222857/500000)⟩⟩, .regular ⟨.polynomial 77,[41, 12, 132],⟨areaIndex (1,5,9),true,(94249/200000)⟩⟩,
   .regular ⟨.polynomial 78,[158, 17, 144],⟨areaIndex (2,3,8),true,(65677/200000)⟩⟩, .regular ⟨.polynomial 79,[152, 29, 134],⟨areaIndex (2,5,9),true,(328871/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[146, 145, 35],⟨areaIndex (3,8,9),true,(148663/500000)⟩⟩, .regular ⟨.polynomial 81,[70, 19, 26],⟨areaIndex (5,6,7),true,(303373/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(303373/1000000)⟩, ⟨areaIndex (3,8,9),true,(148663/500000)⟩, ⟨areaIndex (2,5,9),true,(328871/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(65677/200000)⟩, ⟨areaIndex (1,5,9),true,(94249/200000)⟩, ⟨areaIndex (1,4,9),true,(222857/500000)⟩,
   ⟨areaIndex (1,4,7),true,(178297/500000)⟩, ⟨areaIndex (1,3,9),true,(166991/500000)⟩, ⟨areaIndex (1,3,4),true,(421051/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(73921/200000)⟩, ⟨areaIndex (0,5,9),true,(92879/200000)⟩, ⟨areaIndex (0,5,7),true,(202741/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 82,[193, 12, 48, 185, 136],⟨areaIndex (0,8,9),true,(51517/200000)⟩⟩, .regular ⟨.polynomial 83,[198, 77, 194, 10, 137],⟨areaIndex (1,2,8),true,(41281/200000)⟩⟩,
   .regular ⟨.polynomial 84,[193, 24, 191, 164, 45],⟨areaIndex (0,2,7),true,(340387/1000000)⟩⟩, .regular ⟨.polynomial 85,[12, 25, 47, 165, 46],⟨areaIndex (1,2,7),true,(99243/500000)⟩⟩,
   .regular ⟨.polynomial 86,[59, 6, 164, 163, 47],⟨areaIndex (2,4,9),true,(78569/500000)⟩⟩, .regular ⟨.polynomial 87,[13, 167, 177, 60, 124],⟨areaIndex (3,4,7),true,(49807/500000)⟩⟩,
   .regular ⟨.polynomial 9,[179, 168, 178, 21, 125],⟨areaIndex (3,5,7),true,(176567/1000000)⟩⟩, .regular ⟨.polynomial 88,[166, 59, 9, 159, 50],⟨areaIndex (4,5,9),true,(46001/200000)⟩⟩,
   .regular ⟨.polynomial 18,[147, 199, 161, 21, 3, 38, 131],⟨areaIndex (2,4,7),true,(1233/8000)⟩⟩, .regular ⟨.polynomial 19,[164, 21, 146, 200, 11, 194, 133],⟨areaIndex (2,8,9),true,(160281/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[21, 177, 30, 24, 57, 180, 48],⟨areaIndex (0,5,8),true,(11249/62500)⟩⟩, .regular ⟨.polynomial 23,[148, 19, 12, 181, 63, 178, 124],⟨areaIndex (3,5,8),true,(192131/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(192131/1000000)⟩, ⟨areaIndex (0,5,8),true,(11249/62500)⟩, ⟨areaIndex (2,8,9),true,(160281/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(1233/8000)⟩, ⟨areaIndex (4,5,9),true,(46001/200000)⟩, ⟨areaIndex (3,5,7),true,(176567/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(49807/500000)⟩, ⟨areaIndex (2,4,9),true,(78569/500000)⟩, ⟨areaIndex (1,2,7),true,(99243/500000)⟩,
   ⟨areaIndex (0,2,7),true,(340387/1000000)⟩, ⟨areaIndex (1,2,8),true,(41281/200000)⟩, ⟨areaIndex (0,8,9),true,(51517/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 90,[12, 179, 39, 182, 32, 181, 50],⟨areaIndex (5,6,8),true,(52729/500000)⟩⟩, .regular ⟨.polynomial 24,[204, 178, 16, 207, 198, 189, 140],⟨areaIndex (1,3,6),true,(41289/250000)⟩⟩,
   .regular ⟨.polynomial 25,[173, 207, 198, 12, 203, 181, 144],⟨areaIndex (1,5,8),true,(45669/250000)⟩⟩, .regular ⟨.polynomial 91,[21, 175, 154, 24, 20, 177, 126],⟨areaIndex (1,7,9),true,(92069/500000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 153, 201, 20, 209, 68, 136],⟨areaIndex (1,3,8),true,(28727/125000)⟩⟩, .regular ⟨.polynomial 92,[31, 154, 184, 27, 210, 9, 129],⟨areaIndex (0,4,8),true,(71969/500000)⟩⟩,
   .regular ⟨.polynomial 93,[37, 155, 65, 22, 211, 86, 138],⟨areaIndex (1,7,8),true,(32731/200000)⟩⟩, .regular ⟨.polynomial 31,[16, 156, 66, 21, 83, 87, 139],⟨areaIndex (2,7,8),true,(6809/40000)⟩⟩,
   .regular ⟨.polynomial 33,[217, 169, 29, 199, 211, 185, 156],⟨areaIndex (2,6,8),true,(186411/1000000)⟩⟩, .regular ⟨.polynomial 34,[28, 200, 33, 186, 69, 170, 157],⟨areaIndex (6,8,9),true,(76087/500000)⟩⟩,
   .regular ⟨.polynomial 36,[213, 161, 35, 175, 212, 169, 133],⟨areaIndex (0,7,9),true,(277091/1000000)⟩⟩, .regular ⟨.polynomial 38,[175, 176, 182, 170, 38, 162, 134],⟨areaIndex (5,7,9),true,(93653/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(93653/500000)⟩, ⟨areaIndex (0,7,9),true,(277091/1000000)⟩, ⟨areaIndex (6,8,9),true,(76087/500000)⟩,
   ⟨areaIndex (2,6,8),true,(186411/1000000)⟩, ⟨areaIndex (2,7,8),true,(6809/40000)⟩, ⟨areaIndex (1,7,8),true,(32731/200000)⟩,
   ⟨areaIndex (0,4,8),true,(71969/500000)⟩, ⟨areaIndex (1,3,8),true,(28727/125000)⟩, ⟨areaIndex (1,7,9),true,(92069/500000)⟩,
   ⟨areaIndex (1,5,8),true,(45669/250000)⟩, ⟨areaIndex (1,3,6),true,(41289/250000)⟩, ⟨areaIndex (5,6,8),true,(52729/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 94,[221, 25, 33, 23, 90, 14, 155],⟨areaIndex (1,8,9),true,(211461/1000000)⟩⟩, .regular ⟨.polynomial 39,[80, 162, 177, 15, 184, 26, 68],⟨areaIndex (4,8,9),true,(22279/125000)⟩⟩,
   .regular ⟨.polynomial 40,[220, 212, 12],⟨areaIndex (0,1,3),true,(87789/250000)⟩⟩, .regular ⟨.polynomial 95,[157, 9, 184],⟨areaIndex (0,2,8),false,(62033/100000)⟩⟩,
   .regular ⟨.polynomial 42,[216, 207, 7],⟨areaIndex (0,2,8),true,(372411/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 76, 47],⟨areaIndex (0,4,7),true,(269/625)⟩⟩,
   .regular ⟨.polynomial 45,[12, 151, 4],⟨areaIndex (0,8,9),false,(557967/1000000)⟩⟩, .regular ⟨.polynomial 96,[20, 30, 168],⟨areaIndex (0,5,9),true,(530569/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 204, 194],⟨areaIndex (1,2,3),true,(192243/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 200, 59],⟨areaIndex (1,3,4),true,(29939/62500)⟩⟩,
   .regular ⟨.polynomial 49,[206, 18, 181],⟨areaIndex (1,3,9),true,(185069/500000)⟩⟩, .regular ⟨.polynomial 50,[202, 10, 9],⟨areaIndex (1,4,9),true,(482693/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(482693/1000000)⟩, ⟨areaIndex (1,3,9),true,(185069/500000)⟩, ⟨areaIndex (1,3,4),true,(29939/62500)⟩,
   ⟨areaIndex (1,2,3),true,(192243/500000)⟩, ⟨areaIndex (0,5,9),true,(530569/1000000)⟩, ⟨areaIndex (0,8,9),false,(557967/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(269/625)⟩, ⟨areaIndex (0,2,8),true,(372411/1000000)⟩, ⟨areaIndex (0,2,8),false,(62033/100000)⟩,
   ⟨areaIndex (0,1,3),true,(87789/250000)⟩, ⟨areaIndex (4,8,9),true,(22279/125000)⟩, ⟨areaIndex (1,8,9),true,(211461/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[198, 27, 30],⟨areaIndex (2,3,4),true,(346739/1000000)⟩⟩, .regular ⟨.polynomial 52,[199, 17, 185],⟨areaIndex (2,3,8),true,(14249/40000)⟩⟩,
   .regular ⟨.polynomial 53,[193, 28, 175],⟨areaIndex (2,5,9),true,(346281/1000000)⟩⟩, .regular ⟨.polynomial 97,[33, 186, 178],⟨areaIndex (3,4,9),true,(142807/500000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 187, 16],⟨areaIndex (3,5,9),true,(456873/1000000)⟩⟩, .regular ⟨.polynomial 98,[28, 178, 19],⟨areaIndex (5,6,9),true,(43829/125000)⟩⟩,
   .support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [235, 11] ⟨areaIndex (0,1,9),true,(126827/1000000)⟩, .regular ⟨.polynomial 62,[10],⟨areaIndex (1,2,5),true,(192243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[75, 209, 223, 238, 235, 11, 6],⟨areaIndex (2,3,6),true,(453673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[176, 207, 75, 42, 59, 163, 161],⟨areaIndex (1,4,7),false,(316851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[176, 203, 28, 17, 23, 199, 185],⟨areaIndex (7,8,9),true,(11297/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[19, 26, 226, 235, 237, 29],⟨areaIndex (0,4,6),true,(125623/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(125623/1000000)⟩, ⟨areaIndex (7,8,9),true,(11297/100000)⟩, ⟨areaIndex (1,4,7),false,(316851/500000)⟩,
   ⟨areaIndex (2,3,6),true,(453673/1000000)⟩, ⟨areaIndex (1,2,5),true,(192243/500000)⟩, ⟨areaIndex (0,1,9),true,(126827/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(43829/125000)⟩, ⟨areaIndex (3,5,9),true,(456873/1000000)⟩, ⟨areaIndex (3,4,9),true,(142807/500000)⟩,
   ⟨areaIndex (2,5,9),true,(346281/1000000)⟩, ⟨areaIndex (2,3,8),true,(14249/40000)⟩, ⟨areaIndex (2,3,4),true,(346739/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[173, 74, 30, 233, 5, 13, 12],⟨areaIndex (1,8,9),true,(45133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[169, 186, 48, 38, 183, 181],⟨areaIndex (0,1,8),false,(8657/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[170, 187, 49, 39, 20, 78, 189],⟨areaIndex (4,7,8),true,(73913/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[170, 213, 223, 47, 24, 242],⟨areaIndex (0,3,7),true,(17507/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[171, 214, 224, 48, 18, 15],⟨areaIndex (3,4,7),true,(110657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[7, 2, 34, 220, 250, 183, 181],⟨areaIndex (0,2,8),false,(598189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[166, 191, 5, 39, 20, 206, 14],⟨areaIndex (3,4,8),true,(168261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[98, 48, 77, 217, 252, 28, 250],⟨areaIndex (0,1,7),true,(13061/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[99, 49, 78, 218, 23, 12],⟨areaIndex (1,2,7),true,(106077/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[166, 196, 204, 4, 72, 216, 18],⟨areaIndex (2,5,7),true,(210637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[167, 197, 205, 5, 46, 202, 195],⟨areaIndex (5,7,8),true,(111287/1000000)⟩⟩, .regular ⟨.polynomial 66,[207, 0],⟨areaIndex (2,3,5),true,(711137/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(711137/1000000)⟩, ⟨areaIndex (5,7,8),true,(111287/1000000)⟩, ⟨areaIndex (2,5,7),true,(210637/500000)⟩,
   ⟨areaIndex (1,2,7),true,(106077/500000)⟩, ⟨areaIndex (0,1,7),true,(13061/62500)⟩, ⟨areaIndex (3,4,8),true,(168261/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(598189/1000000)⟩, ⟨areaIndex (3,4,7),true,(110657/1000000)⟩, ⟨areaIndex (0,3,7),true,(17507/125000)⟩,
   ⟨areaIndex (4,7,8),true,(73913/500000)⟩, ⟨areaIndex (0,1,8),false,(8657/25000)⟩, ⟨areaIndex (1,8,9),true,(45133/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 67,[254, 12, 229],⟨areaIndex (0,1,4),true,(311623/1000000)⟩⟩, .regular ⟨.polynomial 68,[246, 43, 6],⟨areaIndex (0,3,4),true,(405199/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 39, 209],⟨areaIndex (0,3,9),true,(510147/1000000)⟩⟩, .regular ⟨.polynomial 99,[45, 110, 12],⟨areaIndex (0,4,7),true,(44939/100000)⟩⟩,
   .regular ⟨.polynomial 70,[53, 111, 5],⟨areaIndex (0,5,7),true,(448897/1000000)⟩⟩, .regular ⟨.polynomial 72,[8, 237, 227],⟨areaIndex (1,2,3),true,(199077/500000)⟩⟩,
   .regular ⟨.polynomial 73,[49, 233, 11],⟨areaIndex (1,3,4),true,(491077/1000000)⟩⟩, .regular ⟨.polynomial 75,[234, 48, 16],⟨areaIndex (1,4,7),true,(404481/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[235, 19, 42],⟨areaIndex (1,4,9),true,(496897/1000000)⟩⟩, .regular ⟨.polynomial 77,[54, 20, 206],⟨areaIndex (1,5,9),true,(501341/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[232, 61, 17],⟨areaIndex (2,3,4),true,(178891/500000)⟩⟩, .regular ⟨.polynomial 80,[219, 218, 24],⟨areaIndex (3,8,9),true,(29897/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(29897/100000)⟩, ⟨areaIndex (2,3,4),true,(178891/500000)⟩, ⟨areaIndex (1,5,9),true,(501341/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(496897/1000000)⟩, ⟨areaIndex (1,4,7),true,(404481/1000000)⟩, ⟨areaIndex (1,3,4),true,(491077/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(199077/500000)⟩, ⟨areaIndex (0,5,7),true,(448897/1000000)⟩, ⟨areaIndex (0,4,7),true,(44939/100000)⟩,
   ⟨areaIndex (0,3,9),true,(510147/1000000)⟩, ⟨areaIndex (0,3,4),true,(405199/1000000)⟩, ⟨areaIndex (0,1,4),true,(311623/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 82,[265, 9, 29, 257, 208],⟨areaIndex (0,8,9),true,(8347/31250)⟩⟩, .regular ⟨.polynomial 3,[263, 252, 261, 55, 19],⟨areaIndex (0,4,6),true,(130273/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[271, 57, 267, 8, 210],⟨areaIndex (1,2,8),true,(229553/1000000)⟩⟩, .regular ⟨.polynomial 101,[272, 30, 263, 9, 206],⟨areaIndex (1,2,6),true,(94129/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[267, 18, 265, 238, 119],⟨areaIndex (0,2,7),true,(350949/1000000)⟩⟩, .regular ⟨.polynomial 85,[11, 19, 33, 239, 120],⟨areaIndex (1,2,7),true,(112177/500000)⟩⟩,
   .regular ⟨.polynomial 86,[7, 39, 238, 237, 121],⟨areaIndex (2,4,9),true,(44217/250000)⟩⟩, .regular ⟨.polynomial 87,[12, 241, 251, 8, 198],⟨areaIndex (3,4,7),true,(113751/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[270, 219, 16, 1, 201],⟨areaIndex (2,4,7),true,(81819/500000)⟩⟩, .regular ⟨.polynomial 88,[240, 40, 42, 233, 124],⟨areaIndex (4,5,9),true,(3646/15625)⟩⟩,
   .regular ⟨.polynomial 19,[237, 19, 219, 273, 43, 267, 206],⟨areaIndex (2,8,9),true,(81913/500000)⟩⟩, .regular ⟨.polynomial 89,[18, 250, 24, 22, 130, 253, 37],⟨areaIndex (0,5,8),true,(190793/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(190793/1000000)⟩, ⟨areaIndex (2,8,9),true,(81913/500000)⟩, ⟨areaIndex (4,5,9),true,(3646/15625)⟩,
   ⟨areaIndex (2,4,7),true,(81819/500000)⟩, ⟨areaIndex (3,4,7),true,(113751/1000000)⟩, ⟨areaIndex (2,4,9),true,(44217/250000)⟩,
   ⟨areaIndex (1,2,7),true,(112177/500000)⟩, ⟨areaIndex (0,2,7),true,(350949/1000000)⟩, ⟨areaIndex (1,2,6),true,(94129/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(229553/1000000)⟩, ⟨areaIndex (0,4,6),true,(130273/1000000)⟩, ⟨areaIndex (0,8,9),true,(8347/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[221, 17, 12, 254, 43, 251, 197],⟨areaIndex (3,5,8),true,(25079/125000)⟩⟩, .regular ⟨.polynomial 24,[276, 250, 47, 279, 270, 9, 31],⟨areaIndex (1,3,6),true,(177911/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[245, 279, 270, 11, 275, 253, 216],⟨areaIndex (1,5,8),true,(92717/500000)⟩⟩, .regular ⟨.polynomial 91,[19, 247, 226, 21, 18, 249, 198],⟨areaIndex (1,7,9),true,(20419/100000)⟩⟩,
   .regular ⟨.polynomial 102,[71, 49, 16, 44, 53, 243, 131],⟨areaIndex (1,8,9),true,(252429/1000000)⟩⟩, .regular ⟨.polynomial 30,[62, 226, 274, 19, 282, 48, 209],⟨areaIndex (1,3,8),true,(117453/500000)⟩⟩,
   .regular ⟨.polynomial 92,[29, 227, 257, 58, 283, 8, 202],⟨areaIndex (0,4,8),true,(3037/20000)⟩⟩, .regular ⟨.polynomial 93,[35, 228, 138, 21, 284, 67, 211],⟨areaIndex (1,7,8),true,(171243/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 229, 139, 53, 63, 68, 212],⟨areaIndex (2,7,8),true,(89177/500000)⟩⟩, .regular ⟨.polynomial 103,[279, 230, 272, 52, 278, 51, 213],⟨areaIndex (3,6,8),true,(5947/62500)⟩⟩,
   .regular ⟨.polynomial 33,[291, 0, 28, 273, 285, 259, 230],⟨areaIndex (2,6,8),true,(191359/1000000)⟩⟩, .regular ⟨.polynomial 34,[60, 274, 32, 260, 52, 1, 231],⟨areaIndex (6,8,9),true,(16279/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(16279/100000)⟩, ⟨areaIndex (2,6,8),true,(191359/1000000)⟩, ⟨areaIndex (3,6,8),true,(5947/62500)⟩,
   ⟨areaIndex (2,7,8),true,(89177/500000)⟩, ⟨areaIndex (1,7,8),true,(171243/1000000)⟩, ⟨areaIndex (0,4,8),true,(3037/20000)⟩,
   ⟨areaIndex (1,3,8),true,(117453/500000)⟩, ⟨areaIndex (1,8,9),true,(252429/1000000)⟩, ⟨areaIndex (1,7,9),true,(20419/100000)⟩,
   ⟨areaIndex (1,5,8),true,(92717/500000)⟩, ⟨areaIndex (1,3,6),true,(177911/1000000)⟩, ⟨areaIndex (3,5,8),true,(25079/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[287, 235, 34, 249, 286, 243, 207],⟨areaIndex (0,7,9),true,(140879/500000)⟩⟩, .regular ⟨.polynomial 38,[249, 250, 256, 244, 37, 236, 208],⟨areaIndex (5,7,9),true,(94031/500000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 235, 250, 15, 257, 26, 141],⟨areaIndex (4,8,9),true,(36589/200000)⟩⟩, .regular ⟨.polynomial 40,[293, 285, 13],⟨areaIndex (0,1,3),true,(363911/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[294, 26, 269],⟨areaIndex (0,1,4),true,(316273/1000000)⟩⟩, .regular ⟨.polynomial 42,[289, 280, 6],⟨areaIndex (0,2,8),true,(377359/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[287, 18, 17],⟨areaIndex (0,3,5),true,(19377/40000)⟩⟩, .regular ⟨.polynomial 44,[12, 150, 52],⟨areaIndex (0,4,7),true,(228651/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 225, 5],⟨areaIndex (0,8,9),false,(272671/500000)⟩⟩, .regular ⟨.polynomial 96,[21, 32, 242],⟨areaIndex (0,5,9),true,(550897/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 278, 268],⟨areaIndex (1,2,3),true,(205177/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 274, 52],⟨areaIndex (1,3,4),true,(496167/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(496167/1000000)⟩, ⟨areaIndex (1,2,3),true,(205177/500000)⟩, ⟨areaIndex (0,5,9),true,(550897/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(272671/500000)⟩, ⟨areaIndex (0,4,7),true,(228651/500000)⟩, ⟨areaIndex (0,3,5),true,(19377/40000)⟩,
   ⟨areaIndex (0,2,8),true,(377359/1000000)⟩, ⟨areaIndex (0,1,4),true,(316273/1000000)⟩, ⟨areaIndex (0,1,3),true,(363911/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(36589/200000)⟩, ⟨areaIndex (5,7,9),true,(94031/500000)⟩, ⟨areaIndex (0,7,9),true,(140879/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 104,[18, 21, 23],⟨areaIndex (1,3,5),true,(155243/250000)⟩⟩, .regular ⟨.polynomial 49,[281, 21, 256],⟨areaIndex (1,3,9),true,(39019/100000)⟩⟩,
   .regular ⟨.polynomial 50,[277, 21, 11],⟨areaIndex (1,4,9),true,(264187/500000)⟩⟩, .regular ⟨.polynomial 105,[24, 22, 248],⟨areaIndex (1,5,9),true,(530863/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[274, 31, 32],⟨areaIndex (2,3,4),true,(370389/1000000)⟩⟩, .regular ⟨.polynomial 52,[275, 20, 261],⟨areaIndex (2,3,8),true,(182177/500000)⟩⟩,
   .regular ⟨.polynomial 53,[269, 31, 251],⟨areaIndex (2,5,9),true,(174913/500000)⟩⟩, .regular ⟨.polynomial 97,[35, 262, 254],⟨areaIndex (3,4,9),true,(299751/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[257, 17, 20],⟨areaIndex (4,6,9),true,(87747/200000)⟩⟩, .support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [310, 12] ⟨areaIndex (0,1,9),true,(13027/100000)⟩,
   .regular ⟨.polynomial 62,[11],⟨areaIndex (1,2,5),true,(205177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 6,0,5, true⟩,[255, 33, 305, 313, 314, 16],⟨areaIndex (0,5,6),true,(11633/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(11633/125000)⟩, ⟨areaIndex (1,2,5),true,(205177/500000)⟩, ⟨areaIndex (0,1,9),true,(13027/100000)⟩,
   ⟨areaIndex (4,6,9),true,(87747/200000)⟩, ⟨areaIndex (3,4,9),true,(299751/1000000)⟩, ⟨areaIndex (2,5,9),true,(174913/500000)⟩,
   ⟨areaIndex (2,3,8),true,(182177/500000)⟩, ⟨areaIndex (2,3,4),true,(370389/1000000)⟩, ⟨areaIndex (1,5,9),true,(530863/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(264187/500000)⟩, ⟨areaIndex (1,3,9),true,(39019/100000)⟩, ⟨areaIndex (1,3,5),true,(155243/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[70, 285, 299, 314, 311, 13, 6],⟨areaIndex (2,3,6),true,(11631/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[252, 283, 69, 44, 20, 239, 237],⟨areaIndex (1,4,7),false,(632031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[252, 279, 31, 20, 25, 275, 261],⟨areaIndex (7,8,9),true,(113477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[69, 28, 302, 311, 313, 32],⟨areaIndex (0,4,6),true,(131503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[244, 261, 51, 40, 258, 256],⟨areaIndex (0,1,8),false,(1383/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[245, 262, 52, 41, 21, 153, 264],⟨areaIndex (4,7,8),true,(75689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[245, 288, 298, 48, 26, 317],⟨areaIndex (0,3,7),true,(70883/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[246, 289, 299, 49, 19, 14],⟨areaIndex (3,4,7),true,(116123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[247, 290, 300, 50, 19, 68],⟨areaIndex (3,5,7),true,(17851/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[7, 3, 37, 296, 326, 259, 257],⟨areaIndex (0,2,8),false,(592163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[242, 267, 41, 43, 22, 282, 14],⟨areaIndex (3,4,8),true,(86643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[174, 2, 73, 293, 328, 31, 326],⟨areaIndex (0,1,7),true,(218829/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(218829/1000000)⟩, ⟨areaIndex (3,4,8),true,(86643/500000)⟩, ⟨areaIndex (0,2,8),false,(592163/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17851/100000)⟩, ⟨areaIndex (3,4,7),true,(116123/1000000)⟩, ⟨areaIndex (0,3,7),true,(70883/500000)⟩,
   ⟨areaIndex (4,7,8),true,(75689/500000)⟩, ⟨areaIndex (0,1,8),false,(1383/4000)⟩, ⟨areaIndex (0,4,6),true,(131503/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(113477/1000000)⟩, ⟨areaIndex (1,4,7),false,(632031/1000000)⟩, ⟨areaIndex (2,3,6),true,(11631/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[175, 3, 74, 294, 25, 13],⟨areaIndex (1,2,7),true,(7271/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[176, 48, 288, 19, 292, 285],⟨areaIndex (4,5,8),true,(48207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[243, 273, 281, 6, 74, 293, 19],⟨areaIndex (2,5,7),true,(424399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[244, 274, 282, 7, 50, 1, 272],⟨areaIndex (5,7,8),true,(22697/200000)⟩⟩,
   .regular ⟨.polynomial 66,[284, 0],⟨areaIndex (2,3,5),true,(142667/200000)⟩⟩, .regular ⟨.polynomial 67,[331, 13, 306],⟨areaIndex (0,1,4),true,(317503/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[326, 18, 294],⟨areaIndex (0,2,5),true,(34883/125000)⟩⟩, .regular ⟨.polynomial 68,[324, 48, 8],⟨areaIndex (0,3,4),true,(52267/125000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 43, 287],⟨areaIndex (0,3,9),true,(129131/250000)⟩⟩, .regular ⟨.polynomial 99,[50, 188, 15],⟨areaIndex (0,4,7),true,(230427/500000)⟩⟩,
   .regular ⟨.polynomial 70,[58, 189, 6],⟨areaIndex (0,5,7),true,(28869/62500)⟩⟩, .regular ⟨.polynomial 72,[10, 315, 305],⟨areaIndex (1,2,3),true,(26167/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(26167/62500)⟩, ⟨areaIndex (0,5,7),true,(28869/62500)⟩, ⟨areaIndex (0,4,7),true,(230427/500000)⟩,
   ⟨areaIndex (0,3,9),true,(129131/250000)⟩, ⟨areaIndex (0,3,4),true,(52267/125000)⟩, ⟨areaIndex (0,2,5),true,(34883/125000)⟩,
   ⟨areaIndex (0,1,4),true,(317503/1000000)⟩, ⟨areaIndex (2,3,5),true,(142667/200000)⟩, ⟨areaIndex (5,7,8),true,(22697/200000)⟩,
   ⟨areaIndex (2,5,7),true,(424399/1000000)⟩, ⟨areaIndex (4,5,8),true,(48207/500000)⟩, ⟨areaIndex (1,2,7),true,(7271/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 73,[54, 311, 13],⟨areaIndex (1,3,4),true,(62649/125000)⟩⟩, .regular ⟨.polynomial 75,[312, 53, 19],⟨areaIndex (1,4,7),true,(415621/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[308, 65, 18],⟨areaIndex (2,3,4),true,(372761/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 294, 286],⟨areaIndex (3,4,9),true,(302123/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[19, 295, 50],⟨areaIndex (3,5,9),true,(114893/250000)⟩⟩, .regular ⟨.polynomial 80,[297, 296, 26],⟨areaIndex (3,8,9),true,(299477/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[343, 9, 32, 335, 286],⟨areaIndex (0,8,9),true,(135371/500000)⟩⟩, .regular ⟨.polynomial 3,[341, 330, 339, 60, 21],⟨areaIndex (0,4,6),true,(132841/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[349, 62, 345, 8, 288],⟨areaIndex (1,2,8),true,(120147/500000)⟩⟩, .regular ⟨.polynomial 101,[350, 32, 341, 9, 284],⟨areaIndex (1,2,6),true,(48837/500000)⟩⟩,
   .regular ⟨.polynomial 84,[345, 19, 15, 316, 197],⟨areaIndex (0,2,7),true,(353347/1000000)⟩⟩, .regular ⟨.polynomial 85,[11, 20, 36, 317, 198],⟨areaIndex (1,2,7),true,(118989/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(118989/500000)⟩, ⟨areaIndex (0,2,7),true,(353347/1000000)⟩, ⟨areaIndex (1,2,6),true,(48837/500000)⟩,
   ⟨areaIndex (1,2,8),true,(120147/500000)⟩, ⟨areaIndex (0,4,6),true,(132841/1000000)⟩, ⟨areaIndex (0,8,9),true,(135371/500000)⟩,
   ⟨areaIndex (3,8,9),true,(299477/1000000)⟩, ⟨areaIndex (3,5,9),true,(114893/250000)⟩, ⟨areaIndex (3,4,9),true,(302123/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(372761/1000000)⟩, ⟨areaIndex (1,4,7),true,(415621/1000000)⟩, ⟨areaIndex (1,3,4),true,(62649/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 86,[9, 41, 316, 315, 199],⟨areaIndex (2,4,9),true,(184043/1000000)⟩⟩, .regular ⟨.polynomial 87,[12, 319, 329, 10, 276],⟨areaIndex (3,4,7),true,(58557/500000)⟩⟩,
   .regular ⟨.polynomial 12,[348, 297, 16, 1, 279],⟨areaIndex (2,4,7),true,(169699/1000000)⟩⟩, .regular ⟨.polynomial 88,[318, 10, 44, 311, 202],⟨areaIndex (4,5,9),true,(58719/250000)⟩⟩,
   .regular ⟨.polynomial 19,[315, 19, 297, 351, 45, 345, 284],⟨areaIndex (2,8,9),true,(82437/500000)⟩⟩, .regular ⟨.polynomial 89,[18, 328, 25, 23, 208, 331, 39],⟨areaIndex (0,5,8),true,(195351/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[299, 17, 12, 332, 13, 329, 275],⟨areaIndex (3,5,8),true,(25273/125000)⟩⟩, .regular ⟨.polynomial 24,[354, 328, 49, 357, 348, 9, 33],⟨areaIndex (1,3,6),true,(36311/200000)⟩⟩,
   .regular ⟨.polynomial 25,[323, 357, 348, 11, 25, 331, 294],⟨areaIndex (1,5,8),true,(1167/6250)⟩⟩, .regular ⟨.polynomial 91,[19, 325, 304, 21, 54, 327, 276],⟨areaIndex (1,7,9),true,(21411/100000)⟩⟩,
   .regular ⟨.polynomial 102,[76, 51, 16, 47, 56, 321, 209],⟨areaIndex (1,8,9),true,(266103/1000000)⟩⟩, .regular ⟨.polynomial 109,[353, 68, 346, 19, 352, 50, 288],⟨areaIndex (3,6,8),true,(97613/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(97613/1000000)⟩, ⟨areaIndex (1,8,9),true,(266103/1000000)⟩, ⟨areaIndex (1,7,9),true,(21411/100000)⟩,
   ⟨areaIndex (1,5,8),true,(1167/6250)⟩, ⟨areaIndex (1,3,6),true,(36311/200000)⟩, ⟨areaIndex (3,5,8),true,(25273/125000)⟩,
   ⟨areaIndex (0,5,8),true,(195351/1000000)⟩, ⟨areaIndex (2,8,9),true,(82437/500000)⟩, ⟨areaIndex (4,5,9),true,(58719/250000)⟩,
   ⟨areaIndex (2,4,7),true,(169699/1000000)⟩, ⟨areaIndex (3,4,7),true,(58557/500000)⟩, ⟨areaIndex (2,4,9),true,(184043/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[68, 305, 353, 56, 361, 19, 288],⟨areaIndex (1,3,8),true,(240229/1000000)⟩⟩, .regular ⟨.polynomial 92,[31, 306, 336, 63, 362, 9, 281],⟨areaIndex (0,4,8),true,(154883/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[38, 307, 217, 58, 363, 72, 290],⟨areaIndex (1,7,8),true,(177811/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 308, 218, 56, 69, 73, 291],⟨areaIndex (2,7,8),true,(180619/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[369, 4, 28, 351, 363, 337, 308],⟨areaIndex (2,6,8),true,(195063/1000000)⟩⟩, .regular ⟨.polynomial 34,[63, 352, 32, 338, 55, 5, 309],⟨areaIndex (6,8,9),true,(168173/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[365, 313, 34, 327, 364, 321, 285],⟨areaIndex (0,7,9),true,(283791/1000000)⟩⟩, .regular ⟨.polynomial 38,[327, 328, 334, 322, 38, 314, 286],⟨areaIndex (5,7,9),true,(23551/125000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 313, 328, 15, 335, 26, 219],⟨areaIndex (4,8,9),true,(23101/125000)⟩⟩, .regular ⟨.polynomial 40,[371, 363, 13],⟨areaIndex (0,1,3),true,(73511/200000)⟩⟩,
   .regular ⟨.polynomial 41,[372, 26, 347],⟨areaIndex (0,1,4),true,(318841/1000000)⟩⟩, .regular ⟨.polynomial 42,[367, 358, 6],⟨areaIndex (0,2,8),true,(381063/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(381063/1000000)⟩, ⟨areaIndex (0,1,4),true,(318841/1000000)⟩, ⟨areaIndex (0,1,3),true,(73511/200000)⟩,
   ⟨areaIndex (4,8,9),true,(23101/125000)⟩, ⟨areaIndex (5,7,9),true,(23551/125000)⟩, ⟨areaIndex (0,7,9),true,(283791/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(168173/1000000)⟩, ⟨areaIndex (2,6,8),true,(195063/1000000)⟩, ⟨areaIndex (2,7,8),true,(180619/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(177811/1000000)⟩, ⟨areaIndex (0,4,8),true,(154883/1000000)⟩, ⟨areaIndex (1,3,8),true,(240229/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[365, 18, 17],⟨areaIndex (0,3,5),true,(98107/200000)⟩⟩, .regular ⟨.polynomial 44,[11, 228, 55],⟨areaIndex (0,4,7),true,(463887/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 303, 5],⟨areaIndex (0,8,9),false,(270223/500000)⟩⟩, .regular ⟨.polynomial 96,[21, 32, 320],⟨areaIndex (0,5,9),true,(559093/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 356, 346],⟨areaIndex (1,2,3),true,(211989/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 352, 54],⟨areaIndex (1,3,4),true,(101303/200000)⟩⟩,
   .regular ⟨.polynomial 104,[17, 21, 23],⟨areaIndex (1,3,5),true,(629133/1000000)⟩⟩, .regular ⟨.polynomial 49,[359, 21, 334],⟨areaIndex (1,3,9),true,(40011/100000)⟩⟩,
   .regular ⟨.polynomial 50,[355, 21, 11],⟨areaIndex (1,4,9),true,(543911/1000000)⟩⟩, .regular ⟨.polynomial 105,[24, 22, 326],⟨areaIndex (1,5,9),true,(545823/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[352, 31, 32],⟨areaIndex (2,3,4),true,(379813/1000000)⟩⟩, .regular ⟨.polynomial 52,[353, 19, 339],⟨areaIndex (2,3,8),true,(366619/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(366619/1000000)⟩, ⟨areaIndex (2,3,4),true,(379813/1000000)⟩, ⟨areaIndex (1,5,9),true,(545823/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(543911/1000000)⟩, ⟨areaIndex (1,3,9),true,(40011/100000)⟩, ⟨areaIndex (1,3,5),true,(629133/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(101303/200000)⟩, ⟨areaIndex (1,2,3),true,(211989/500000)⟩, ⟨areaIndex (0,5,9),true,(559093/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(270223/500000)⟩, ⟨areaIndex (0,4,7),true,(463887/1000000)⟩, ⟨areaIndex (0,3,5),true,(98107/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[347, 31, 329],⟨areaIndex (2,5,9),true,(175437/500000)⟩⟩, .regular ⟨.polynomial 97,[35, 340, 332],⟨areaIndex (3,4,9),true,(151557/500000)⟩⟩,
   .regular ⟨.polynomial 106,[335, 17, 20],⟨areaIndex (4,6,9),true,(445981/1000000)⟩⟩, .support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [388, 12] ⟨areaIndex (0,1,9),true,(26321/200000)⟩,
   .regular ⟨.polynomial 62,[11],⟨areaIndex (1,2,5),true,(211989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 6,0,5, true⟩,[333, 33, 383, 391, 392, 16],⟨areaIndex (0,5,6),true,(94049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[73, 363, 377, 392, 389, 13, 6],⟨areaIndex (2,3,6),true,(235053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,4, true⟩,[330, 0, 385, 387, 329, 8],⟨areaIndex (2,4,6),false,(625837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[331, 362, 73, 45, 21, 318, 316],⟨areaIndex (1,4,7),false,(631589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[331, 358, 31, 21, 26, 354, 340],⟨areaIndex (7,8,9),true,(113697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[72, 29, 381, 390, 392, 32],⟨areaIndex (0,4,6),true,(66659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[323, 340, 52, 41, 337, 335],⟨areaIndex (0,1,8),false,(345547/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(345547/1000000)⟩, ⟨areaIndex (0,4,6),true,(66659/500000)⟩, ⟨areaIndex (7,8,9),true,(113697/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(631589/1000000)⟩, ⟨areaIndex (2,4,6),false,(625837/1000000)⟩, ⟨areaIndex (2,3,6),true,(235053/500000)⟩,
   ⟨areaIndex (0,5,6),true,(94049/1000000)⟩, ⟨areaIndex (1,2,5),true,(211989/500000)⟩, ⟨areaIndex (0,1,9),true,(26321/200000)⟩,
   ⟨areaIndex (4,6,9),true,(445981/1000000)⟩, ⟨areaIndex (3,4,9),true,(151557/500000)⟩, ⟨areaIndex (2,5,9),true,(175437/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[324, 341, 53, 42, 22, 232, 343],⟨areaIndex (4,7,8),true,(19043/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[324, 367, 377, 49, 27, 396],⟨areaIndex (0,3,7),true,(71127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[325, 368, 378, 50, 9, 249],⟨areaIndex (2,5,7),false,(607099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[326, 369, 379, 51, 21, 16],⟨areaIndex (3,4,7),true,(118773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[327, 370, 380, 52, 21, 71],⟨areaIndex (3,5,7),true,(89949/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[8, 4, 38, 376, 406, 339, 337],⟨areaIndex (0,2,8),false,(147631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[322, 347, 43, 45, 24, 362, 16],⟨areaIndex (3,4,8),true,(43813/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[254, 2, 76, 373, 408, 33, 406],⟨areaIndex (0,1,7),true,(55367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[255, 3, 77, 374, 27, 15],⟨areaIndex (1,2,7),true,(120929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,3, true⟩,[13, 354, 40, 370, 324, 320],⟨areaIndex (2,3,8),false,(538323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 78, 42, 369, 373, 242],⟨areaIndex (4,5,8),true,(977/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[324, 354, 362, 7, 78, 374, 22],⟨areaIndex (2,5,7),true,(85093/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(85093/200000)⟩, ⟨areaIndex (4,5,8),true,(977/10000)⟩, ⟨areaIndex (2,3,8),false,(538323/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120929/500000)⟩, ⟨areaIndex (0,1,7),true,(55367/250000)⟩, ⟨areaIndex (3,4,8),true,(43813/250000)⟩,
   ⟨areaIndex (0,2,8),false,(147631/250000)⟩, ⟨areaIndex (3,5,7),true,(89949/500000)⟩, ⟨areaIndex (3,4,7),true,(118773/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(607099/1000000)⟩, ⟨areaIndex (0,3,7),true,(71127/500000)⟩, ⟨areaIndex (4,7,8),true,(19043/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[325, 355, 363, 8, 53, 1, 353],⟨areaIndex (5,7,8),true,(114009/1000000)⟩⟩, .support 110 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [32, 3] ⟨areaIndex (1,2,8),true,(123559/500000)⟩,
   .regular ⟨.polynomial 66,[366, 1],⟨areaIndex (2,3,5),true,(713859/1000000)⟩⟩, .regular ⟨.polynomial 67,[413, 16, 388],⟨areaIndex (0,1,4),true,(159659/500000)⟩⟩,
   .regular ⟨.polynomial 107,[408, 22, 376],⟨areaIndex (0,2,5),true,(280049/1000000)⟩⟩, .regular ⟨.polynomial 68,[406, 51, 10],⟨areaIndex (0,3,4),true,(84627/200000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 47, 369],⟨areaIndex (0,3,9),true,(103809/200000)⟩⟩, .regular ⟨.polynomial 99,[53, 270, 18],⟨areaIndex (0,4,7),true,(464853/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[62, 271, 7],⟨areaIndex (0,5,7),true,(233493/500000)⟩⟩, .regular ⟨.polynomial 72,[12, 397, 387],⟨areaIndex (1,2,3),true,(213929/500000)⟩⟩,
   .regular ⟨.polynomial 73,[57, 393, 15],⟨areaIndex (1,3,4),true,(508481/1000000)⟩⟩, .regular ⟨.polynomial 75,[394, 56, 22],⟨areaIndex (1,4,7),true,(84631/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(84631/200000)⟩, ⟨areaIndex (1,3,4),true,(508481/1000000)⟩, ⟨areaIndex (1,2,3),true,(213929/500000)⟩,
   ⟨areaIndex (0,5,7),true,(233493/500000)⟩, ⟨areaIndex (0,4,7),true,(464853/1000000)⟩, ⟨areaIndex (0,3,9),true,(103809/200000)⟩,
   ⟨areaIndex (0,3,4),true,(84627/200000)⟩, ⟨areaIndex (0,2,5),true,(280049/1000000)⟩, ⟨areaIndex (0,1,4),true,(159659/500000)⟩,
   ⟨areaIndex (2,3,5),true,(713859/1000000)⟩, ⟨areaIndex (1,2,8),true,(123559/500000)⟩, ⟨areaIndex (5,7,8),true,(114009/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 100,[390, 69, 20],⟨areaIndex (2,3,4),true,(11921/31250)⟩⟩, .regular ⟨.polynomial 1,[21, 376, 368],⟨areaIndex (3,4,9),true,(304773/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[21, 377, 54],⟨areaIndex (3,5,9),true,(230653/500000)⟩⟩, .regular ⟨.polynomial 80,[379, 378, 29],⟨areaIndex (3,8,9),true,(299697/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[422, 411, 420, 62, 22],⟨areaIndex (0,4,6),true,(16711/125000)⟩⟩, .regular ⟨.polynomial 101,[430, 34, 421, 7, 364],⟨areaIndex (1,2,6),true,(99227/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[425, 18, 13, 396, 277],⟨areaIndex (0,2,7),true,(354263/1000000)⟩⟩, .regular ⟨.polynomial 85,[9, 19, 38, 397, 278],⟨areaIndex (1,2,7),true,(244177/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[7, 43, 396, 395, 279],⟨areaIndex (2,4,9),true,(46961/250000)⟩⟩, .regular ⟨.polynomial 87,[10, 399, 409, 8, 356],⟨areaIndex (3,4,7),true,(59629/500000)⟩⟩,
   .regular ⟨.polynomial 12,[428, 377, 14, 1, 359],⟨areaIndex (2,4,7),true,(172543/1000000)⟩⟩, .regular ⟨.polynomial 111,[434, 23, 14, 42, 268],⟨areaIndex (0,2,5),true,(286643/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(286643/1000000)⟩, ⟨areaIndex (2,4,7),true,(172543/1000000)⟩, ⟨areaIndex (3,4,7),true,(59629/500000)⟩,
   ⟨areaIndex (2,4,9),true,(46961/250000)⟩, ⟨areaIndex (1,2,7),true,(244177/1000000)⟩, ⟨areaIndex (0,2,7),true,(354263/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(99227/1000000)⟩, ⟨areaIndex (0,4,6),true,(16711/125000)⟩, ⟨areaIndex (3,8,9),true,(299697/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(230653/500000)⟩, ⟨areaIndex (3,4,9),true,(304773/1000000)⟩, ⟨areaIndex (2,3,4),true,(11921/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 88,[399, 9, 47, 392, 283],⟨areaIndex (4,5,9),true,(117867/500000)⟩⟩, .regular ⟨.polynomial 19,[396, 18, 378, 432, 48, 426, 365],⟨areaIndex (2,8,9),true,(41313/250000)⟩⟩,
   .regular ⟨.polynomial 112,[12, 435, 53, 427, 54, 72, 358],⟨areaIndex (0,8,9),true,(274299/1000000)⟩⟩, .regular ⟨.polynomial 89,[18, 410, 26, 23, 290, 413, 42],⟨areaIndex (0,5,8),true,(196827/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[381, 17, 12, 414, 13, 411, 357],⟨areaIndex (3,5,8),true,(203233/1000000)⟩⟩, .regular ⟨.polynomial 24,[436, 410, 53, 439, 430, 11, 35],⟨areaIndex (1,3,6),true,(9133/50000)⟩⟩,
   .regular ⟨.polynomial 25,[405, 439, 430, 28, 6, 413, 376],⟨areaIndex (1,5,8),true,(37671/200000)⟩⟩, .regular ⟨.polynomial 91,[19, 407, 386, 21, 58, 409, 358],⟨areaIndex (1,7,9),true,(109589/500000)⟩⟩,
   .regular ⟨.polynomial 102,[79, 55, 16, 51, 60, 403, 291],⟨areaIndex (1,8,9),true,(68513/250000)⟩⟩, .regular ⟨.polynomial 109,[435, 72, 428, 19, 434, 54, 370],⟨areaIndex (3,6,8),true,(12357/125000)⟩⟩,
   .regular ⟨.polynomial 30,[72, 387, 435, 60, 443, 19, 370],⟨areaIndex (1,3,8),true,(30343/125000)⟩⟩, .regular ⟨.polynomial 92,[31, 388, 418, 67, 444, 10, 363],⟨areaIndex (0,4,8),true,(78061/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(78061/500000)⟩, ⟨areaIndex (1,3,8),true,(30343/125000)⟩, ⟨areaIndex (3,6,8),true,(12357/125000)⟩,
   ⟨areaIndex (1,8,9),true,(68513/250000)⟩, ⟨areaIndex (1,7,9),true,(109589/500000)⟩, ⟨areaIndex (1,5,8),true,(37671/200000)⟩,
   ⟨areaIndex (1,3,6),true,(9133/50000)⟩, ⟨areaIndex (3,5,8),true,(203233/1000000)⟩, ⟨areaIndex (0,5,8),true,(196827/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(274299/1000000)⟩, ⟨areaIndex (2,8,9),true,(41313/250000)⟩, ⟨areaIndex (4,5,9),true,(117867/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 93,[40, 389, 299, 62, 445, 76, 372],⟨areaIndex (1,7,8),true,(90439/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 390, 300, 60, 73, 77, 373],⟨areaIndex (2,7,8),true,(36369/200000)⟩⟩,
   .regular ⟨.polynomial 33,[451, 4, 28, 433, 445, 419, 390],⟨areaIndex (2,6,8),true,(24593/125000)⟩⟩, .regular ⟨.polynomial 34,[67, 434, 32, 420, 59, 5, 391],⟨areaIndex (6,8,9),true,(2667/15625)⟩⟩,
   .regular ⟨.polynomial 36,[447, 395, 34, 409, 446, 403, 367],⟨areaIndex (0,7,9),true,(8893/31250)⟩⟩, .regular ⟨.polynomial 38,[409, 410, 416, 404, 38, 396, 368],⟨areaIndex (5,7,9),true,(18849/100000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 395, 410, 16, 417, 26, 301],⟨areaIndex (4,8,9),true,(37167/200000)⟩⟩, .regular ⟨.polynomial 40,[453, 445, 13],⟨areaIndex (0,1,3),true,(18433/50000)⟩⟩,
   .regular ⟨.polynomial 41,[454, 27, 429],⟨areaIndex (0,1,4),true,(39961/125000)⟩⟩, .regular ⟨.polynomial 42,[449, 440, 6],⟨areaIndex (0,2,8),true,(47843/125000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 309, 57],⟨areaIndex (0,4,7),true,(116523/250000)⟩⟩, .regular ⟨.polynomial 45,[11, 384, 4],⟨areaIndex (0,8,9),false,(26909/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(26909/50000)⟩, ⟨areaIndex (0,4,7),true,(116523/250000)⟩, ⟨areaIndex (0,2,8),true,(47843/125000)⟩,
   ⟨areaIndex (0,1,4),true,(39961/125000)⟩, ⟨areaIndex (0,1,3),true,(18433/50000)⟩, ⟨areaIndex (4,8,9),true,(37167/200000)⟩,
   ⟨areaIndex (5,7,9),true,(18849/100000)⟩, ⟨areaIndex (0,7,9),true,(8893/31250)⟩, ⟨areaIndex (6,8,9),true,(2667/15625)⟩,
   ⟨areaIndex (2,6,8),true,(24593/125000)⟩, ⟨areaIndex (2,7,8),true,(36369/200000)⟩, ⟨areaIndex (1,7,8),true,(90439/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 96,[20, 21, 401],⟨areaIndex (0,5,9),true,(282063/500000)⟩⟩, .regular ⟨.polynomial 46,[29, 437, 427],⟨areaIndex (1,2,3),true,(430177/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 433, 55],⟨areaIndex (1,3,4),true,(127749/250000)⟩⟩, .regular ⟨.polynomial 104,[16, 20, 22],⟨areaIndex (1,3,5),true,(158583/250000)⟩⟩,
   .regular ⟨.polynomial 49,[440, 20, 415],⟨areaIndex (1,3,9),true,(202589/500000)⟩⟩, .regular ⟨.polynomial 50,[436, 20, 10],⟨areaIndex (1,4,9),true,(552887/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[23, 21, 407],⟨areaIndex (1,5,9),true,(555407/1000000)⟩⟩, .regular ⟨.polynomial 51,[433, 32, 33],⟨areaIndex (2,3,4),true,(384801/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[434, 18, 420],⟨areaIndex (2,3,8),true,(73569/200000)⟩⟩, .regular ⟨.polynomial 53,[428, 31, 410],⟨areaIndex (2,5,9),true,(87813/250000)⟩⟩,
   .regular ⟨.polynomial 97,[36, 421, 413],⟨areaIndex (3,4,9),true,(152629/500000)⟩⟩, .regular ⟨.polynomial 106,[416, 16, 19],⟨areaIndex (4,6,9),true,(449523/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(449523/1000000)⟩, ⟨areaIndex (3,4,9),true,(152629/500000)⟩, ⟨areaIndex (2,5,9),true,(87813/250000)⟩,
   ⟨areaIndex (2,3,8),true,(73569/200000)⟩, ⟨areaIndex (2,3,4),true,(384801/1000000)⟩, ⟨areaIndex (1,5,9),true,(555407/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(552887/1000000)⟩, ⟨areaIndex (1,3,9),true,(202589/500000)⟩, ⟨areaIndex (1,3,5),true,(158583/250000)⟩,
   ⟨areaIndex (1,3,4),true,(127749/250000)⟩, ⟨areaIndex (1,2,3),true,(430177/1000000)⟩, ⟨areaIndex (0,5,9),true,(282063/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [469, 12] ⟨areaIndex (0,1,9),true,(132223/1000000)⟩, .regular ⟨.polynomial 62,[11],⟨areaIndex (1,2,5),true,(430177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[74, 443, 457, 472, 469, 12, 5],⟨areaIndex (2,3,6),true,(472401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,4, true⟩,[410, 0, 465, 467, 409, 7],⟨areaIndex (2,4,6),false,(312643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[411, 442, 74, 45, 19, 398, 396],⟨areaIndex (1,4,7),false,(126287/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[411, 438, 29, 19, 24, 434, 420],⟨areaIndex (7,8,9),true,(56891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[72, 27, 461, 470, 472, 30],⟨areaIndex (0,4,6),true,(133883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[403, 420, 40, 39, 417, 415],⟨areaIndex (0,1,8),false,(345349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[404, 421, 41, 40, 21, 312, 423],⟨areaIndex (4,7,8),true,(76421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[404, 447, 457, 49, 25, 476],⟨areaIndex (0,3,7),true,(71201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[405, 448, 458, 50, 8, 329],⟨areaIndex (2,5,7),false,(151567/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[406, 449, 459, 51, 20, 15],⟨areaIndex (3,4,7),true,(120041/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(120041/1000000)⟩, ⟨areaIndex (2,5,7),false,(151567/250000)⟩, ⟨areaIndex (0,3,7),true,(71201/500000)⟩,
   ⟨areaIndex (4,7,8),true,(76421/500000)⟩, ⟨areaIndex (0,1,8),false,(345349/1000000)⟩, ⟨areaIndex (0,4,6),true,(133883/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(56891/500000)⟩, ⟨areaIndex (1,4,7),false,(126287/200000)⟩, ⟨areaIndex (2,4,6),false,(312643/500000)⟩,
   ⟨areaIndex (2,3,6),true,(472401/1000000)⟩, ⟨areaIndex (1,2,5),true,(430177/1000000)⟩, ⟨areaIndex (0,1,9),true,(132223/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[407, 450, 460, 52, 20, 69],⟨areaIndex (3,5,7),true,(36133/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[8, 4, 36, 456, 486, 419, 417],⟨areaIndex (0,2,8),false,(58971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[402, 427, 41, 43, 23, 442, 15],⟨areaIndex (3,4,8),true,(44121/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[334, 2, 75, 453, 488, 31, 486],⟨areaIndex (0,1,7),true,(222309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[335, 3, 76, 454, 26, 14],⟨areaIndex (1,2,7),true,(2459/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,3, true⟩,[13, 434, 38, 450, 404, 400],⟨areaIndex (2,3,8),false,(8407/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 77, 40, 449, 453, 322],⟨areaIndex (4,5,8),true,(49087/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[404, 434, 442, 7, 76, 454, 21],⟨areaIndex (2,5,7),true,(425801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[405, 435, 443, 8, 51, 1, 433],⟨areaIndex (5,7,8),true,(114289/1000000)⟩⟩, .support 110 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [31, 3] ⟨areaIndex (1,2,8),true,(125411/500000)⟩,
   .regular ⟨.polynomial 66,[446, 1],⟨areaIndex (2,3,5),true,(714139/1000000)⟩⟩, .regular ⟨.polynomial 67,[493, 16, 468],⟨areaIndex (0,1,4),true,(319883/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(319883/1000000)⟩, ⟨areaIndex (2,3,5),true,(714139/1000000)⟩, ⟨areaIndex (1,2,8),true,(125411/500000)⟩,
   ⟨areaIndex (5,7,8),true,(114289/1000000)⟩, ⟨areaIndex (2,5,7),true,(425801/1000000)⟩, ⟨areaIndex (4,5,8),true,(49087/500000)⟩,
   ⟨areaIndex (2,3,8),false,(8407/15625)⟩, ⟨areaIndex (1,2,7),true,(2459/10000)⟩, ⟨areaIndex (0,1,7),true,(222309/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(44121/250000)⟩, ⟨areaIndex (0,2,8),false,(58971/100000)⟩, ⟨areaIndex (3,5,7),true,(36133/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 68,[485, 48, 9],⟨areaIndex (0,3,4),true,(212803/500000)⟩⟩, .regular ⟨.polynomial 69,[15, 44, 448],⟨areaIndex (0,3,9),true,(259989/500000)⟩⟩,
   .regular ⟨.polynomial 99,[50, 349, 17],⟨areaIndex (0,4,7),true,(46659/100000)⟩⟩, .regular ⟨.polynomial 70,[59, 350, 6],⟨areaIndex (0,5,7),true,(234371/500000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 476, 466],⟨areaIndex (1,2,3),true,(4319/10000)⟩⟩, .regular ⟨.polynomial 73,[54, 472, 14],⟨areaIndex (1,3,4),true,(128057/250000)⟩⟩,
   .regular ⟨.polynomial 75,[473, 53, 21],⟨areaIndex (1,4,7),true,(2667/6250)⟩⟩, .regular ⟨.polynomial 100,[469, 68, 19],⟨areaIndex (2,3,4),true,(24099/62500)⟩⟩,
   .regular ⟨.polynomial 1,[20, 455, 447],⟨areaIndex (3,4,9),true,(306041/1000000)⟩⟩, .regular ⟨.polynomial 108,[20, 456, 51],⟨areaIndex (3,5,9),true,(92431/200000)⟩⟩,
   .regular ⟨.polynomial 80,[458, 457, 28],⟨areaIndex (3,8,9),true,(149891/500000)⟩⟩, .regular ⟨.polynomial 3,[501, 490, 499, 59, 21],⟨areaIndex (0,4,6),true,(33517/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(33517/250000)⟩, ⟨areaIndex (3,8,9),true,(149891/500000)⟩, ⟨areaIndex (3,5,9),true,(92431/200000)⟩,
   ⟨areaIndex (3,4,9),true,(306041/1000000)⟩, ⟨areaIndex (2,3,4),true,(24099/62500)⟩, ⟨areaIndex (1,4,7),true,(2667/6250)⟩,
   ⟨areaIndex (1,3,4),true,(128057/250000)⟩, ⟨areaIndex (1,2,3),true,(4319/10000)⟩, ⟨areaIndex (0,5,7),true,(234371/500000)⟩,
   ⟨areaIndex (0,4,7),true,(46659/100000)⟩, ⟨areaIndex (0,3,9),true,(259989/500000)⟩, ⟨areaIndex (0,3,4),true,(212803/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 101,[509, 33, 500, 7, 443],⟨areaIndex (1,2,6),true,(99927/1000000)⟩⟩, .regular ⟨.polynomial 84,[504, 17, 73, 475, 356],⟨areaIndex (0,2,7),true,(355197/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[9, 18, 36, 476, 357],⟨areaIndex (1,2,7),true,(61717/250000)⟩⟩, .regular ⟨.polynomial 86,[7, 41, 475, 474, 358],⟨areaIndex (2,4,9),true,(37919/200000)⟩⟩,
   .regular ⟨.polynomial 87,[10, 478, 488, 8, 435],⟨areaIndex (3,4,7),true,(120311/1000000)⟩⟩, .regular ⟨.polynomial 12,[507, 456, 14, 1, 438],⟨areaIndex (2,4,7),true,(86921/500000)⟩⟩,
   .regular ⟨.polynomial 113,[513, 44, 53, 40, 430],⟨areaIndex (0,2,5),true,(291511/1000000)⟩⟩, .regular ⟨.polynomial 88,[478, 9, 45, 471, 362],⟨areaIndex (4,5,9),true,(236141/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[475, 18, 457, 511, 46, 505, 444],⟨areaIndex (2,8,9),true,(16539/100000)⟩⟩, .regular ⟨.polynomial 112,[12, 514, 51, 506, 52, 69, 437],⟨areaIndex (0,8,9),true,(55547/200000)⟩⟩,
   .regular ⟨.polynomial 89,[18, 489, 25, 22, 369, 492, 41],⟨areaIndex (0,5,8),true,(98689/500000)⟩⟩, .regular ⟨.polynomial 23,[460, 17, 12, 493, 13, 490, 436],⟨areaIndex (3,5,8),true,(203757/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(203757/1000000)⟩, ⟨areaIndex (0,5,8),true,(98689/500000)⟩, ⟨areaIndex (0,8,9),true,(55547/200000)⟩,
   ⟨areaIndex (2,8,9),true,(16539/100000)⟩, ⟨areaIndex (4,5,9),true,(236141/1000000)⟩, ⟨areaIndex (0,2,5),true,(291511/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(86921/500000)⟩, ⟨areaIndex (3,4,7),true,(120311/1000000)⟩, ⟨areaIndex (2,4,9),true,(37919/200000)⟩,
   ⟨areaIndex (1,2,7),true,(61717/250000)⟩, ⟨areaIndex (0,2,7),true,(355197/1000000)⟩, ⟨areaIndex (1,2,6),true,(99927/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 24,[515, 489, 51, 518, 509, 11, 34],⟨areaIndex (1,3,6),true,(11451/62500)⟩⟩, .regular ⟨.polynomial 25,[484, 518, 509, 27, 6, 492, 455],⟨areaIndex (1,5,8),true,(47331/250000)⟩⟩,
   .regular ⟨.polynomial 91,[19, 486, 465, 21, 56, 488, 437],⟨areaIndex (1,7,9),true,(27723/125000)⟩⟩, .regular ⟨.polynomial 102,[76, 53, 16, 49, 58, 482, 370],⟨areaIndex (1,8,9),true,(138867/500000)⟩⟩,
   .regular ⟨.polynomial 109,[514, 69, 507, 19, 513, 52, 449],⟨areaIndex (3,6,8),true,(99473/1000000)⟩⟩, .regular ⟨.polynomial 30,[69, 466, 514, 58, 522, 19, 449],⟨areaIndex (1,3,8),true,(244143/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[30, 467, 497, 65, 523, 10, 442],⟨areaIndex (0,4,8),true,(156793/1000000)⟩⟩, .regular ⟨.polynomial 93,[39, 468, 378, 60, 524, 73, 451],⟨areaIndex (1,7,8),true,(18271/100000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 469, 379, 58, 70, 74, 452],⟨areaIndex (2,7,8),true,(182407/1000000)⟩⟩, .regular ⟨.polynomial 33,[530, 4, 28, 512, 524, 498, 469],⟨areaIndex (2,6,8),true,(39499/200000)⟩⟩,
   .regular ⟨.polynomial 34,[65, 513, 32, 499, 57, 5, 470],⟨areaIndex (6,8,9),true,(85951/500000)⟩⟩, .regular ⟨.polynomial 36,[526, 474, 34, 488, 525, 482, 446],⟨areaIndex (0,7,9),true,(71241/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(71241/250000)⟩, ⟨areaIndex (6,8,9),true,(85951/500000)⟩, ⟨areaIndex (2,6,8),true,(39499/200000)⟩,
   ⟨areaIndex (2,7,8),true,(182407/1000000)⟩, ⟨areaIndex (1,7,8),true,(18271/100000)⟩, ⟨areaIndex (0,4,8),true,(156793/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(244143/1000000)⟩, ⟨areaIndex (3,6,8),true,(99473/1000000)⟩, ⟨areaIndex (1,8,9),true,(138867/500000)⟩,
   ⟨areaIndex (1,7,9),true,(27723/125000)⟩, ⟨areaIndex (1,5,8),true,(47331/250000)⟩, ⟨areaIndex (1,3,6),true,(11451/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[488, 489, 495, 483, 37, 475, 447],⟨areaIndex (5,7,9),true,(94267/500000)⟩⟩, .regular ⟨.polynomial 39,[29, 474, 489, 16, 496, 26, 380],⟨areaIndex (4,8,9),true,(46577/250000)⟩⟩,
   .regular ⟨.polynomial 40,[532, 524, 13],⟨areaIndex (0,1,3),true,(5769/15625)⟩⟩, .regular ⟨.polynomial 41,[533, 27, 508],⟨areaIndex (0,1,4),true,(80017/250000)⟩⟩,
   .regular ⟨.polynomial 42,[528, 519, 6],⟨areaIndex (0,2,8),true,(76699/200000)⟩⟩, .regular ⟨.polynomial 44,[10, 388, 56],⟨areaIndex (0,4,7),true,(467261/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 463, 4],⟨areaIndex (0,8,9),false,(134259/250000)⟩⟩, .regular ⟨.polynomial 96,[20, 21, 480],⟨areaIndex (0,5,9),true,(568113/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 516, 506],⟨areaIndex (1,2,3),true,(108217/250000)⟩⟩, .regular ⟨.polynomial 48,[15, 512, 54],⟨areaIndex (1,3,4),true,(513627/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[16, 20, 22],⟨areaIndex (1,3,5),true,(79653/125000)⟩⟩, .regular ⟨.polynomial 49,[519, 20, 494],⟨areaIndex (1,3,9),true,(50973/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(50973/125000)⟩, ⟨areaIndex (1,3,5),true,(79653/125000)⟩, ⟨areaIndex (1,3,4),true,(513627/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108217/250000)⟩, ⟨areaIndex (0,5,9),true,(568113/1000000)⟩, ⟨areaIndex (0,8,9),false,(134259/250000)⟩,
   ⟨areaIndex (0,4,7),true,(467261/1000000)⟩, ⟨areaIndex (0,2,8),true,(76699/200000)⟩, ⟨areaIndex (0,1,4),true,(80017/250000)⟩,
   ⟨areaIndex (0,1,3),true,(5769/15625)⟩, ⟨areaIndex (4,8,9),true,(46577/250000)⟩, ⟨areaIndex (5,7,9),true,(94267/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 50,[515, 20, 10],⟨areaIndex (1,4,9),true,(278521/500000)⟩⟩, .regular ⟨.polynomial 105,[23, 21, 486],⟨areaIndex (1,5,9),true,(280029/500000)⟩⟩,
   .regular ⟨.polynomial 51,[512, 32, 33],⟨areaIndex (2,3,4),true,(387153/1000000)⟩⟩, .regular ⟨.polynomial 52,[513, 18, 499],⟨areaIndex (2,3,8),true,(368407/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[507, 31, 489],⟨areaIndex (2,5,9),true,(35139/100000)⟩⟩, .regular ⟨.polynomial 97,[36, 500, 492],⟨areaIndex (3,4,9),true,(306311/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[495, 16, 19],⟨areaIndex (4,6,9),true,(45121/100000)⟩⟩, .support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [548, 12] ⟨areaIndex (0,1,9),true,(26507/200000)⟩,
   .regular ⟨.polynomial 62,[11],⟨areaIndex (1,2,5),true,(108217/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[73, 522, 536, 551, 548, 12, 5],⟨areaIndex (2,3,6),true,(94689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,4, true⟩,[489, 0, 544, 546, 488, 7],⟨areaIndex (2,4,6),false,(312513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[490, 521, 73, 45, 19, 477, 475],⟨areaIndex (1,4,7),false,(631331/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(631331/1000000)⟩, ⟨areaIndex (2,4,6),false,(312513/500000)⟩, ⟨areaIndex (2,3,6),true,(94689/200000)⟩,
   ⟨areaIndex (1,2,5),true,(108217/250000)⟩, ⟨areaIndex (0,1,9),true,(26507/200000)⟩, ⟨areaIndex (4,6,9),true,(45121/100000)⟩,
   ⟨areaIndex (3,4,9),true,(306311/1000000)⟩, ⟨areaIndex (2,5,9),true,(35139/100000)⟩, ⟨areaIndex (2,3,8),true,(368407/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(387153/1000000)⟩, ⟨areaIndex (1,5,9),true,(280029/500000)⟩, ⟨areaIndex (1,4,9),true,(278521/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[490, 517, 29, 19, 24, 513, 499],⟨areaIndex (7,8,9),true,(4553/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[71, 27, 540, 549, 551, 30],⟨areaIndex (0,4,6),true,(134173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[482, 499, 40, 39, 496, 494],⟨areaIndex (0,1,8),false,(345157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[483, 500, 41, 40, 21, 391, 502],⟨areaIndex (4,7,8),true,(153221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[483, 526, 536, 49, 25, 555],⟨areaIndex (0,3,7),true,(142477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[484, 527, 537, 50, 8, 408],⟨areaIndex (2,5,7),false,(605907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[485, 528, 538, 51, 20, 15],⟨areaIndex (3,4,7),true,(120709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[486, 529, 539, 52, 20, 68],⟨areaIndex (3,5,7),true,(18109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[8, 4, 36, 535, 565, 498, 496],⟨areaIndex (0,2,8),false,(117819/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[481, 506, 41, 43, 23, 521, 15],⟨areaIndex (3,4,8),true,(44293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[413, 2, 74, 532, 567, 31, 565],⟨areaIndex (0,1,7),true,(13917/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[414, 3, 75, 533, 26, 14],⟨areaIndex (1,2,7),true,(247599/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(247599/1000000)⟩, ⟨areaIndex (0,1,7),true,(13917/62500)⟩, ⟨areaIndex (3,4,8),true,(44293/250000)⟩,
   ⟨areaIndex (0,2,8),false,(117819/200000)⟩, ⟨areaIndex (3,5,7),true,(18109/100000)⟩, ⟨areaIndex (3,4,7),true,(120709/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(605907/1000000)⟩, ⟨areaIndex (0,3,7),true,(142477/1000000)⟩, ⟨areaIndex (4,7,8),true,(153221/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(345157/1000000)⟩, ⟨areaIndex (0,4,6),true,(134173/1000000)⟩, ⟨areaIndex (7,8,9),true,(4553/40000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 8,2,3, true⟩,[13, 513, 38, 529, 483, 479],⟨areaIndex (2,3,8),false,(268961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 76, 40, 528, 532, 401],⟨areaIndex (4,5,8),true,(49207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[483, 513, 521, 7, 75, 533, 21],⟨areaIndex (2,5,7),true,(425939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[484, 514, 522, 8, 51, 1, 512],⟨areaIndex (5,7,8),true,(11443/100000)⟩⟩,
   .support 110 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [31, 3] ⟨areaIndex (1,2,8),true,(126217/500000)⟩, .regular ⟨.polynomial 66,[525, 1],⟨areaIndex (2,3,5),true,(17857/25000)⟩⟩,
   .regular ⟨.polynomial 67,[572, 16, 547],⟨areaIndex (0,1,4),true,(320173/1000000)⟩⟩, .regular ⟨.polynomial 68,[564, 48, 9],⟨areaIndex (0,3,4),true,(85393/200000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 44, 527],⟨areaIndex (0,3,9),true,(520441/1000000)⟩⟩, .regular ⟨.polynomial 99,[50, 428, 17],⟨areaIndex (0,4,7),true,(11691/25000)⟩⟩,
   .regular ⟨.polynomial 70,[59, 429, 6],⟨areaIndex (0,5,7),true,(234717/500000)⟩⟩, .regular ⟨.polynomial 72,[11, 555, 545],⟨areaIndex (1,2,3),true,(433599/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(433599/1000000)⟩, ⟨areaIndex (0,5,7),true,(234717/500000)⟩, ⟨areaIndex (0,4,7),true,(11691/25000)⟩,
   ⟨areaIndex (0,3,9),true,(520441/1000000)⟩, ⟨areaIndex (0,3,4),true,(85393/200000)⟩, ⟨areaIndex (0,1,4),true,(320173/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(17857/25000)⟩, ⟨areaIndex (1,2,8),true,(126217/500000)⟩, ⟨areaIndex (5,7,8),true,(11443/100000)⟩,
   ⟨areaIndex (2,5,7),true,(425939/1000000)⟩, ⟨areaIndex (4,5,8),true,(49207/500000)⟩, ⟨areaIndex (2,3,8),false,(268961/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 73,[54, 551, 14],⟨areaIndex (1,3,4),true,(102863/200000)⟩⟩, .regular ⟨.polynomial 75,[552, 53, 21],⟨areaIndex (1,4,7),true,(428931/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[548, 68, 19],⟨areaIndex (2,3,4),true,(387551/1000000)⟩⟩, .regular ⟨.polynomial 1,[20, 534, 526],⟨areaIndex (3,4,9),true,(306709/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[20, 535, 51],⟨areaIndex (3,5,9),true,(14457/31250)⟩⟩, .regular ⟨.polynomial 80,[537, 536, 28],⟨areaIndex (3,8,9),true,(11993/40000)⟩⟩,
   .regular ⟨.polynomial 3,[580, 569, 578, 59, 21],⟨areaIndex (0,4,6),true,(67157/500000)⟩⟩, .regular ⟨.polynomial 101,[588, 33, 579, 7, 522],⟨areaIndex (1,2,6),true,(10023/100000)⟩⟩,
   .regular ⟨.polynomial 84,[583, 17, 73, 554, 435],⟨areaIndex (0,2,7),true,(355801/1000000)⟩⟩, .regular ⟨.polynomial 85,[9, 18, 36, 555, 436],⟨areaIndex (1,2,7),true,(31001/125000)⟩⟩,
   .regular ⟨.polynomial 86,[7, 41, 554, 553, 437],⟨areaIndex (2,4,9),true,(11901/62500)⟩⟩, .regular ⟨.polynomial 87,[10, 557, 567, 8, 514],⟨areaIndex (3,4,7),true,(24171/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(24171/200000)⟩, ⟨areaIndex (2,4,9),true,(11901/62500)⟩, ⟨areaIndex (1,2,7),true,(31001/125000)⟩,
   ⟨areaIndex (0,2,7),true,(355801/1000000)⟩, ⟨areaIndex (1,2,6),true,(10023/100000)⟩, ⟨areaIndex (0,4,6),true,(67157/500000)⟩,
   ⟨areaIndex (3,8,9),true,(11993/40000)⟩, ⟨areaIndex (3,5,9),true,(14457/31250)⟩, ⟨areaIndex (3,4,9),true,(306709/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(387551/1000000)⟩, ⟨areaIndex (1,4,7),true,(428931/1000000)⟩, ⟨areaIndex (1,3,4),true,(102863/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 12,[586, 535, 14, 1, 517],⟨areaIndex (2,4,7),true,(21813/125000)⟩⟩, .regular ⟨.polynomial 113,[592, 44, 53, 40, 509],⟨areaIndex (0,2,5),true,(294959/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[557, 9, 45, 550, 441],⟨areaIndex (4,5,9),true,(118179/500000)⟩⟩, .regular ⟨.polynomial 112,[11, 592, 50, 584, 51, 68, 515],⟨areaIndex (0,8,9),true,(11179/40000)⟩⟩,
   .regular ⟨.polynomial 114,[555, 52, 537, 16, 47, 70, 515],⟨areaIndex (2,8,9),true,(82833/500000)⟩⟩, .regular ⟨.polynomial 89,[18, 568, 25, 22, 448, 571, 41],⟨areaIndex (0,5,8),true,(49409/250000)⟩⟩,
   .regular ⟨.polynomial 23,[539, 17, 12, 572, 13, 569, 515],⟨areaIndex (3,5,8),true,(12753/62500)⟩⟩, .regular ⟨.polynomial 24,[594, 568, 51, 597, 588, 11, 34],⟨areaIndex (1,3,6),true,(22943/125000)⟩⟩,
   .regular ⟨.polynomial 25,[563, 597, 588, 27, 6, 571, 534],⟨areaIndex (1,5,8),true,(18989/100000)⟩⟩, .regular ⟨.polynomial 91,[19, 565, 544, 21, 56, 567, 516],⟨areaIndex (1,7,9),true,(223051/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[76, 53, 16, 49, 58, 561, 449],⟨areaIndex (1,8,9),true,(27949/100000)⟩⟩, .regular ⟨.polynomial 109,[593, 69, 586, 19, 592, 52, 528],⟨areaIndex (3,6,8),true,(24943/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(24943/250000)⟩, ⟨areaIndex (1,8,9),true,(27949/100000)⟩, ⟨areaIndex (1,7,9),true,(223051/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18989/100000)⟩, ⟨areaIndex (1,3,6),true,(22943/125000)⟩, ⟨areaIndex (3,5,8),true,(12753/62500)⟩,
   ⟨areaIndex (0,5,8),true,(49409/250000)⟩, ⟨areaIndex (2,8,9),true,(82833/500000)⟩, ⟨areaIndex (0,8,9),true,(11179/40000)⟩,
   ⟨areaIndex (4,5,9),true,(118179/500000)⟩, ⟨areaIndex (0,2,5),true,(294959/1000000)⟩, ⟨areaIndex (2,4,7),true,(21813/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 30,[69, 545, 593, 58, 601, 19, 528],⟨areaIndex (1,3,8),true,(122421/500000)⟩⟩, .regular ⟨.polynomial 92,[30, 546, 576, 65, 602, 10, 521],⟨areaIndex (0,4,8),true,(157279/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[39, 547, 457, 60, 603, 73, 530],⟨areaIndex (1,7,8),true,(36719/200000)⟩⟩, .regular ⟨.polynomial 31,[18, 548, 458, 58, 70, 74, 531],⟨areaIndex (2,7,8),true,(7307/40000)⟩⟩,
   .regular ⟨.polynomial 33,[609, 4, 28, 591, 603, 577, 548],⟨areaIndex (2,6,8),true,(197817/1000000)⟩⟩, .regular ⟨.polynomial 34,[65, 592, 32, 578, 57, 5, 549],⟨areaIndex (6,8,9),true,(172519/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[605, 553, 34, 567, 604, 561, 525],⟨areaIndex (0,7,9),true,(142589/500000)⟩⟩, .regular ⟨.polynomial 38,[567, 568, 574, 562, 37, 554, 526],⟨areaIndex (5,7,9),true,(47139/250000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 553, 568, 15, 575, 26, 459],⟨areaIndex (4,8,9),true,(46639/250000)⟩⟩, .regular ⟨.polynomial 40,[611, 603, 13],⟨areaIndex (0,1,3),true,(46193/125000)⟩⟩,
   .regular ⟨.polynomial 41,[612, 27, 587],⟨areaIndex (0,1,4),true,(160157/500000)⟩⟩, .regular ⟨.polynomial 42,[607, 598, 6],⟨areaIndex (0,2,8),true,(383817/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(383817/1000000)⟩, ⟨areaIndex (0,1,4),true,(160157/500000)⟩, ⟨areaIndex (0,1,3),true,(46193/125000)⟩,
   ⟨areaIndex (4,8,9),true,(46639/250000)⟩, ⟨areaIndex (5,7,9),true,(47139/250000)⟩, ⟨areaIndex (0,7,9),true,(142589/500000)⟩,
   ⟨areaIndex (6,8,9),true,(172519/1000000)⟩, ⟨areaIndex (2,6,8),true,(197817/1000000)⟩, ⟨areaIndex (2,7,8),true,(7307/40000)⟩,
   ⟨areaIndex (1,7,8),true,(36719/200000)⟩, ⟨areaIndex (0,4,8),true,(157279/1000000)⟩, ⟨areaIndex (1,3,8),true,(122421/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 44,[10, 467, 56],⟨areaIndex (0,4,7),true,(234063/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 542, 4],⟨areaIndex (0,8,9),false,(268151/500000)⟩⟩,
   .regular ⟨.polynomial 96,[20, 22, 559],⟨areaIndex (0,5,9),true,(570111/1000000)⟩⟩, .regular ⟨.polynomial 46,[29, 595, 585],⟨areaIndex (1,2,3),true,(54251/125000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 591, 54],⟨areaIndex (1,3,4),true,(257507/500000)⟩⟩, .regular ⟨.polynomial 104,[16, 20, 22],⟨areaIndex (1,3,5),true,(31939/50000)⟩⟩,
   .regular ⟨.polynomial 49,[598, 20, 573],⟨areaIndex (1,3,9),true,(409051/1000000)⟩⟩, .regular ⟨.polynomial 50,[594, 20, 10],⟨areaIndex (1,4,9),true,(279523/500000)⟩⟩,
   .regular ⟨.polynomial 105,[23, 21, 565],⟨areaIndex (1,5,9),true,(28119/50000)⟩⟩, .regular ⟨.polynomial 51,[591, 32, 33],⟨areaIndex (2,3,4),true,(388359/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[592, 18, 578],⟨areaIndex (2,3,8),true,(14747/40000)⟩⟩, .regular ⟨.polynomial 53,[586, 30, 568],⟨areaIndex (2,5,9),true,(175833/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(175833/500000)⟩, ⟨areaIndex (2,3,8),true,(14747/40000)⟩, ⟨areaIndex (2,3,4),true,(388359/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(28119/50000)⟩, ⟨areaIndex (1,4,9),true,(279523/500000)⟩, ⟨areaIndex (1,3,9),true,(409051/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(31939/50000)⟩, ⟨areaIndex (1,3,4),true,(257507/500000)⟩, ⟨areaIndex (1,2,3),true,(54251/125000)⟩,
   ⟨areaIndex (0,5,9),true,(570111/1000000)⟩, ⟨areaIndex (0,8,9),false,(268151/500000)⟩, ⟨areaIndex (0,4,7),true,(234063/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 97,[36, 579, 571],⟨areaIndex (3,4,9),true,(61371/200000)⟩⟩, .regular ⟨.polynomial 106,[574, 16, 19],⟨areaIndex (4,6,9),true,(18083/40000)⟩⟩,
   .support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [627, 12] ⟨areaIndex (0,1,9),true,(26547/200000)⟩, .regular ⟨.polynomial 62,[11],⟨areaIndex (1,2,5),true,(54251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[73, 601, 615, 630, 627, 12, 5],⟨areaIndex (2,3,6),true,(236967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,4, true⟩,[568, 0, 623, 625, 567, 7],⟨areaIndex (2,4,6),false,(624893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[569, 600, 73, 45, 19, 556, 554],⟨areaIndex (1,4,7),false,(19727/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[569, 596, 29, 19, 24, 592, 578],⟨areaIndex (7,8,9),true,(14231/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[71, 27, 619, 628, 630, 30],⟨areaIndex (0,4,6),true,(13439/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[561, 578, 41, 39, 575, 573],⟨areaIndex (0,1,8),false,(17253/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[562, 579, 42, 40, 21, 470, 581],⟨areaIndex (4,7,8),true,(76721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[562, 605, 615, 49, 25, 634],⟨areaIndex (0,3,7),true,(142521/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(142521/1000000)⟩, ⟨areaIndex (4,7,8),true,(76721/500000)⟩, ⟨areaIndex (0,1,8),false,(17253/50000)⟩,
   ⟨areaIndex (0,4,6),true,(13439/100000)⟩, ⟨areaIndex (7,8,9),true,(14231/125000)⟩, ⟨areaIndex (1,4,7),false,(19727/31250)⟩,
   ⟨areaIndex (2,4,6),false,(624893/1000000)⟩, ⟨areaIndex (2,3,6),true,(236967/500000)⟩, ⟨areaIndex (1,2,5),true,(54251/125000)⟩,
   ⟨areaIndex (0,1,9),true,(26547/200000)⟩, ⟨areaIndex (4,6,9),true,(18083/40000)⟩, ⟨areaIndex (3,4,9),true,(61371/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[563, 606, 616, 50, 8, 487],⟨areaIndex (2,5,7),false,(302877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[564, 607, 617, 51, 20, 15],⟨areaIndex (3,4,7),true,(121057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[565, 608, 618, 52, 20, 68],⟨areaIndex (3,5,7),true,(181317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[8, 4, 36, 614, 644, 577, 575],⟨areaIndex (0,2,8),false,(294367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[560, 585, 41, 43, 23, 600, 15],⟨areaIndex (3,4,8),true,(88773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[492, 2, 74, 611, 646, 31, 644],⟨areaIndex (0,1,7),true,(55717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[493, 3, 75, 612, 26, 14],⟨areaIndex (1,2,7),true,(248317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,3, true⟩,[13, 592, 38, 608, 562, 558],⟨areaIndex (2,3,8),false,(107573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 76, 40, 607, 611, 480],⟨areaIndex (4,5,8),true,(9853/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[562, 592, 600, 7, 75, 612, 21],⟨areaIndex (2,5,7),true,(21307/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[563, 593, 601, 8, 51, 1, 591],⟨areaIndex (5,7,8),true,(57253/500000)⟩⟩, .support 110 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [31, 3] ⟨areaIndex (1,2,8),true,(126559/500000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(126559/500000)⟩, ⟨areaIndex (5,7,8),true,(57253/500000)⟩, ⟨areaIndex (2,5,7),true,(21307/50000)⟩,
   ⟨areaIndex (4,5,8),true,(9853/100000)⟩, ⟨areaIndex (2,3,8),false,(107573/200000)⟩, ⟨areaIndex (1,2,7),true,(248317/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(55717/250000)⟩, ⟨areaIndex (3,4,8),true,(88773/500000)⟩, ⟨areaIndex (0,2,8),false,(294367/500000)⟩,
   ⟨areaIndex (3,5,7),true,(181317/1000000)⟩, ⟨areaIndex (3,4,7),true,(121057/1000000)⟩, ⟨areaIndex (2,5,7),false,(302877/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 66,[604, 1],⟨areaIndex (2,3,5),true,(178589/250000)⟩⟩, .regular ⟨.polynomial 67,[651, 16, 626],⟨areaIndex (0,1,4),true,(32039/100000)⟩⟩,
   .regular ⟨.polynomial 68,[643, 48, 9],⟨areaIndex (0,3,4),true,(17113/40000)⟩⟩, .regular ⟨.polynomial 69,[15, 44, 606],⟨areaIndex (0,3,9),true,(520699/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[50, 507, 17],⟨areaIndex (0,4,7),true,(468347/1000000)⟩⟩, .regular ⟨.polynomial 70,[59, 508, 6],⟨areaIndex (0,5,7),true,(58721/125000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 634, 624],⟨areaIndex (1,2,3),true,(434317/1000000)⟩⟩, .regular ⟨.polynomial 73,[54, 630, 14],⟨areaIndex (1,3,4),true,(128847/250000)⟩⟩,
   .regular ⟨.polynomial 75,[631, 53, 21],⟨areaIndex (1,4,7),true,(430037/1000000)⟩⟩, .regular ⟨.polynomial 100,[627, 68, 19],⟨areaIndex (2,3,4),true,(388561/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 613, 605],⟨areaIndex (3,4,9),true,(307057/1000000)⟩⟩, .regular ⟨.polynomial 108,[20, 614, 51],⟨areaIndex (3,5,9),true,(462873/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(462873/1000000)⟩, ⟨areaIndex (3,4,9),true,(307057/1000000)⟩, ⟨areaIndex (2,3,4),true,(388561/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(430037/1000000)⟩, ⟨areaIndex (1,3,4),true,(128847/250000)⟩, ⟨areaIndex (1,2,3),true,(434317/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(58721/125000)⟩, ⟨areaIndex (0,4,7),true,(468347/1000000)⟩, ⟨areaIndex (0,3,9),true,(520699/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(17113/40000)⟩, ⟨areaIndex (0,1,4),true,(32039/100000)⟩, ⟨areaIndex (2,3,5),true,(178589/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 80,[616, 615, 28],⟨areaIndex (3,8,9),true,(37481/125000)⟩⟩, .regular ⟨.polynomial 3,[659, 648, 657, 59, 21],⟨areaIndex (0,4,6),true,(134473/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[667, 33, 658, 7, 601],⟨areaIndex (1,2,6),true,(25091/250000)⟩⟩, .regular ⟨.polynomial 84,[662, 17, 73, 633, 514],⟨areaIndex (0,2,7),true,(356309/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[9, 18, 36, 634, 515],⟨areaIndex (1,2,7),true,(124279/500000)⟩⟩, .regular ⟨.polynomial 86,[7, 41, 633, 632, 516],⟨areaIndex (2,4,9),true,(95463/500000)⟩⟩,
   .regular ⟨.polynomial 87,[10, 636, 646, 8, 593],⟨areaIndex (3,4,7),true,(60567/500000)⟩⟩, .regular ⟨.polynomial 12,[665, 614, 14, 1, 596],⟨areaIndex (2,4,7),true,(174929/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[671, 44, 53, 40, 588],⟨areaIndex (0,2,5),true,(29659/100000)⟩⟩, .regular ⟨.polynomial 88,[636, 9, 45, 629, 520],⟨areaIndex (4,5,9),true,(118247/500000)⟩⟩,
   .regular ⟨.polynomial 112,[11, 671, 50, 663, 51, 68, 594],⟨areaIndex (0,8,9),true,(14021/50000)⟩⟩, .regular ⟨.polynomial 114,[634, 52, 616, 16, 47, 70, 594],⟨areaIndex (2,8,9),true,(166169/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(166169/1000000)⟩, ⟨areaIndex (0,8,9),true,(14021/50000)⟩, ⟨areaIndex (4,5,9),true,(118247/500000)⟩,
   ⟨areaIndex (0,2,5),true,(29659/100000)⟩, ⟨areaIndex (2,4,7),true,(174929/1000000)⟩, ⟨areaIndex (3,4,7),true,(60567/500000)⟩,
   ⟨areaIndex (2,4,9),true,(95463/500000)⟩, ⟨areaIndex (1,2,7),true,(124279/500000)⟩, ⟨areaIndex (0,2,7),true,(356309/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(25091/250000)⟩, ⟨areaIndex (0,4,6),true,(134473/1000000)⟩, ⟨areaIndex (3,8,9),true,(37481/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 89,[18, 647, 25, 22, 527, 650, 41],⟨areaIndex (0,5,8),true,(24723/125000)⟩⟩, .regular ⟨.polynomial 23,[618, 17, 12, 651, 13, 648, 594],⟨areaIndex (3,5,8),true,(204199/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[673, 647, 51, 676, 667, 11, 34],⟨areaIndex (1,3,6),true,(4593/25000)⟩⟩, .regular ⟨.polynomial 25,[642, 676, 667, 27, 6, 650, 613],⟨areaIndex (1,5,8),true,(190149/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[19, 644, 623, 21, 56, 646, 595],⟨areaIndex (1,7,9),true,(223653/1000000)⟩⟩, .regular ⟨.polynomial 102,[76, 53, 16, 49, 58, 640, 528],⟨areaIndex (1,8,9),true,(280353/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[672, 69, 665, 19, 671, 52, 607],⟨areaIndex (3,6,8),true,(49963/500000)⟩⟩, .regular ⟨.polynomial 30,[69, 624, 672, 58, 680, 19, 607],⟨areaIndex (1,3,8),true,(245201/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[30, 625, 655, 65, 681, 10, 600],⟨areaIndex (0,4,8),true,(157537/1000000)⟩⟩, .regular ⟨.polynomial 93,[39, 626, 536, 60, 682, 73, 609],⟨areaIndex (1,7,8),true,(184039/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 627, 537, 58, 70, 74, 610],⟨areaIndex (2,7,8),true,(182857/1000000)⟩⟩, .regular ⟨.polynomial 33,[688, 4, 28, 670, 682, 656, 627],⟨areaIndex (2,6,8),true,(197957/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(197957/1000000)⟩, ⟨areaIndex (2,7,8),true,(182857/1000000)⟩, ⟨areaIndex (1,7,8),true,(184039/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(157537/1000000)⟩, ⟨areaIndex (1,3,8),true,(245201/1000000)⟩, ⟨areaIndex (3,6,8),true,(49963/500000)⟩,
   ⟨areaIndex (1,8,9),true,(280353/1000000)⟩, ⟨areaIndex (1,7,9),true,(223653/1000000)⟩, ⟨areaIndex (1,5,8),true,(190149/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(4593/25000)⟩, ⟨areaIndex (3,5,8),true,(204199/1000000)⟩, ⟨areaIndex (0,5,8),true,(24723/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 34,[65, 671, 32, 657, 57, 5, 628],⟨areaIndex (6,8,9),true,(34567/200000)⟩⟩, .regular ⟨.polynomial 36,[684, 632, 34, 646, 683, 640, 604],⟨areaIndex (0,7,9),true,(285313/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[646, 647, 653, 641, 37, 633, 605],⟨areaIndex (5,7,9),true,(23571/125000)⟩⟩, .regular ⟨.polynomial 39,[29, 632, 647, 15, 654, 26, 538],⟨areaIndex (4,8,9),true,(186721/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[690, 682, 13],⟨areaIndex (0,1,3),true,(9243/25000)⟩⟩, .regular ⟨.polynomial 41,[691, 27, 666],⟨areaIndex (0,1,4),true,(320473/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[686, 677, 6],⟨areaIndex (0,2,8),true,(383957/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 546, 56],⟨areaIndex (0,4,7),true,(93721/200000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 621, 4],⟨areaIndex (0,8,9),false,(535879/1000000)⟩⟩, .regular ⟨.polynomial 96,[20, 22, 638],⟨areaIndex (0,5,9),true,(142801/250000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 674, 664],⟨areaIndex (1,2,3),true,(217279/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 670, 54],⟨areaIndex (1,3,4),true,(515747/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(515747/1000000)⟩, ⟨areaIndex (1,2,3),true,(217279/500000)⟩, ⟨areaIndex (0,5,9),true,(142801/250000)⟩,
   ⟨areaIndex (0,8,9),false,(535879/1000000)⟩, ⟨areaIndex (0,4,7),true,(93721/200000)⟩, ⟨areaIndex (0,2,8),true,(383957/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(320473/1000000)⟩, ⟨areaIndex (0,1,3),true,(9243/25000)⟩, ⟨areaIndex (4,8,9),true,(186721/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(23571/125000)⟩, ⟨areaIndex (0,7,9),true,(285313/1000000)⟩, ⟨areaIndex (6,8,9),true,(34567/200000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 104,[16, 20, 22],⟨areaIndex (1,3,5),true,(639549/1000000)⟩⟩, .regular ⟨.polynomial 49,[677, 20, 652],⟨areaIndex (1,3,9),true,(409653/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[673, 20, 10],⟨areaIndex (1,4,9),true,(280037/500000)⟩⟩, .regular ⟨.polynomial 105,[23, 21, 644],⟨areaIndex (1,5,9),true,(281751/500000)⟩⟩,
   .regular ⟨.polynomial 51,[670, 32, 33],⟨areaIndex (2,3,4),true,(389063/1000000)⟩⟩, .regular ⟨.polynomial 52,[671, 18, 657],⟨areaIndex (2,3,8),true,(368857/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[665, 30, 647],⟨areaIndex (2,5,9),true,(352169/1000000)⟩⟩, .regular ⟨.polynomial 97,[36, 658, 650],⟨areaIndex (3,4,9),true,(153567/500000)⟩⟩,
   .regular ⟨.polynomial 106,[653, 16, 19],⟨areaIndex (4,6,9),true,(113139/250000)⟩⟩, .support 58 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [706, 12] ⟨areaIndex (0,1,9),true,(132851/1000000)⟩,
   .regular ⟨.polynomial 62,[11],⟨areaIndex (1,2,5),true,(217279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[73, 680, 694, 709, 706, 12, 5],⟨areaIndex (2,3,6),true,(118549/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(118549/250000)⟩, ⟨areaIndex (1,2,5),true,(217279/500000)⟩, ⟨areaIndex (0,1,9),true,(132851/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(113139/250000)⟩, ⟨areaIndex (3,4,9),true,(153567/500000)⟩, ⟨areaIndex (2,5,9),true,(352169/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(368857/1000000)⟩, ⟨areaIndex (2,3,4),true,(389063/1000000)⟩, ⟨areaIndex (1,5,9),true,(281751/500000)⟩,
   ⟨areaIndex (1,4,9),true,(280037/500000)⟩, ⟨areaIndex (1,3,9),true,(409653/1000000)⟩, ⟨areaIndex (1,3,5),true,(639549/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,2,4, true⟩,[647, 0, 702, 704, 646, 7],⟨areaIndex (2,4,6),false,(124963/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[648, 679, 73, 45, 19, 635, 633],⟨areaIndex (1,4,7),false,(631213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[648, 675, 29, 19, 24, 671, 657],⟨areaIndex (7,8,9),true,(56931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[71, 27, 698, 707, 709, 30],⟨areaIndex (0,4,6),true,(134513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[640, 657, 41, 39, 654, 652],⟨areaIndex (0,1,8),false,(345007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[641, 658, 42, 40, 21, 549, 660],⟨areaIndex (4,7,8),true,(153563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[641, 684, 694, 49, 25, 713],⟨areaIndex (0,3,7),true,(8909/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[642, 685, 695, 50, 8, 566],⟨areaIndex (2,5,7),false,(605681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[643, 686, 696, 51, 20, 15],⟨areaIndex (3,4,7),true,(121249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[644, 687, 697, 52, 20, 68],⟨areaIndex (3,5,7),true,(181431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[8, 4, 36, 693, 723, 656, 654],⟨areaIndex (0,2,8),false,(58853/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[639, 664, 41, 43, 23, 679, 15],⟨areaIndex (3,4,8),true,(177733/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(177733/1000000)⟩, ⟨areaIndex (0,2,8),false,(58853/100000)⟩, ⟨areaIndex (3,5,7),true,(181431/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(121249/1000000)⟩, ⟨areaIndex (2,5,7),false,(605681/1000000)⟩, ⟨areaIndex (0,3,7),true,(8909/62500)⟩,
   ⟨areaIndex (4,7,8),true,(153563/1000000)⟩, ⟨areaIndex (0,1,8),false,(345007/1000000)⟩, ⟨areaIndex (0,4,6),true,(134513/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(56931/500000)⟩, ⟨areaIndex (1,4,7),false,(631213/1000000)⟩, ⟨areaIndex (2,4,6),false,(124963/200000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[571, 2, 74, 690, 725, 31, 723],⟨areaIndex (0,1,7),true,(55753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[572, 3, 75, 691, 26, 14],⟨areaIndex (1,2,7),true,(31091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,2,3, true⟩,[13, 671, 38, 687, 641, 637],⟨areaIndex (2,3,8),false,(134459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 76, 40, 686, 690, 559],⟨areaIndex (4,5,8),true,(98591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[641, 671, 679, 7, 75, 691, 21],⟨areaIndex (2,5,7),true,(426471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[642, 672, 680, 8, 51, 1, 670],⟨areaIndex (5,7,8),true,(22909/200000)⟩⟩,
   .support 110 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [31, 3] ⟨areaIndex (1,2,8),true,(31681/125000)⟩, .regular ⟨.polynomial 66,[683, 1],⟨areaIndex (2,3,5),true,(142879/200000)⟩⟩,
   .regular ⟨.polynomial 67,[730, 16, 705],⟨areaIndex (0,1,4),true,(320513/1000000)⟩⟩, .regular ⟨.polynomial 68,[722, 48, 9],⟨areaIndex (0,3,4),true,(42827/100000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 44, 685],⟨areaIndex (0,3,9),true,(520857/1000000)⟩⟩, .regular ⟨.polynomial 99,[50, 586, 17],⟨areaIndex (0,4,7),true,(234363/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(234363/500000)⟩, ⟨areaIndex (0,3,9),true,(520857/1000000)⟩, ⟨areaIndex (0,3,4),true,(42827/100000)⟩,
   ⟨areaIndex (0,1,4),true,(320513/1000000)⟩, ⟨areaIndex (2,3,5),true,(142879/200000)⟩, ⟨areaIndex (1,2,8),true,(31681/125000)⟩,
   ⟨areaIndex (5,7,8),true,(22909/200000)⟩, ⟨areaIndex (2,5,7),true,(426471/1000000)⟩, ⟨areaIndex (4,5,8),true,(98591/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(134459/250000)⟩, ⟨areaIndex (1,2,7),true,(31091/125000)⟩, ⟨areaIndex (0,1,7),true,(55753/250000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 70,[59, 587, 6],⟨areaIndex (0,5,7),true,(93991/200000)⟩⟩, .regular ⟨.polynomial 72,[11, 713, 703],⟨areaIndex (1,2,3),true,(54341/125000)⟩⟩,
   .regular ⟨.polynomial 73,[54, 709, 14],⟨areaIndex (1,3,4),true,(257967/500000)⟩⟩, .regular ⟨.polynomial 75,[710, 53, 21],⟨areaIndex (1,4,7),true,(215301/500000)⟩⟩,
   .regular ⟨.polynomial 100,[706, 68, 19],⟨areaIndex (2,3,4),true,(194589/500000)⟩⟩, .regular ⟨.polynomial 1,[20, 692, 684],⟨areaIndex (3,4,9),true,(307249/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[20, 693, 51],⟨areaIndex (3,5,9),true,(462999/1000000)⟩⟩, .regular ⟨.polynomial 80,[695, 694, 28],⟨areaIndex (3,8,9),true,(149931/500000)⟩⟩,
   .regular ⟨.polynomial 3,[738, 727, 736, 59, 21],⟨areaIndex (0,4,6),true,(841/6250)⟩⟩, .regular ⟨.polynomial 101,[746, 33, 737, 7, 680],⟨areaIndex (1,2,6),true,(50219/500000)⟩⟩,
   .regular ⟨.polynomial 84,[741, 17, 73, 712, 593],⟨areaIndex (0,2,7),true,(356729/1000000)⟩⟩, .regular ⟨.polynomial 85,[9, 18, 36, 713, 594],⟨areaIndex (1,2,7),true,(124483/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124483/500000)⟩, ⟨areaIndex (0,2,7),true,(356729/1000000)⟩, ⟨areaIndex (1,2,6),true,(50219/500000)⟩,
   ⟨areaIndex (0,4,6),true,(841/6250)⟩, ⟨areaIndex (3,8,9),true,(149931/500000)⟩, ⟨areaIndex (3,5,9),true,(462999/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(307249/1000000)⟩, ⟨areaIndex (2,3,4),true,(194589/500000)⟩, ⟨areaIndex (1,4,7),true,(215301/500000)⟩,
   ⟨areaIndex (1,3,4),true,(257967/500000)⟩, ⟨areaIndex (1,2,3),true,(54341/125000)⟩, ⟨areaIndex (0,5,7),true,(93991/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 86,[7, 41, 712, 711, 595],⟨areaIndex (2,4,9),true,(191381/1000000)⟩⟩, .regular ⟨.polynomial 87,[10, 715, 725, 8, 672],⟨areaIndex (3,4,7),true,(12129/100000)⟩⟩,
   .regular ⟨.polynomial 12,[744, 693, 14, 1, 675],⟨areaIndex (2,4,7),true,(175253/1000000)⟩⟩, .regular ⟨.polynomial 113,[750, 44, 53, 40, 667],⟨areaIndex (0,2,5),true,(148737/500000)⟩⟩,
   .regular ⟨.polynomial 88,[715, 9, 45, 708, 599],⟨areaIndex (4,5,9),true,(1183/5000)⟩⟩, .regular ⟨.polynomial 112,[11, 750, 50, 742, 51, 68, 673],⟨areaIndex (0,8,9),true,(140453/500000)⟩⟩,
   .regular ⟨.polynomial 114,[713, 52, 695, 16, 47, 70, 673],⟨areaIndex (2,8,9),true,(41629/250000)⟩⟩, .regular ⟨.polynomial 89,[18, 726, 25, 22, 606, 729, 41],⟨areaIndex (0,5,8),true,(19787/100000)⟩⟩,
   .regular ⟨.polynomial 23,[697, 17, 12, 730, 13, 727, 673],⟨areaIndex (3,5,8),true,(51069/250000)⟩⟩, .regular ⟨.polynomial 24,[752, 726, 51, 755, 746, 11, 34],⟨areaIndex (1,3,6),true,(11489/62500)⟩⟩,
   .regular ⟨.polynomial 25,[721, 755, 746, 27, 6, 729, 692],⟨areaIndex (1,5,8),true,(47571/250000)⟩⟩, .regular ⟨.polynomial 91,[19, 723, 702, 21, 56, 725, 674],⟨areaIndex (1,7,9),true,(6999/31250)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6999/31250)⟩, ⟨areaIndex (1,5,8),true,(47571/250000)⟩, ⟨areaIndex (1,3,6),true,(11489/62500)⟩,
   ⟨areaIndex (3,5,8),true,(51069/250000)⟩, ⟨areaIndex (0,5,8),true,(19787/100000)⟩, ⟨areaIndex (2,8,9),true,(41629/250000)⟩,
   ⟨areaIndex (0,8,9),true,(140453/500000)⟩, ⟨areaIndex (4,5,9),true,(1183/5000)⟩, ⟨areaIndex (0,2,5),true,(148737/500000)⟩,
   ⟨areaIndex (2,4,7),true,(175253/1000000)⟩, ⟨areaIndex (3,4,7),true,(12129/100000)⟩, ⟨areaIndex (2,4,9),true,(191381/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 102,[76, 53, 16, 49, 58, 719, 607],⟨areaIndex (1,8,9),true,(280879/1000000)⟩⟩, .regular ⟨.polynomial 109,[751, 69, 744, 19, 750, 52, 686],⟨areaIndex (3,6,8),true,(20003/200000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 703, 751, 58, 759, 19, 686],⟨areaIndex (1,3,8),true,(122689/500000)⟩⟩, .regular ⟨.polynomial 92,[30, 704, 734, 65, 760, 10, 679],⟨areaIndex (0,4,8),true,(19711/125000)⟩⟩,
   .regular ⟨.polynomial 93,[39, 705, 615, 60, 761, 73, 688],⟨areaIndex (1,7,8),true,(92129/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 706, 616, 58, 70, 74, 689],⟨areaIndex (2,7,8),true,(91513/500000)⟩⟩,
   .regular ⟨.polynomial 33,[767, 4, 28, 749, 761, 735, 706],⟨areaIndex (2,6,8),true,(99019/500000)⟩⟩, .regular ⟨.polynomial 34,[65, 750, 32, 736, 57, 5, 707],⟨areaIndex (6,8,9),true,(86499/500000)⟩⟩,
   .regular ⟨.polynomial 36,[763, 711, 34, 725, 762, 719, 683],⟨areaIndex (0,7,9),true,(285383/1000000)⟩⟩, .regular ⟨.polynomial 38,[725, 726, 732, 720, 37, 712, 684],⟨areaIndex (5,7,9),true,(94287/500000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 711, 726, 15, 733, 26, 617],⟨areaIndex (4,8,9),true,(93413/500000)⟩⟩, .regular ⟨.polynomial 40,[769, 761, 13],⟨areaIndex (0,1,3),true,(11557/31250)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(11557/31250)⟩, ⟨areaIndex (4,8,9),true,(93413/500000)⟩, ⟨areaIndex (5,7,9),true,(94287/500000)⟩,
   ⟨areaIndex (0,7,9),true,(285383/1000000)⟩, ⟨areaIndex (6,8,9),true,(86499/500000)⟩, ⟨areaIndex (2,6,8),true,(99019/500000)⟩,
   ⟨areaIndex (2,7,8),true,(91513/500000)⟩, ⟨areaIndex (1,7,8),true,(92129/500000)⟩, ⟨areaIndex (0,4,8),true,(19711/125000)⟩,
   ⟨areaIndex (1,3,8),true,(122689/500000)⟩, ⟨areaIndex (3,6,8),true,(20003/200000)⟩, ⟨areaIndex (1,8,9),true,(280879/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 41,[770, 27, 745],⟨areaIndex (0,1,4),true,(4007/12500)⟩⟩, .regular ⟨.polynomial 42,[765, 756, 6],⟨areaIndex (0,2,8),true,(192019/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 625, 56],⟨areaIndex (0,4,7),true,(468877/1000000)⟩⟩, .regular ⟨.polynomial 96,[19, 21, 716],⟨areaIndex (0,5,9),true,(8934/15625)⟩⟩,
   .regular ⟨.polynomial 46,[28, 752, 742],⟨areaIndex (1,2,3),true,(217483/500000)⟩⟩, .regular ⟨.polynomial 48,[14, 748, 53],⟨areaIndex (1,3,4),true,(516111/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[15, 19, 21],⟨areaIndex (1,3,5),true,(319969/500000)⟩⟩, .regular ⟨.polynomial 49,[755, 19, 730],⟨areaIndex (1,3,9),true,(25623/62500)⟩⟩,
   .regular ⟨.polynomial 50,[751, 19, 9],⟨areaIndex (1,4,9),true,(112141/200000)⟩⟩, .regular ⟨.polynomial 105,[22, 20, 722],⟨areaIndex (1,5,9),true,(564163/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[748, 31, 32],⟨areaIndex (2,3,4),true,(389543/1000000)⟩⟩, .regular ⟨.polynomial 52,[749, 17, 735],⟨areaIndex (2,3,8),true,(184513/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(184513/500000)⟩, ⟨areaIndex (2,3,4),true,(389543/1000000)⟩, ⟨areaIndex (1,5,9),true,(564163/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(112141/200000)⟩, ⟨areaIndex (1,3,9),true,(25623/62500)⟩, ⟨areaIndex (1,3,5),true,(319969/500000)⟩,
   ⟨areaIndex (1,3,4),true,(516111/1000000)⟩, ⟨areaIndex (1,2,3),true,(217483/500000)⟩, ⟨areaIndex (0,5,9),true,(8934/15625)⟩,
   ⟨areaIndex (0,4,7),true,(468877/1000000)⟩, ⟨areaIndex (0,2,8),true,(192019/500000)⟩, ⟨areaIndex (0,1,4),true,(4007/12500)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 53,[743, 29, 725],⟨areaIndex (2,5,9),true,(88129/250000)⟩⟩, .regular ⟨.polynomial 97,[35, 736, 728],⟨areaIndex (3,4,9),true,(30729/100000)⟩⟩,
   .regular ⟨.polynomial 106,[731, 15, 18],⟨areaIndex (4,6,9),true,(56603/125000)⟩⟩, .regular ⟨.polynomial 62,[10],⟨areaIndex (1,2,5),true,(217483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[727, 761, 43, 786, 69, 764, 38],⟨areaIndex (3,6,7),true,(107463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[72, 758, 772, 787, 784, 12, 5],⟨areaIndex (2,3,6),true,(593/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,4, true⟩,[725, 0, 780, 782, 724, 7],⟨areaIndex (2,4,6),false,(312381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[726, 757, 72, 44, 18, 713, 711],⟨areaIndex (1,4,7),false,(78897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[726, 753, 28, 18, 23, 749, 735],⟨areaIndex (7,8,9),true,(11387/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[70, 26, 776, 785, 787, 29],⟨areaIndex (0,4,6),true,(16823/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[718, 735, 40, 38, 732, 730],⟨areaIndex (0,1,8),false,(17249/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[719, 736, 41, 39, 20, 627, 738],⟨areaIndex (4,7,8),true,(38407/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(38407/250000)⟩, ⟨areaIndex (0,1,8),false,(17249/50000)⟩, ⟨areaIndex (0,4,6),true,(16823/125000)⟩,
   ⟨areaIndex (7,8,9),true,(11387/100000)⟩, ⟨areaIndex (1,4,7),false,(78897/125000)⟩, ⟨areaIndex (2,4,6),false,(312381/500000)⟩,
   ⟨areaIndex (2,3,6),true,(593/1250)⟩, ⟨areaIndex (3,6,7),true,(107463/1000000)⟩, ⟨areaIndex (1,2,5),true,(217483/500000)⟩,
   ⟨areaIndex (4,6,9),true,(56603/125000)⟩, ⟨areaIndex (3,4,9),true,(30729/100000)⟩, ⟨areaIndex (2,5,9),true,(88129/250000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[719, 762, 772, 48, 24, 791],⟨areaIndex (0,3,7),true,(71279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[720, 763, 773, 49, 9, 644],⟨areaIndex (2,5,7),false,(302813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[721, 764, 774, 50, 20, 15],⟨areaIndex (3,4,7),true,(60681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[722, 765, 775, 51, 20, 67],⟨areaIndex (3,5,7),true,(11343/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[723, 766, 776, 52, 769, 33, 38],⟨areaIndex (6,7,8),true,(13699/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[9, 5, 36, 772, 802, 735, 733],⟨areaIndex (0,2,8),false,(588417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[718, 743, 41, 43, 24, 758, 16],⟨areaIndex (3,4,8),true,(177831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[650, 3, 74, 769, 804, 31, 802],⟨areaIndex (0,1,7),true,(111581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[651, 4, 75, 770, 27, 16],⟨areaIndex (1,2,7),true,(1557/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,3, true⟩,[14, 750, 38, 766, 720, 716],⟨areaIndex (2,3,8),false,(537817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 76, 40, 765, 769, 638],⟨areaIndex (4,5,8),true,(49313/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[720, 750, 758, 8, 75, 770, 22],⟨areaIndex (2,5,7),true,(426697/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(426697/1000000)⟩, ⟨areaIndex (4,5,8),true,(49313/500000)⟩, ⟨areaIndex (2,3,8),false,(537817/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1557/6250)⟩, ⟨areaIndex (0,1,7),true,(111581/500000)⟩, ⟨areaIndex (3,4,8),true,(177831/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(588417/1000000)⟩, ⟨areaIndex (6,7,8),true,(13699/125000)⟩, ⟨areaIndex (3,5,7),true,(11343/62500)⟩,
   ⟨areaIndex (3,4,7),true,(60681/500000)⟩, ⟨areaIndex (2,5,7),false,(302813/500000)⟩, ⟨areaIndex (0,3,7),true,(71279/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[721, 751, 759, 9, 51, 1, 749],⟨areaIndex (5,7,8),true,(22913/200000)⟩⟩, .support 110 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [32, 3] ⟨areaIndex (1,2,8),true,(63423/250000)⟩,
   .regular ⟨.polynomial 66,[762, 1],⟨areaIndex (2,3,5),true,(142883/200000)⟩⟩, .regular ⟨.polynomial 67,[809, 17, 784],⟨areaIndex (0,1,4),true,(40073/125000)⟩⟩,
   .regular ⟨.polynomial 68,[801, 48, 9],⟨areaIndex (0,3,4),true,(428519/1000000)⟩⟩, .regular ⟨.polynomial 99,[49, 664, 17],⟨areaIndex (0,4,7),true,(234471/500000)⟩⟩,
   .regular ⟨.polynomial 70,[58, 665, 5],⟨areaIndex (0,5,7),true,(470061/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 791, 781],⟨areaIndex (1,2,3),true,(5439/12500)⟩⟩,
   .regular ⟨.polynomial 73,[53, 787, 13],⟨areaIndex (1,3,4),true,(516209/1000000)⟩⟩, .regular ⟨.polynomial 75,[788, 52, 21],⟨areaIndex (1,4,7),true,(215443/500000)⟩⟩,
   .regular ⟨.polynomial 100,[784, 67, 19],⟨areaIndex (2,3,4),true,(77923/200000)⟩⟩, .regular ⟨.polynomial 1,[20, 770, 762],⟨areaIndex (3,4,9),true,(153681/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(153681/500000)⟩, ⟨areaIndex (2,3,4),true,(77923/200000)⟩, ⟨areaIndex (1,4,7),true,(215443/500000)⟩,
   ⟨areaIndex (1,3,4),true,(516209/1000000)⟩, ⟨areaIndex (1,2,3),true,(5439/12500)⟩, ⟨areaIndex (0,5,7),true,(470061/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(234471/500000)⟩, ⟨areaIndex (0,3,4),true,(428519/1000000)⟩, ⟨areaIndex (0,1,4),true,(40073/125000)⟩,
   ⟨areaIndex (2,3,5),true,(142883/200000)⟩, ⟨areaIndex (1,2,8),true,(63423/250000)⟩, ⟨areaIndex (5,7,8),true,(22913/200000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 108,[20, 771, 50],⟨areaIndex (3,5,9),true,(231531/500000)⟩⟩, .regular ⟨.polynomial 80,[773, 772, 28],⟨areaIndex (3,8,9),true,(29987/100000)⟩⟩,
   .regular ⟨.polynomial 115,[767, 26, 21],⟨areaIndex (4,6,7),true,(17811/50000)⟩⟩, .regular ⟨.polynomial 3,[817, 806, 815, 59, 21],⟨areaIndex (0,4,6),true,(13461/100000)⟩⟩,
   .regular ⟨.polynomial 101,[825, 34, 816, 8, 759],⟨areaIndex (1,2,6),true,(12563/125000)⟩⟩, .regular ⟨.polynomial 84,[820, 17, 73, 791, 672],⟨areaIndex (0,2,7),true,(356993/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[10, 18, 38, 792, 673],⟨areaIndex (1,2,7),true,(249301/1000000)⟩⟩, .regular ⟨.polynomial 86,[8, 42, 791, 790, 674],⟨areaIndex (2,4,9),true,(191699/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[11, 794, 804, 9, 751],⟨areaIndex (3,4,7),true,(24277/200000)⟩⟩, .regular ⟨.polynomial 12,[823, 772, 15, 1, 754],⟨areaIndex (2,4,7),true,(17547/100000)⟩⟩,
   .regular ⟨.polynomial 113,[829, 45, 54, 42, 746],⟨areaIndex (0,2,5),true,(149009/500000)⟩⟩, .regular ⟨.polynomial 88,[794, 10, 46, 787, 678],⟨areaIndex (4,5,9),true,(236663/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(236663/1000000)⟩, ⟨areaIndex (0,2,5),true,(149009/500000)⟩, ⟨areaIndex (2,4,7),true,(17547/100000)⟩,
   ⟨areaIndex (3,4,7),true,(24277/200000)⟩, ⟨areaIndex (2,4,9),true,(191699/1000000)⟩, ⟨areaIndex (1,2,7),true,(249301/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(356993/1000000)⟩, ⟨areaIndex (1,2,6),true,(12563/125000)⟩, ⟨areaIndex (0,4,6),true,(13461/100000)⟩,
   ⟨areaIndex (4,6,7),true,(17811/50000)⟩, ⟨areaIndex (3,8,9),true,(29987/100000)⟩, ⟨areaIndex (3,5,9),true,(231531/500000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 112,[12, 829, 51, 821, 52, 68, 752],⟨areaIndex (0,8,9),true,(140593/500000)⟩⟩, .regular ⟨.polynomial 114,[792, 53, 774, 17, 48, 70, 752],⟨areaIndex (2,8,9),true,(166731/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[19, 805, 25, 22, 685, 808, 42],⟨areaIndex (0,5,8),true,(1237/6250)⟩⟩, .regular ⟨.polynomial 23,[776, 18, 13, 809, 14, 806, 752],⟨areaIndex (3,5,8),true,(40863/200000)⟩⟩,
   .regular ⟨.polynomial 24,[831, 805, 52, 834, 825, 11, 34],⟨areaIndex (1,3,6),true,(183897/1000000)⟩⟩, .regular ⟨.polynomial 25,[800, 834, 825, 27, 6, 808, 771],⟨areaIndex (1,5,8),true,(47593/250000)⟩⟩,
   .regular ⟨.polynomial 91,[20, 802, 781, 22, 57, 804, 753],⟨areaIndex (1,7,9),true,(224173/1000000)⟩⟩, .regular ⟨.polynomial 116,[16, 803, 782, 49, 52, 805, 754],⟨areaIndex (6,7,9),true,(100831/500000)⟩⟩,
   .regular ⟨.polynomial 109,[830, 69, 823, 20, 829, 53, 765],⟨areaIndex (3,6,8),true,(50033/500000)⟩⟩, .regular ⟨.polynomial 30,[69, 782, 830, 59, 838, 20, 765],⟨areaIndex (1,3,8),true,(122739/500000)⟩⟩,
   .regular ⟨.polynomial 92,[30, 783, 813, 66, 839, 10, 758],⟨areaIndex (0,4,8),true,(15777/100000)⟩⟩, .regular ⟨.polynomial 93,[39, 784, 694, 61, 840, 73, 767],⟨areaIndex (1,7,8),true,(36879/200000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(36879/200000)⟩, ⟨areaIndex (0,4,8),true,(15777/100000)⟩, ⟨areaIndex (1,3,8),true,(122739/500000)⟩,
   ⟨areaIndex (3,6,8),true,(50033/500000)⟩, ⟨areaIndex (6,7,9),true,(100831/500000)⟩, ⟨areaIndex (1,7,9),true,(224173/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(47593/250000)⟩, ⟨areaIndex (1,3,6),true,(183897/1000000)⟩, ⟨areaIndex (3,5,8),true,(40863/200000)⟩,
   ⟨areaIndex (0,5,8),true,(1237/6250)⟩, ⟨areaIndex (2,8,9),true,(166731/1000000)⟩, ⟨areaIndex (0,8,9),true,(140593/500000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 31,[18, 785, 695, 59, 70, 74, 768],⟨areaIndex (2,7,8),true,(5723/31250)⟩⟩, .regular ⟨.polynomial 33,[846, 4, 29, 828, 840, 814, 785],⟨areaIndex (2,6,8),true,(198109/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[841, 789, 33, 803, 840, 797, 761],⟨areaIndex (0,7,9),true,(142711/500000)⟩⟩, .regular ⟨.polynomial 38,[803, 804, 810, 798, 36, 790, 762],⟨areaIndex (5,7,9),true,(188577/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[846, 24, 821],⟨areaIndex (0,1,4),true,(32061/100000)⟩⟩, .regular ⟨.polynomial 42,[841, 832, 3],⟨areaIndex (0,2,8),true,(384109/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[839, 15, 14],⟨areaIndex (0,3,5),true,(99047/200000)⟩⟩, .regular ⟨.polynomial 117,[54, 4, 802],⟨areaIndex (0,3,9),true,(26049/50000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 703, 56],⟨areaIndex (0,4,7),true,(14657/31250)⟩⟩, .regular ⟨.polynomial 96,[18, 20, 794],⟨areaIndex (0,5,9),true,(286053/500000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 830, 820],⟨areaIndex (1,2,3),true,(435301/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 826, 52],⟨areaIndex (1,3,4),true,(516309/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(516309/1000000)⟩, ⟨areaIndex (1,2,3),true,(435301/1000000)⟩, ⟨areaIndex (0,5,9),true,(286053/500000)⟩,
   ⟨areaIndex (0,4,7),true,(14657/31250)⟩, ⟨areaIndex (0,3,9),true,(26049/50000)⟩, ⟨areaIndex (0,3,5),true,(99047/200000)⟩,
   ⟨areaIndex (0,2,8),true,(384109/1000000)⟩, ⟨areaIndex (0,1,4),true,(32061/100000)⟩, ⟨areaIndex (5,7,9),true,(188577/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(142711/500000)⟩, ⟨areaIndex (2,6,8),true,(198109/1000000)⟩, ⟨areaIndex (2,7,8),true,(5723/31250)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 104,[14, 18, 20],⟨areaIndex (1,3,5),true,(128033/200000)⟩⟩, .regular ⟨.polynomial 49,[833, 18, 808],⟨areaIndex (1,3,9),true,(410173/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[829, 14, 62],⟨areaIndex (1,4,7),true,(431023/1000000)⟩⟩, .regular ⟨.polynomial 51,[825, 29, 30],⟨areaIndex (2,3,4),true,(77971/200000)⟩⟩,
   .regular ⟨.polynomial 52,[826, 15, 812],⟨areaIndex (2,3,8),true,(23071/62500)⟩⟩, .regular ⟨.polynomial 53,[820, 27, 802],⟨areaIndex (2,5,9),true,(352731/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[59, 21, 807],⟨areaIndex (3,4,6),true,(370897/1000000)⟩⟩, .regular ⟨.polynomial 120,[74, 814, 23],⟨areaIndex (3,6,9),true,(3217/8000)⟩⟩,
   .regular ⟨.polynomial 62,[9],⟨areaIndex (1,2,5),true,(435301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 6,0,5, true⟩,[805, 28, 855, 863, 864, 14],⟨areaIndex (0,5,6),true,(47403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[71, 835, 849, 864, 861, 11, 5],⟨areaIndex (2,3,6),true,(474549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[801, 828, 24, 17, 20, 824, 810],⟨areaIndex (7,8,9),true,(56937/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(56937/500000)⟩, ⟨areaIndex (2,3,6),true,(474549/1000000)⟩, ⟨areaIndex (0,5,6),true,(47403/500000)⟩,
   ⟨areaIndex (1,2,5),true,(435301/1000000)⟩, ⟨areaIndex (3,6,9),true,(3217/8000)⟩, ⟨areaIndex (3,4,6),true,(370897/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(352731/1000000)⟩, ⟨areaIndex (2,3,8),true,(23071/62500)⟩, ⟨areaIndex (2,3,4),true,(77971/200000)⟩,
   ⟨areaIndex (1,4,7),true,(431023/1000000)⟩, ⟨areaIndex (1,3,9),true,(410173/1000000)⟩, ⟨areaIndex (1,3,5),true,(128033/200000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,0,4, true⟩,[66, 22, 851, 860, 862, 25],⟨areaIndex (0,4,6),true,(134623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[793, 810, 36, 34, 16, 701, 812],⟨areaIndex (4,7,8),true,(30733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[793, 836, 846, 43, 5, 717],⟨areaIndex (2,5,7),false,(605581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[794, 837, 847, 44, 15, 11],⟨areaIndex (3,4,7),true,(121431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[795, 838, 848, 45, 15, 61],⟨areaIndex (3,5,7),true,(181521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[720, 0, 65, 839, 18, 8],⟨areaIndex (1,2,7),true,(12471/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 65, 29, 833, 837, 706],⟨areaIndex (4,5,8),true,(49323/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[788, 818, 826, 3, 64, 838, 13],⟨areaIndex (2,5,7),true,(426837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[789, 819, 827, 4, 40, 1, 817],⟨areaIndex (5,7,8),true,(7161/62500)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(7161/62500)⟩, ⟨areaIndex (2,5,7),true,(426837/1000000)⟩, ⟨areaIndex (4,5,8),true,(49323/500000)⟩,
   ⟨areaIndex (1,2,7),true,(12471/50000)⟩, ⟨areaIndex (3,5,7),true,(181521/1000000)⟩, ⟨areaIndex (3,4,7),true,(121431/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(605581/1000000)⟩, ⟨areaIndex (4,7,8),true,(30733/200000)⟩, ⟨areaIndex (0,4,6),true,(134623/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(32061/100000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(26049/50000)⟩, ⟨areaIndex (0,4,6),true,(134623/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(15777/100000)⟩, ⟨areaIndex (0,5,6),true,(47403/500000)⟩, ⟨areaIndex (0,5,9),true,(286053/500000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(78813/500000)⟩, ⟨areaIndex (0,7,9),true,(142711/500000)⟩,
   ⟨areaIndex (1,2,3),true,(435301/1000000)⟩, ⟨areaIndex (1,2,7),true,(12471/50000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(516309/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(410173/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(431023/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(77971/200000)⟩, ⟨areaIndex (2,3,6),true,(474549/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(23071/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(17547/100000)⟩, ⟨areaIndex (2,5,7),true,(426837/1000000)⟩, ⟨areaIndex (2,7,8),true,(5723/31250)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(370897/1000000)⟩, ⟨areaIndex (3,6,9),true,(3217/8000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(29987/100000)⟩, ⟨areaIndex (4,7,8),true,(30733/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(7161/62500)⟩, ⟨areaIndex (5,7,9),true,(188577/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(100831/500000)⟩, ⟨areaIndex (7,8,9),true,(56937/500000)⟩]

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
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hsub : exported.all (state65.contains) = true := by decide +kernel
  intro e he
  exact hb66 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlmStage0
