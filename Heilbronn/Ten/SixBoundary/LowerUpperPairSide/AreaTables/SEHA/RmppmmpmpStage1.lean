module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(290651/500000)), ((21139/200000),(201211/500000)), ((95599/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((167379/500000),(878953/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((473137/1000000),(881851/1000000)), ((196163/1000000),(683183/1000000)), ((23029/200000),(30243/50000)), ((172131/500000),(838109/1000000)), ((71/100),(1)), ((119863/1000000),(552103/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(157181494697/200000000000)⟩, ⟨areaIndex (2,4,9),false,(601086577411/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(191109293/200000000)⟩, ⟨areaIndex (2,3,4),false,(651920959/1000000000)⟩, ⟨areaIndex (1,4,9),false,(866848821631/1000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(773599056561/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(434214932873/500000000000)⟩, ⟨areaIndex (0,1,3),false,(178092510139/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(53028512643/500000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(66212382903/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(197365522713/500000000000)⟩, ⟨areaIndex (0,2,3),true,(35226321301/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(133151178369/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (157181494697/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (601086577411/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191109293/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (651920959/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (866848821631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (773599056561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (434214932873/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (178092510139/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (53028512643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (66212382903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (197365522713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (35226321301/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (133151178369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (4,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 4 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 9 1 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (4,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,4,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,5,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (4,8,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 7 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 0 4 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 0 1 4 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 0 2 4 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,5,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,5,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 1 2 3 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 1 4 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 0 2 4 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,5,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 9 0 1 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[24, 22, 19],⟨areaIndex (4,5,9),true,(292057/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 45, 60, 47, 17],⟨areaIndex (1,2,5),true,(14443/125000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 34, 58, 38, 5],⟨areaIndex (0,2,7),true,(22381/200000)⟩⟩, .regular ⟨.polynomial 3,[49, 31, 47, 41, 6],⟨areaIndex (1,3,4),true,(204111/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 40, 47, 41, 12],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[62, 27, 55, 39, 7],⟨areaIndex (0,4,7),true,(104239/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 27, 57, 39, 16],⟨areaIndex (2,4,8),true,(9663/62500)⟩⟩, .regular ⟨.polynomial 7,[44, 25, 38, 33, 8],⟨areaIndex (3,5,8),true,(115139/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 59, 28, 65, 39, 2, 19],⟨areaIndex (2,7,8),true,(3741/40000)⟩⟩, .regular ⟨.polynomial 9,[40, 59, 27, 66, 39, 60, 20],⟨areaIndex (2,8,9),true,(57267/500000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 6, 32, 54, 9, 53, 16],⟨areaIndex (4,5,7),true,(145619/1000000)⟩⟩, .regular ⟨.polynomial 11,[57, 30, 47, 50, 54, 41, 11],⟨areaIndex (1,2,7),true,(19123/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(19123/200000)⟩, ⟨areaIndex (4,5,7),true,(145619/1000000)⟩, ⟨areaIndex (2,8,9),true,(57267/500000)⟩,
   ⟨areaIndex (2,7,8),true,(3741/40000)⟩, ⟨areaIndex (3,5,8),true,(115139/1000000)⟩, ⟨areaIndex (2,4,8),true,(9663/62500)⟩,
   ⟨areaIndex (0,4,7),true,(104239/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,4),true,(204111/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(22381/200000)⟩, ⟨areaIndex (1,2,5),true,(14443/125000)⟩, ⟨areaIndex (4,5,9),true,(292057/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 31, 56, 41, 10, 37, 15],⟨areaIndex (1,7,9),true,(19477/200000)⟩⟩, .regular ⟨.polynomial 13,[1, 56, 49],⟨areaIndex (1,2,3),true,(56323/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 45, 37],⟨areaIndex (2,4,5),true,(5322/15625)⟩⟩, .regular ⟨.polynomial 15,[46, 6, 35],⟨areaIndex (2,5,7),true,(11181/40000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 6, 34],⟨areaIndex (2,5,9),true,(150267/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 42, 36],⟨areaIndex (3,5,9),true,(72043/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 40, 37],⟨areaIndex (4,5,9),true,(331619/1000000)⟩⟩, .regular ⟨.polynomial 19,[52],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(668381/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(349733/500000)⟩⟩,
   .regular ⟨.polynomial 21,[50],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(56323/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(56323/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(349733/500000)⟩,
   ⟨areaIndex (2,5,9),false,(668381/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(331619/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(72043/200000)⟩, ⟨areaIndex (2,5,9),true,(150267/500000)⟩, ⟨areaIndex (2,5,7),true,(11181/40000)⟩,
   ⟨areaIndex (2,4,5),true,(5322/15625)⟩, ⟨areaIndex (1,2,3),true,(56323/200000)⟩, ⟨areaIndex (1,7,9),true,(19477/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[76],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[41, 62, 79, 23, 40, 39],⟨areaIndex (0,5,7),false,(387361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[39, 52, 74, 80, 89, 13, 72],⟨areaIndex (1,2,7),true,(28821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[39, 51, 77, 79, 89, 24, 72],⟨areaIndex (1,3,8),true,(227473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[40, 52, 78, 80, 87, 67, 66],⟨areaIndex (2,3,8),true,(337697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[41, 53, 79, 81, 27, 64, 14],⟨areaIndex (2,7,8),true,(1839/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 54, 80, 82, 84, 58, 26],⟨areaIndex (3,7,8),true,(102763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 52, 80, 81, 86, 60, 59],⟨areaIndex (3,4,8),true,(24433/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[41, 69, 76, 5, 93, 90, 87],⟨areaIndex (0,4,7),true,(20959/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[42, 70, 77, 6, 76, 19, 62],⟨areaIndex (4,5,7),true,(30221/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[42, 27, 75, 6, 80, 70, 18],⟨areaIndex (2,8,9),true,(140677/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(140677/1000000)⟩, ⟨areaIndex (4,5,7),true,(30221/200000)⟩, ⟨areaIndex (0,4,7),true,(20959/125000)⟩,
   ⟨areaIndex (3,4,8),true,(24433/250000)⟩, ⟨areaIndex (3,7,8),true,(102763/1000000)⟩, ⟨areaIndex (2,7,8),true,(1839/15625)⟩,
   ⟨areaIndex (2,3,8),true,(337697/1000000)⟩, ⟨areaIndex (1,3,8),true,(227473/1000000)⟩, ⟨areaIndex (1,2,7),true,(28821/250000)⟩,
   ⟨areaIndex (0,5,7),false,(387361/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[42, 61, 23, 79, 77, 3, 57],⟨areaIndex (4,7,8),true,(118227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 64, 71, 73, 13, 81, 79],⟨areaIndex (1,5,7),true,(32603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 33, 22, 74, 100, 99, 97],⟨areaIndex (0,1,7),true,(29279/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 31, 70, 9, 101, 100, 98],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[42, 62, 69, 74, 20, 19],⟨areaIndex (2,5,7),false,(300653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 61, 10, 72, 79, 69, 68],⟨areaIndex (3,4,8),true,(121767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[21, 60, 6, 73, 79, 24],⟨areaIndex (3,5,8),true,(29337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[22, 61, 7, 74, 28, 24],⟨areaIndex (4,5,8),true,(18707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[21, 63, 69, 39, 30, 20, 89],⟨areaIndex (1,2,7),true,(137569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[23, 64, 67, 10, 102, 20, 100],⟨areaIndex (0,2,7),true,(19731/125000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 66],⟨areaIndex (2,3,5),true,(702613/1000000)⟩⟩, .regular ⟨.polynomial 26,[98, 96, 3],⟨areaIndex (0,4,5),true,(55907/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(55907/200000)⟩, ⟨areaIndex (2,3,5),true,(702613/1000000)⟩, ⟨areaIndex (0,2,7),true,(19731/125000)⟩,
   ⟨areaIndex (1,2,7),true,(137569/1000000)⟩, ⟨areaIndex (4,5,8),true,(18707/200000)⟩, ⟨areaIndex (3,5,8),true,(29337/200000)⟩,
   ⟨areaIndex (3,4,8),true,(121767/1000000)⟩, ⟨areaIndex (2,5,7),false,(300653/500000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29279/250000)⟩, ⟨areaIndex (1,5,7),true,(32603/100000)⟩, ⟨areaIndex (4,7,8),true,(118227/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[14, 95, 70],⟨areaIndex (0,4,9),true,(44209/125000)⟩⟩, .regular ⟨.polynomial 28,[4, 92, 85],⟨areaIndex (1,2,3),true,(323569/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[43, 81, 6],⟨areaIndex (2,4,5),true,(341143/1000000)⟩⟩, .regular ⟨.polynomial 30,[82, 20, 71],⟨areaIndex (2,5,7),true,(18981/62500)⟩⟩,
   .regular ⟨.polynomial 31,[83, 16, 70],⟨areaIndex (2,5,9),true,(326677/1000000)⟩⟩, .regular ⟨.polynomial 0,[18, 75, 72],⟨areaIndex (4,5,9),true,(67421/200000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 76, 71],⟨areaIndex (4,8,9),true,(304227/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 83, 99, 93, 29],⟨areaIndex (1,3,4),true,(109803/500000)⟩⟩,
   .regular ⟨.polynomial 4,[100, 92, 99, 9, 64],⟨areaIndex (3,5,7),true,(175369/1000000)⟩⟩, .regular ⟨.polynomial 33,[114, 85, 9, 95, 37],⟨areaIndex (0,3,4),true,(39771/250000)⟩⟩,
   .regular ⟨.polynomial 6,[115, 3, 109, 91, 68],⟨areaIndex (2,4,8),true,(82961/500000)⟩⟩, .regular ⟨.polynomial 34,[35, 16, 103, 90, 33],⟨areaIndex (1,5,8),true,(107687/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(107687/1000000)⟩, ⟨areaIndex (2,4,8),true,(82961/500000)⟩, ⟨areaIndex (0,3,4),true,(39771/250000)⟩,
   ⟨areaIndex (3,5,7),true,(175369/1000000)⟩, ⟨areaIndex (1,3,4),true,(109803/500000)⟩, ⟨areaIndex (4,8,9),true,(304227/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(67421/200000)⟩, ⟨areaIndex (2,5,9),true,(326677/1000000)⟩, ⟨areaIndex (2,5,7),true,(18981/62500)⟩,
   ⟨areaIndex (2,4,5),true,(341143/1000000)⟩, ⟨areaIndex (1,2,3),true,(323569/1000000)⟩, ⟨areaIndex (0,4,9),true,(44209/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[13, 78, 91, 42, 39],⟨areaIndex (3,5,8),true,(36971/250000)⟩⟩, .regular ⟨.polynomial 35,[10, 79, 92, 7, 40],⟨areaIndex (4,5,8),true,(23593/250000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 6, 84, 106, 8, 105, 68],⟨areaIndex (4,5,7),true,(153617/1000000)⟩⟩, .regular ⟨.polynomial 36,[101, 25, 91, 18, 12, 106, 37],⟨areaIndex (1,4,7),true,(74687/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 95, 22, 39, 115, 17, 44],⟨areaIndex (0,3,8),true,(158267/1000000)⟩⟩, .regular ⟨.polynomial 38,[116, 12, 10, 40, 16, 96, 45],⟨areaIndex (0,8,9),true,(5137/25000)⟩⟩,
   .regular ⟨.polynomial 39,[126, 5, 117, 110, 26, 94, 79],⟨areaIndex (1,4,8),true,(48543/500000)⟩⟩, .regular ⟨.polynomial 40,[124, 86, 19, 96, 42, 89, 47],⟨areaIndex (0,7,9),true,(122959/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 87, 112, 97, 44, 93, 42],⟨areaIndex (1,7,9),true,(31049/250000)⟩⟩, .regular ⟨.polynomial 41,[120, 118, 7],⟨areaIndex (0,4,5),true,(70093/250000)⟩⟩,
   .regular ⟨.polynomial 42,[119, 4, 88],⟨areaIndex (0,5,9),true,(9787/25000)⟩⟩, .regular ⟨.polynomial 43,[4, 11, 9],⟨areaIndex (1,4,5),true,(59829/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(59829/200000)⟩, ⟨areaIndex (0,5,9),true,(9787/25000)⟩, ⟨areaIndex (0,4,5),true,(70093/250000)⟩,
   ⟨areaIndex (1,7,9),true,(31049/250000)⟩, ⟨areaIndex (0,7,9),true,(122959/1000000)⟩, ⟨areaIndex (1,4,8),true,(48543/500000)⟩,
   ⟨areaIndex (0,8,9),true,(5137/25000)⟩, ⟨areaIndex (0,3,8),true,(158267/1000000)⟩, ⟨areaIndex (1,4,7),true,(74687/500000)⟩,
   ⟨areaIndex (4,5,7),true,(153617/1000000)⟩, ⟨areaIndex (4,5,8),true,(23593/250000)⟩, ⟨areaIndex (3,5,8),true,(36971/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[8, 3, 94],⟨areaIndex (1,4,9),true,(36657/100000)⟩⟩, .regular ⟨.polynomial 14,[14, 104, 11],⟨areaIndex (2,4,5),true,(176647/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 99, 93],⟨areaIndex (3,5,9),true,(361369/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 97, 94],⟨areaIndex (4,5,9),true,(339617/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (2,5,9),false,(660383/1000000)⟩⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (4,5,9),false,(673323/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (1,2,5),true,(323569/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(70093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[91, 18, 129, 131, 141, 24, 124],⟨areaIndex (1,3,8),true,(28667/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[92, 19, 130, 132, 42, 17, 43],⟨areaIndex (1,7,8),true,(146109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[93, 20, 131, 133, 140, 120, 35],⟨areaIndex (2,3,8),true,(338863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[94, 21, 132, 134, 37, 117, 31],⟨areaIndex (2,7,8),true,(789/6250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(789/6250)⟩, ⟨areaIndex (2,3,8),true,(338863/1000000)⟩, ⟨areaIndex (1,7,8),true,(146109/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(28667/125000)⟩, ⟨areaIndex (0,2,5),true,(70093/250000)⟩, ⟨areaIndex (1,2,5),true,(323569/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(673323/1000000)⟩, ⟨areaIndex (2,5,9),false,(660383/1000000)⟩, ⟨areaIndex (4,5,9),true,(339617/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(361369/1000000)⟩, ⟨areaIndex (2,4,5),true,(176647/500000)⟩, ⟨areaIndex (1,4,9),true,(36657/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[95, 22, 133, 135, 137, 111, 27],⟨areaIndex (3,7,8),true,(51451/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[93, 121, 128, 40, 145, 142, 27],⟨areaIndex (0,4,7),true,(5417/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[94, 122, 129, 41, 14, 12, 114],⟨areaIndex (4,5,7),true,(31101/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[94, 26, 27, 6, 132, 122, 34],⟨areaIndex (2,8,9),true,(73561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[94, 113, 19, 131, 21, 46, 33],⟨areaIndex (4,7,8),true,(64403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[94, 111, 20, 25, 10, 69, 12],⟨areaIndex (2,5,7),false,(74811/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 33, 38, 126, 152, 151, 149],⟨areaIndex (0,1,7),true,(119201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[65, 30, 122, 8, 12, 135],⟨areaIndex (1,5,8),true,(1149/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 112, 8, 123, 130, 120, 119],⟨areaIndex (3,4,8),true,(60951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 111, 5, 124, 13, 22],⟨areaIndex (0,5,8),true,(18923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 112, 6, 125, 74, 127],⟨areaIndex (2,4,8),false,(478637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 113, 7, 126, 48, 20],⟨areaIndex (3,5,8),true,(149837/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(149837/1000000)⟩, ⟨areaIndex (2,4,8),false,(478637/1000000)⟩, ⟨areaIndex (0,5,8),true,(18923/200000)⟩,
   ⟨areaIndex (3,4,8),true,(60951/500000)⟩, ⟨areaIndex (1,5,8),true,(1149/10000)⟩, ⟨areaIndex (0,1,7),true,(119201/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(74811/125000)⟩, ⟨areaIndex (4,7,8),true,(64403/500000)⟩, ⟨areaIndex (2,8,9),true,(73561/500000)⟩,
   ⟨areaIndex (4,5,7),true,(31101/200000)⟩, ⟨areaIndex (0,4,7),true,(5417/31250)⟩, ⟨areaIndex (3,7,8),true,(51451/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 114, 8, 127, 22, 20],⟨areaIndex (4,5,8),true,(4879/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[74, 116, 122, 40, 47, 18, 142],⟨areaIndex (1,2,7),true,(147483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 117, 120, 11, 155, 18, 153],⟨areaIndex (0,2,7),true,(32111/200000)⟩⟩, .regular ⟨.polynomial 25,[14, 119],⟨areaIndex (2,3,5),true,(21961/31250)⟩⟩,
   .regular ⟨.polynomial 26,[151, 6, 3],⟨areaIndex (0,4,5),true,(57039/200000)⟩⟩, .regular ⟨.polynomial 27,[15, 33, 123],⟨areaIndex (0,4,9),true,(389303/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 36, 120],⟨areaIndex (0,5,9),true,(78619/200000)⟩⟩, .regular ⟨.polynomial 28,[5, 146, 139],⟨areaIndex (1,2,3),true,(333483/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 22, 124],⟨areaIndex (1,5,7),true,(354009/1000000)⟩⟩, .regular ⟨.polynomial 29,[46, 136, 8],⟨areaIndex (2,4,5),true,(178251/500000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 22, 126],⟨areaIndex (2,5,7),true,(3903/12500)⟩⟩, .regular ⟨.polynomial 31,[138, 19, 125],⟨areaIndex (2,5,9),true,(166561/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(166561/500000)⟩, ⟨areaIndex (2,5,7),true,(3903/12500)⟩, ⟨areaIndex (2,4,5),true,(178251/500000)⟩,
   ⟨areaIndex (1,5,7),true,(354009/1000000)⟩, ⟨areaIndex (1,2,3),true,(333483/1000000)⟩, ⟨areaIndex (0,5,9),true,(78619/200000)⟩,
   ⟨areaIndex (0,4,9),true,(389303/1000000)⟩, ⟨areaIndex (0,4,5),true,(57039/200000)⟩, ⟨areaIndex (2,3,5),true,(21961/31250)⟩,
   ⟨areaIndex (0,2,7),true,(32111/200000)⟩, ⟨areaIndex (1,2,7),true,(147483/1000000)⟩, ⟨areaIndex (4,5,8),true,(4879/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[21, 130, 127],⟨areaIndex (4,5,9),true,(68301/200000)⟩⟩, .regular ⟨.polynomial 32,[20, 131, 126],⟨areaIndex (4,8,9),true,(157403/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 3, 31, 146, 84],⟨areaIndex (1,2,7),true,(7399/50000)⟩⟩, .regular ⟨.polynomial 3,[7, 139, 155, 149, 85],⟨areaIndex (1,3,4),true,(110311/500000)⟩⟩,
   .regular ⟨.polynomial 4,[156, 148, 155, 12, 120],⟨areaIndex (3,5,7),true,(43847/250000)⟩⟩, .regular ⟨.polynomial 33,[170, 141, 12, 151, 93],⟨areaIndex (0,3,4),true,(6451/40000)⟩⟩,
   .regular ⟨.polynomial 6,[171, 4, 165, 147, 124],⟨areaIndex (2,4,8),true,(170667/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 133, 12, 146, 38],⟨areaIndex (0,5,8),true,(47421/500000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 20, 160, 147, 90],⟨areaIndex (1,5,8),true,(28899/250000)⟩⟩, .regular ⟨.polynomial 7,[17, 135, 148, 42, 40],⟨areaIndex (3,5,8),true,(149857/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 136, 149, 9, 41],⟨areaIndex (4,5,8),true,(49149/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 3, 19, 79, 40, 54, 126],⟨areaIndex (0,2,8),true,(155359/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(155359/1000000)⟩, ⟨areaIndex (4,5,8),true,(49149/500000)⟩, ⟨areaIndex (3,5,8),true,(149857/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28899/250000)⟩, ⟨areaIndex (0,5,8),true,(47421/500000)⟩, ⟨areaIndex (2,4,8),true,(170667/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(6451/40000)⟩, ⟨areaIndex (3,5,7),true,(43847/250000)⟩, ⟨areaIndex (1,3,4),true,(110311/500000)⟩,
   ⟨areaIndex (1,2,7),true,(7399/50000)⟩, ⟨areaIndex (4,8,9),true,(157403/500000)⟩, ⟨areaIndex (4,5,9),true,(68301/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[158, 15, 148, 9, 14, 163, 94],⟨areaIndex (1,4,7),true,(160623/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 152, 28, 41, 172, 21, 101],⟨areaIndex (0,3,8),true,(39713/250000)⟩⟩,
   .regular ⟨.polynomial 38,[173, 14, 12, 42, 20, 153, 102],⟨areaIndex (0,8,9),true,(539/2500)⟩⟩, .regular ⟨.polynomial 50,[56, 15, 13, 44, 50, 154, 103],⟨areaIndex (1,8,9),true,(233417/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[184, 6, 175, 168, 84, 152, 137],⟨areaIndex (1,4,8),true,(19477/200000)⟩⟩, .regular ⟨.polynomial 51,[182, 142, 176, 154, 5, 147, 30],⟨areaIndex (0,7,9),true,(124953/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 145, 170, 155, 47, 151, 100],⟨areaIndex (1,7,9),true,(64757/500000)⟩⟩, .regular ⟨.polynomial 41,[178, 11, 8],⟨areaIndex (0,4,5),true,(14307/50000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 5, 146],⟨areaIndex (0,5,9),true,(201721/500000)⟩⟩, .regular ⟨.polynomial 13,[18, 172, 165],⟨areaIndex (1,2,3),true,(16699/50000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 13, 11],⟨areaIndex (1,4,5),true,(311279/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 4, 153],⟨areaIndex (1,4,9),true,(383137/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(383137/1000000)⟩, ⟨areaIndex (1,4,5),true,(311279/1000000)⟩, ⟨areaIndex (1,2,3),true,(16699/50000)⟩,
   ⟨areaIndex (0,5,9),true,(201721/500000)⟩, ⟨areaIndex (0,4,5),true,(14307/50000)⟩, ⟨areaIndex (1,7,9),true,(64757/500000)⟩,
   ⟨areaIndex (0,7,9),true,(124953/1000000)⟩, ⟨areaIndex (1,4,8),true,(19477/200000)⟩, ⟨areaIndex (1,8,9),true,(233417/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(539/2500)⟩, ⟨areaIndex (0,3,8),true,(39713/250000)⟩, ⟨areaIndex (1,4,7),true,(160623/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[15, 50, 152],⟨areaIndex (1,5,7),true,(70941/200000)⟩⟩, .regular ⟨.polynomial 14,[18, 164, 14],⟨areaIndex (2,4,5),true,(72393/200000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 159, 153],⟨areaIndex (3,5,9),true,(90347/250000)⟩⟩, .regular ⟨.polynomial 20,[26],⟨areaIndex (2,5,9),false,(131699/200000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (4,5,9),false,(333439/500000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(16699/50000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (0,2,5),true,(14307/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[150, 20, 23, 190, 200, 27, 183],⟨areaIndex (1,3,8),true,(28697/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[151, 21, 24, 191, 49, 19, 7],⟨areaIndex (1,7,8),true,(15259/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[152, 22, 25, 192, 199, 179, 41],⟨areaIndex (2,3,8),true,(339251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[153, 23, 26, 193, 43, 176, 35],⟨areaIndex (2,7,8),true,(6397/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[154, 24, 27, 194, 196, 170, 30],⟨areaIndex (3,7,8),true,(12863/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12863/125000)⟩, ⟨areaIndex (2,7,8),true,(6397/50000)⟩, ⟨areaIndex (2,3,8),true,(339251/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(15259/100000)⟩, ⟨areaIndex (1,3,8),true,(28697/125000)⟩, ⟨areaIndex (0,2,5),true,(14307/50000)⟩,
   ⟨areaIndex (1,2,5),true,(16699/50000)⟩, ⟨areaIndex (4,5,9),false,(333439/500000)⟩, ⟨areaIndex (2,5,9),false,(131699/200000)⟩,
   ⟨areaIndex (3,5,9),true,(90347/250000)⟩, ⟨areaIndex (2,4,5),true,(72393/200000)⟩, ⟨areaIndex (1,5,7),true,(70941/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[152, 180, 187, 33, 204, 201, 30],⟨areaIndex (0,4,7),true,(174201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[153, 181, 188, 34, 14, 11, 173],⟨areaIndex (4,5,7),true,(158293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[153, 28, 29, 6, 191, 181, 38],⟨areaIndex (2,8,9),true,(148673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[153, 172, 20, 190, 22, 54, 37],⟨areaIndex (4,7,8),true,(130619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[153, 170, 21, 27, 10, 128, 12],⟨areaIndex (2,5,7),false,(119247/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 36, 42, 185, 211, 210, 208],⟨areaIndex (0,1,7),true,(59969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[124, 32, 181, 8, 12, 194],⟨areaIndex (1,5,8),true,(29331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 171, 8, 182, 189, 179, 178],⟨areaIndex (3,4,8),true,(30503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 170, 5, 183, 13, 23],⟨areaIndex (0,5,8),true,(9739/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 171, 6, 184, 133, 186],⟨areaIndex (2,4,8),false,(238971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 172, 7, 185, 54, 19],⟨areaIndex (3,5,8),true,(150289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 173, 8, 186, 21, 46],⟨areaIndex (4,5,8),true,(99351/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99351/1000000)⟩, ⟨areaIndex (3,5,8),true,(150289/1000000)⟩, ⟨areaIndex (2,4,8),false,(238971/500000)⟩,
   ⟨areaIndex (0,5,8),true,(9739/100000)⟩, ⟨areaIndex (3,4,8),true,(30503/250000)⟩, ⟨areaIndex (1,5,8),true,(29331/250000)⟩,
   ⟨areaIndex (0,1,7),true,(59969/500000)⟩, ⟨areaIndex (2,5,7),false,(119247/200000)⟩, ⟨areaIndex (4,7,8),true,(130619/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(148673/1000000)⟩, ⟨areaIndex (4,5,7),true,(158293/1000000)⟩, ⟨areaIndex (0,4,7),true,(174201/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[133, 175, 181, 43, 26, 18, 201],⟨areaIndex (1,2,7),true,(149943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 176, 179, 11, 214, 18, 212],⟨areaIndex (0,2,7),true,(40503/250000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 178],⟨areaIndex (2,3,5),true,(351377/500000)⟩⟩, .regular ⟨.polynomial 26,[210, 6, 3],⟨areaIndex (0,4,5),true,(289741/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 34, 182],⟨areaIndex (0,4,9),true,(196077/500000)⟩⟩, .regular ⟨.polynomial 45,[8, 38, 179],⟨areaIndex (0,5,9),true,(40599/100000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 205, 198],⟨areaIndex (1,2,3),true,(335943/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 22, 183],⟨areaIndex (1,5,7),true,(181457/500000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 40, 182],⟨areaIndex (1,5,9),true,(443741/1000000)⟩⟩, .regular ⟨.polynomial 29,[50, 196, 9],⟨areaIndex (2,4,5),true,(181509/500000)⟩⟩,
   .regular ⟨.polynomial 30,[197, 23, 186],⟨areaIndex (2,5,7),true,(15697/50000)⟩⟩, .regular ⟨.polynomial 31,[198, 20, 185],⟨areaIndex (2,5,9),true,(334673/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(334673/1000000)⟩, ⟨areaIndex (2,5,7),true,(15697/50000)⟩, ⟨areaIndex (2,4,5),true,(181509/500000)⟩,
   ⟨areaIndex (1,5,9),true,(443741/1000000)⟩, ⟨areaIndex (1,5,7),true,(181457/500000)⟩, ⟨areaIndex (1,2,3),true,(335943/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(40599/100000)⟩, ⟨areaIndex (0,4,9),true,(196077/500000)⟩, ⟨areaIndex (0,4,5),true,(289741/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(351377/500000)⟩, ⟨areaIndex (0,2,7),true,(40503/250000)⟩, ⟨areaIndex (1,2,7),true,(149943/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[22, 190, 187],⟨areaIndex (4,5,9),true,(344293/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 191, 186],⟨areaIndex (4,8,9),true,(316619/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 3, 32, 206, 144],⟨areaIndex (1,2,7),true,(37631/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 199, 215, 209, 145],⟨areaIndex (1,3,4),true,(1767/8000)⟩⟩,
   .regular ⟨.polynomial 33,[229, 200, 12, 210, 152],⟨areaIndex (0,3,4),true,(81517/500000)⟩⟩, .regular ⟨.polynomial 6,[230, 3, 224, 206, 183],⟨areaIndex (2,4,8),true,(4287/25000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 192, 12, 205, 38],⟨areaIndex (0,5,8),true,(391/4000)⟩⟩, .regular ⟨.polynomial 34,[37, 20, 219, 206, 149],⟨areaIndex (1,5,8),true,(117483/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 194, 207, 7, 40],⟨areaIndex (4,5,8),true,(49947/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 2, 18, 137, 39, 55, 184],⟨areaIndex (0,2,8),true,(158443/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[216, 14, 206, 7, 12, 221, 152],⟨areaIndex (1,4,7),true,(164291/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 210, 27, 40, 230, 20, 159],⟨areaIndex (0,3,8),true,(80049/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(80049/500000)⟩, ⟨areaIndex (1,4,7),true,(164291/1000000)⟩, ⟨areaIndex (0,2,8),true,(158443/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(49947/500000)⟩, ⟨areaIndex (1,5,8),true,(117483/1000000)⟩, ⟨areaIndex (0,5,8),true,(391/4000)⟩,
   ⟨areaIndex (2,4,8),true,(4287/25000)⟩, ⟨areaIndex (0,3,4),true,(81517/500000)⟩, ⟨areaIndex (1,3,4),true,(1767/8000)⟩,
   ⟨areaIndex (1,2,7),true,(37631/250000)⟩, ⟨areaIndex (4,8,9),true,(316619/1000000)⟩, ⟨areaIndex (4,5,9),true,(344293/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[231, 12, 10, 41, 19, 211, 160],⟨areaIndex (0,8,9),true,(109703/500000)⟩⟩, .regular ⟨.polynomial 50,[56, 13, 11, 43, 49, 212, 161],⟨areaIndex (1,8,9),true,(241287/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[242, 200, 233, 17, 142, 13, 191],⟨areaIndex (1,4,8),true,(4019/40000)⟩⟩, .regular ⟨.polynomial 51,[240, 200, 234, 212, 5, 205, 29],⟨areaIndex (0,7,9),true,(25147/200000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 203, 228, 213, 46, 209, 158],⟨areaIndex (1,7,9),true,(65417/500000)⟩⟩, .regular ⟨.polynomial 41,[236, 10, 8],⟨areaIndex (0,4,5),true,(72661/250000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 5, 204],⟨areaIndex (0,5,9),true,(102539/250000)⟩⟩, .regular ⟨.polynomial 13,[16, 230, 223],⟨areaIndex (1,2,3),true,(84131/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 12, 11],⟨areaIndex (1,4,5),true,(79463/250000)⟩⟩, .regular ⟨.polynomial 44,[10, 4, 211],⟨areaIndex (1,4,9),true,(621/1600)⟩⟩,
   .regular ⟨.polynomial 52,[14, 49, 210],⟨areaIndex (1,5,7),true,(363073/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 222, 14],⟨areaIndex (2,4,5),true,(182187/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(182187/500000)⟩, ⟨areaIndex (1,5,7),true,(363073/1000000)⟩, ⟨areaIndex (1,4,9),true,(621/1600)⟩,
   ⟨areaIndex (1,4,5),true,(79463/250000)⟩, ⟨areaIndex (1,2,3),true,(84131/250000)⟩, ⟨areaIndex (0,5,9),true,(102539/250000)⟩,
   ⟨areaIndex (0,4,5),true,(72661/250000)⟩, ⟨areaIndex (1,7,9),true,(65417/500000)⟩, ⟨areaIndex (0,7,9),true,(25147/200000)⟩,
   ⟨areaIndex (1,4,8),true,(4019/40000)⟩, ⟨areaIndex (1,8,9),true,(241287/1000000)⟩, ⟨areaIndex (0,8,9),true,(109703/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[23],⟨areaIndex (2,5,9),false,(655707/1000000)⟩⟩, .regular ⟨.polynomial 20,[25],⟨areaIndex (4,5,9),false,(665327/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(84131/250000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(72661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[207, 19, 21, 247, 257, 24, 240],⟨areaIndex (1,3,8),true,(229793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[208, 20, 22, 248, 47, 18, 6],⟨areaIndex (1,7,8),true,(154771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[209, 21, 23, 249, 256, 236, 39],⟨areaIndex (2,3,8),true,(169701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[210, 22, 24, 250, 41, 233, 32],⟨areaIndex (2,7,8),true,(16059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[208, 236, 243, 29, 260, 257, 27],⟨areaIndex (0,4,7),true,(34937/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[209, 237, 244, 30, 12, 9, 229],⟨areaIndex (4,5,7),true,(159497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[209, 47, 26, 5, 247, 237, 34],⟨areaIndex (2,8,9),true,(74543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[209, 228, 18, 246, 20, 51, 33],⟨areaIndex (4,7,8),true,(133033/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(133033/1000000)⟩, ⟨areaIndex (2,8,9),true,(74543/500000)⟩, ⟨areaIndex (4,5,7),true,(159497/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(34937/200000)⟩, ⟨areaIndex (2,7,8),true,(16059/125000)⟩, ⟨areaIndex (2,3,8),true,(169701/500000)⟩,
   ⟨areaIndex (1,7,8),true,(154771/1000000)⟩, ⟨areaIndex (1,3,8),true,(229793/1000000)⟩, ⟨areaIndex (0,2,5),true,(72661/250000)⟩,
   ⟨areaIndex (1,2,5),true,(84131/250000)⟩, ⟨areaIndex (4,5,9),false,(665327/1000000)⟩, ⟨areaIndex (2,5,9),false,(655707/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[209, 226, 19, 25, 9, 184, 11],⟨areaIndex (2,5,7),false,(595169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[179, 92, 38, 241, 267, 266, 264],⟨areaIndex (0,1,7),true,(24017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[180, 93, 39, 242, 18, 11],⟨areaIndex (1,2,7),true,(75493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[181, 52, 238, 8, 12, 251],⟨areaIndex (1,5,8),true,(7369/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 228, 8, 239, 246, 236, 235],⟨areaIndex (3,4,8),true,(7629/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 227, 6, 240, 13, 22],⟨areaIndex (0,5,8),true,(19879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 228, 7, 241, 190, 243],⟨areaIndex (2,4,8),false,(119227/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 229, 8, 242, 52, 76],⟨areaIndex (3,5,8),true,(150929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 230, 9, 243, 20, 43],⟨areaIndex (4,5,8),true,(100511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[19, 232, 235, 11, 270, 17, 268],⟨areaIndex (0,2,7),true,(162803/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[265, 4, 1],⟨areaIndex (0,4,5),true,(146453/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 31, 237],⟨areaIndex (0,4,9),true,(19671/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(19671/50000)⟩, ⟨areaIndex (0,4,5),true,(146453/500000)⟩, ⟨areaIndex (0,2,7),true,(162803/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(100511/1000000)⟩, ⟨areaIndex (3,5,8),true,(150929/1000000)⟩, ⟨areaIndex (2,4,8),false,(119227/250000)⟩,
   ⟨areaIndex (0,5,8),true,(19879/200000)⟩, ⟨areaIndex (3,4,8),true,(7629/62500)⟩, ⟨areaIndex (1,5,8),true,(7369/62500)⟩,
   ⟨areaIndex (1,2,7),true,(75493/500000)⟩, ⟨areaIndex (0,1,7),true,(24017/200000)⟩, ⟨areaIndex (2,5,7),false,(595169/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[6, 35, 234],⟨areaIndex (0,5,9),true,(411801/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 260, 253],⟨areaIndex (1,2,3),true,(168493/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 20, 238],⟨areaIndex (1,5,7),true,(14627/40000)⟩⟩, .regular ⟨.polynomial 53,[11, 37, 237],⟨areaIndex (1,5,9),true,(452191/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[46, 251, 7],⟨areaIndex (2,4,5),true,(364991/1000000)⟩⟩, .regular ⟨.polynomial 30,[252, 21, 241],⟨areaIndex (2,5,7),true,(39309/125000)⟩⟩,
   .regular ⟨.polynomial 31,[253, 19, 240],⟨areaIndex (2,5,9),true,(167543/500000)⟩⟩, .regular ⟨.polynomial 0,[21, 245, 242],⟨areaIndex (4,5,9),true,(345497/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 246, 241],⟨areaIndex (4,8,9),true,(319033/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 3, 30, 261, 199],⟨areaIndex (1,2,7),true,(9459/62500)⟩⟩,
   .regular ⟨.polynomial 3,[8, 254, 270, 264, 200],⟨areaIndex (1,3,4),true,(110491/500000)⟩⟩, .regular ⟨.polynomial 33,[284, 255, 12, 265, 207],⟨areaIndex (0,3,4),true,(164259/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(164259/1000000)⟩, ⟨areaIndex (1,3,4),true,(110491/500000)⟩, ⟨areaIndex (1,2,7),true,(9459/62500)⟩,
   ⟨areaIndex (4,8,9),true,(319033/1000000)⟩, ⟨areaIndex (4,5,9),true,(345497/1000000)⟩, ⟨areaIndex (2,5,9),true,(167543/500000)⟩,
   ⟨areaIndex (2,5,7),true,(39309/125000)⟩, ⟨areaIndex (2,4,5),true,(364991/1000000)⟩, ⟨areaIndex (1,5,9),true,(452191/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(14627/40000)⟩, ⟨areaIndex (1,2,3),true,(168493/500000)⟩, ⟨areaIndex (0,5,9),true,(411801/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[285, 3, 279, 261, 238],⟨areaIndex (2,4,8),true,(172563/1000000)⟩⟩, .regular ⟨.polynomial 48,[33, 247, 12, 260, 36],⟨areaIndex (0,5,8),true,(24907/250000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 18, 274, 261, 204],⟨areaIndex (1,5,8),true,(59071/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 249, 262, 7, 38],⟨areaIndex (4,5,8),true,(100769/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 2, 73, 192, 37, 52, 239],⟨areaIndex (0,2,8),true,(160017/1000000)⟩⟩, .regular ⟨.polynomial 36,[271, 14, 261, 7, 12, 276, 207],⟨areaIndex (1,4,7),true,(165427/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[285, 11, 9, 38, 18, 265, 214],⟨areaIndex (0,8,9),true,(111287/500000)⟩⟩, .regular ⟨.polynomial 50,[52, 12, 10, 40, 45, 266, 215],⟨areaIndex (1,8,9),true,(122833/500000)⟩⟩,
   .regular ⟨.polynomial 54,[296, 254, 287, 16, 196, 12, 245],⟨areaIndex (1,4,8),true,(50753/500000)⟩⟩, .regular ⟨.polynomial 51,[294, 254, 288, 266, 4, 259, 26],⟨areaIndex (0,7,9),true,(63157/500000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 257, 282, 267, 43, 263, 212],⟨areaIndex (1,7,9),true,(131201/1000000)⟩⟩, .regular ⟨.polynomial 41,[290, 9, 7],⟨areaIndex (0,4,5),true,(293397/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(293397/1000000)⟩, ⟨areaIndex (1,7,9),true,(131201/1000000)⟩, ⟨areaIndex (0,7,9),true,(63157/500000)⟩,
   ⟨areaIndex (1,4,8),true,(50753/500000)⟩, ⟨areaIndex (1,8,9),true,(122833/500000)⟩, ⟨areaIndex (0,8,9),true,(111287/500000)⟩,
   ⟨areaIndex (1,4,7),true,(165427/1000000)⟩, ⟨areaIndex (0,2,8),true,(160017/1000000)⟩, ⟨areaIndex (4,5,8),true,(100769/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(59071/500000)⟩, ⟨areaIndex (0,5,8),true,(24907/250000)⟩, ⟨areaIndex (2,4,8),true,(172563/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[10, 5, 258],⟨areaIndex (0,5,9),true,(207601/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 284, 277],⟨areaIndex (1,2,3),true,(5271/15625)⟩⟩,
   .regular ⟨.polynomial 43,[5, 11, 10],⟨areaIndex (1,4,5),true,(320417/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 4, 265],⟨areaIndex (1,4,9),true,(97407/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 46, 264],⟨areaIndex (1,5,7),true,(365913/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 276, 13],⟨areaIndex (2,4,5),true,(91583/250000)⟩⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (2,5,9),false,(654503/1000000)⟩⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (4,5,9),false,(332457/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(5271/15625)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(293397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[261, 18, 20, 301, 311, 23, 294],⟨areaIndex (1,3,8),true,(229927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[262, 19, 21, 302, 45, 17, 6],⟨areaIndex (1,7,8),true,(155477/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(155477/1000000)⟩, ⟨areaIndex (1,3,8),true,(229927/1000000)⟩, ⟨areaIndex (0,2,5),true,(293397/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5271/15625)⟩, ⟨areaIndex (4,5,9),false,(332457/500000)⟩, ⟨areaIndex (2,5,9),false,(654503/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(91583/250000)⟩, ⟨areaIndex (1,5,7),true,(365913/1000000)⟩, ⟨areaIndex (1,4,9),true,(97407/250000)⟩,
   ⟨areaIndex (1,4,5),true,(320417/1000000)⟩, ⟨areaIndex (1,2,3),true,(5271/15625)⟩, ⟨areaIndex (0,5,9),true,(207601/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[263, 20, 22, 303, 310, 290, 93],⟨areaIndex (2,3,8),true,(67897/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[264, 21, 23, 304, 39, 287, 31],⟨areaIndex (2,7,8),true,(128717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[262, 290, 297, 28, 314, 311, 26],⟨areaIndex (0,4,7),true,(43747/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[263, 291, 298, 29, 12, 9, 283],⟨areaIndex (4,5,7),true,(160103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[263, 44, 25, 5, 301, 291, 33],⟨areaIndex (2,8,9),true,(74607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[263, 282, 18, 300, 20, 48, 32],⟨areaIndex (4,7,8),true,(5363/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[263, 280, 19, 24, 9, 238, 11],⟨areaIndex (2,5,7),false,(297383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[233, 146, 37, 295, 321, 320, 318],⟨areaIndex (0,1,7),true,(120131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[234, 147, 38, 296, 18, 11],⟨areaIndex (1,2,7),true,(2368/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[235, 49, 292, 8, 12, 305],⟨areaIndex (1,5,8),true,(59139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 282, 8, 293, 300, 290, 289],⟨areaIndex (3,4,8),true,(122083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 281, 6, 294, 13, 22],⟨areaIndex (0,5,8),true,(50343/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(50343/500000)⟩, ⟨areaIndex (3,4,8),true,(122083/1000000)⟩, ⟨areaIndex (1,5,8),true,(59139/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2368/15625)⟩, ⟨areaIndex (0,1,7),true,(120131/1000000)⟩, ⟨areaIndex (2,5,7),false,(297383/500000)⟩,
   ⟨areaIndex (4,7,8),true,(5363/40000)⟩, ⟨areaIndex (2,8,9),true,(74607/500000)⟩, ⟨areaIndex (4,5,7),true,(160103/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(43747/250000)⟩, ⟨areaIndex (2,7,8),true,(128717/1000000)⟩, ⟨areaIndex (2,3,8),true,(67897/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 282, 7, 295, 105, 129],⟨areaIndex (3,5,8),true,(75603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 283, 8, 296, 19, 41],⟨areaIndex (4,5,8),true,(20229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 285, 288, 10, 323, 16, 321],⟨areaIndex (0,2,7),true,(163231/1000000)⟩⟩, .regular ⟨.polynomial 26,[318, 3, 1],⟨areaIndex (0,4,5),true,(294831/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 30, 290],⟨areaIndex (0,4,9),true,(197151/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 34, 287],⟨areaIndex (0,5,9),true,(20813/50000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 313, 306],⟨areaIndex (1,2,3),true,(21097/62500)⟩⟩, .regular ⟨.polynomial 46,[9, 19, 291],⟨areaIndex (1,5,7),true,(73351/200000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 36, 290],⟨areaIndex (1,5,9),true,(28559/62500)⟩⟩, .regular ⟨.polynomial 29,[44, 304, 7],⟨areaIndex (2,4,5),true,(91677/250000)⟩⟩,
   .regular ⟨.polynomial 30,[305, 20, 294],⟨areaIndex (2,5,7),true,(314717/1000000)⟩⟩, .regular ⟨.polynomial 31,[306, 18, 293],⟨areaIndex (2,5,9),true,(167607/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(167607/500000)⟩, ⟨areaIndex (2,5,7),true,(314717/1000000)⟩, ⟨areaIndex (2,4,5),true,(91677/250000)⟩,
   ⟨areaIndex (1,5,9),true,(28559/62500)⟩, ⟨areaIndex (1,5,7),true,(73351/200000)⟩, ⟨areaIndex (1,2,3),true,(21097/62500)⟩,
   ⟨areaIndex (0,5,9),true,(20813/50000)⟩, ⟨areaIndex (0,4,9),true,(197151/500000)⟩, ⟨areaIndex (0,4,5),true,(294831/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(163231/1000000)⟩, ⟨areaIndex (4,5,8),true,(20229/200000)⟩, ⟨areaIndex (3,5,8),true,(75603/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 0,[20, 298, 295],⟨areaIndex (4,5,9),true,(346103/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 299, 294],⟨areaIndex (4,8,9),true,(12803/40000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 3, 29, 314, 252],⟨areaIndex (1,2,7),true,(30343/200000)⟩⟩, .regular ⟨.polynomial 3,[8, 307, 323, 317, 253],⟨areaIndex (1,3,4),true,(2763/12500)⟩⟩,
   .regular ⟨.polynomial 33,[337, 308, 12, 318, 260],⟨areaIndex (0,3,4),true,(165003/1000000)⟩⟩, .regular ⟨.polynomial 6,[338, 3, 332, 314, 291],⟨areaIndex (2,4,8),true,(17303/100000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 300, 12, 313, 35],⟨areaIndex (0,5,8),true,(25209/250000)⟩⟩, .regular ⟨.polynomial 34,[34, 18, 327, 314, 257],⟨areaIndex (1,5,8),true,(118381/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 302, 315, 7, 37],⟨areaIndex (4,5,8),true,(20257/200000)⟩⟩, .regular ⟨.polynomial 36,[323, 13, 313, 6, 11, 328, 259],⟨areaIndex (1,4,7),true,(165973/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[337, 10, 8, 36, 17, 317, 266],⟨areaIndex (0,8,9),true,(112173/500000)⟩⟩, .regular ⟨.polynomial 50,[50, 11, 9, 38, 43, 318, 267],⟨areaIndex (1,8,9),true,(30901/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(30901/125000)⟩, ⟨areaIndex (0,8,9),true,(112173/500000)⟩, ⟨areaIndex (1,4,7),true,(165973/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20257/200000)⟩, ⟨areaIndex (1,5,8),true,(118381/1000000)⟩, ⟨areaIndex (0,5,8),true,(25209/250000)⟩,
   ⟨areaIndex (2,4,8),true,(17303/100000)⟩, ⟨areaIndex (0,3,4),true,(165003/1000000)⟩, ⟨areaIndex (1,3,4),true,(2763/12500)⟩,
   ⟨areaIndex (1,2,7),true,(30343/200000)⟩, ⟨areaIndex (4,8,9),true,(12803/40000)⟩, ⟨areaIndex (4,5,9),true,(346103/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 54,[348, 306, 339, 15, 248, 11, 297],⟨areaIndex (1,4,8),true,(51039/500000)⟩⟩, .regular ⟨.polynomial 40,[346, 308, 21, 318, 39, 311, 269],⟨areaIndex (0,7,9),true,(126789/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 309, 334, 319, 41, 315, 264],⟨areaIndex (1,7,9),true,(131343/1000000)⟩⟩, .regular ⟨.polynomial 41,[342, 8, 6],⟨areaIndex (0,4,5),true,(295121/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 5, 310],⟨areaIndex (0,5,9),true,(209091/500000)⟩⟩, .regular ⟨.polynomial 13,[14, 336, 329],⟨areaIndex (1,2,3),true,(67543/200000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 10, 9],⟨areaIndex (1,4,5),true,(20109/62500)⟩⟩, .regular ⟨.polynomial 44,[9, 4, 317],⟨areaIndex (1,4,9),true,(97579/250000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 44, 316],⟨areaIndex (1,5,7),true,(183429/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 328, 12],⟨areaIndex (2,4,5),true,(73463/200000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,5,9),false,(653897/1000000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (4,5,9),false,(332393/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(332393/500000)⟩, ⟨areaIndex (2,5,9),false,(653897/1000000)⟩, ⟨areaIndex (2,4,5),true,(73463/200000)⟩,
   ⟨areaIndex (1,5,7),true,(183429/500000)⟩, ⟨areaIndex (1,4,9),true,(97579/250000)⟩, ⟨areaIndex (1,4,5),true,(20109/62500)⟩,
   ⟨areaIndex (1,2,3),true,(67543/200000)⟩, ⟨areaIndex (0,5,9),true,(209091/500000)⟩, ⟨areaIndex (0,4,5),true,(295121/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(131343/1000000)⟩, ⟨areaIndex (0,7,9),true,(126789/1000000)⟩, ⟨areaIndex (1,4,8),true,(51039/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(67543/200000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(295121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[313, 17, 19, 353, 363, 22, 346],⟨areaIndex (1,3,8),true,(230013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[314, 18, 20, 354, 43, 17, 6],⟨areaIndex (1,7,8),true,(155767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[315, 19, 21, 355, 362, 342, 145],⟨areaIndex (2,3,8),true,(169767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[316, 20, 22, 356, 38, 339, 30],⟨areaIndex (2,7,8),true,(128849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[314, 342, 349, 27, 366, 363, 25],⟨areaIndex (0,4,7),true,(175167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[315, 343, 350, 28, 12, 9, 335],⟨areaIndex (4,5,7),true,(40103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[315, 43, 24, 5, 353, 343, 32],⟨areaIndex (2,8,9),true,(29853/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[315, 334, 18, 352, 20, 46, 31],⟨areaIndex (4,7,8),true,(13461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[315, 332, 19, 24, 9, 290, 11],⟨areaIndex (2,5,7),false,(74321/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[285, 198, 36, 347, 373, 372, 370],⟨areaIndex (0,1,7),true,(15019/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(15019/125000)⟩, ⟨areaIndex (2,5,7),false,(74321/125000)⟩, ⟨areaIndex (4,7,8),true,(13461/100000)⟩,
   ⟨areaIndex (2,8,9),true,(29853/200000)⟩, ⟨areaIndex (4,5,7),true,(40103/250000)⟩, ⟨areaIndex (0,4,7),true,(175167/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(128849/1000000)⟩, ⟨areaIndex (2,3,8),true,(169767/500000)⟩, ⟨areaIndex (1,7,8),true,(155767/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(230013/1000000)⟩, ⟨areaIndex (0,2,5),true,(295121/1000000)⟩, ⟨areaIndex (1,2,5),true,(67543/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[286, 199, 37, 348, 18, 11],⟨areaIndex (1,2,7),true,(15181/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[287, 48, 344, 8, 12, 357],⟨areaIndex (1,5,8),true,(118443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 334, 8, 345, 352, 342, 341],⟨areaIndex (3,4,8),true,(122093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 333, 6, 346, 13, 22],⟨areaIndex (0,5,8),true,(12681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 334, 7, 347, 157, 181],⟨areaIndex (3,5,8),true,(75673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 335, 8, 348, 19, 40],⟨areaIndex (4,5,8),true,(20293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 337, 340, 10, 375, 16, 373],⟨areaIndex (0,2,7),true,(81743/500000)⟩⟩, .regular ⟨.polynomial 26,[370, 3, 1],⟨areaIndex (0,4,5),true,(295913/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 30, 342],⟨areaIndex (0,4,9),true,(98739/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 34, 339],⟨areaIndex (0,5,9),true,(209397/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 365, 358],⟨areaIndex (1,2,3),true,(33781/100000)⟩⟩, .regular ⟨.polynomial 46,[9, 19, 343],⟨areaIndex (1,5,7),true,(36721/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(36721/100000)⟩, ⟨areaIndex (1,2,3),true,(33781/100000)⟩, ⟨areaIndex (0,5,9),true,(209397/500000)⟩,
   ⟨areaIndex (0,4,9),true,(98739/250000)⟩, ⟨areaIndex (0,4,5),true,(295913/1000000)⟩, ⟨areaIndex (0,2,7),true,(81743/500000)⟩,
   ⟨areaIndex (4,5,8),true,(20293/200000)⟩, ⟨areaIndex (3,5,8),true,(75673/500000)⟩, ⟨areaIndex (0,5,8),true,(12681/125000)⟩,
   ⟨areaIndex (3,4,8),true,(122093/1000000)⟩, ⟨areaIndex (1,5,8),true,(118443/1000000)⟩, ⟨areaIndex (1,2,7),true,(15181/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[10, 36, 342],⟨areaIndex (1,5,9),true,(458651/1000000)⟩⟩, .regular ⟨.polynomial 29,[43, 356, 7],⟨areaIndex (2,4,5),true,(73499/200000)⟩⟩,
   .regular ⟨.polynomial 30,[357, 20, 346],⟨areaIndex (2,5,7),true,(314849/1000000)⟩⟩, .regular ⟨.polynomial 31,[358, 18, 345],⟨areaIndex (2,5,9),true,(67053/200000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 350, 347],⟨areaIndex (4,5,9),true,(86603/250000)⟩⟩, .regular ⟨.polynomial 32,[19, 351, 346],⟨areaIndex (4,8,9),true,(32061/100000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 3, 29, 366, 304],⟨areaIndex (1,2,7),true,(37973/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 359, 375, 369, 305],⟨areaIndex (1,3,4),true,(110533/500000)⟩⟩,
   .regular ⟨.polynomial 33,[389, 360, 12, 370, 312],⟨areaIndex (0,3,4),true,(82711/500000)⟩⟩, .regular ⟨.polynomial 6,[390, 3, 384, 366, 343],⟨areaIndex (2,4,8),true,(17327/100000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 352, 12, 365, 35],⟨areaIndex (0,5,8),true,(3173/31250)⟩⟩, .regular ⟨.polynomial 34,[34, 18, 379, 366, 309],⟨areaIndex (1,5,8),true,(23699/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(23699/200000)⟩, ⟨areaIndex (0,5,8),true,(3173/31250)⟩, ⟨areaIndex (2,4,8),true,(17327/100000)⟩,
   ⟨areaIndex (0,3,4),true,(82711/500000)⟩, ⟨areaIndex (1,3,4),true,(110533/500000)⟩, ⟨areaIndex (1,2,7),true,(37973/250000)⟩,
   ⟨areaIndex (4,8,9),true,(32061/100000)⟩, ⟨areaIndex (4,5,9),true,(86603/250000)⟩, ⟨areaIndex (2,5,9),true,(67053/200000)⟩,
   ⟨areaIndex (2,5,7),true,(314849/1000000)⟩, ⟨areaIndex (2,4,5),true,(73499/200000)⟩, ⟨areaIndex (1,5,9),true,(458651/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[10, 354, 367, 7, 37],⟨areaIndex (4,5,8),true,(50767/500000)⟩⟩, .regular ⟨.polynomial 36,[375, 13, 365, 6, 11, 380, 311],⟨areaIndex (1,4,7),true,(41553/250000)⟩⟩,
   .regular ⟨.polynomial 38,[389, 10, 8, 36, 17, 369, 318],⟨areaIndex (0,8,9),true,(112711/500000)⟩⟩, .regular ⟨.polynomial 50,[50, 11, 9, 38, 43, 370, 319],⟨areaIndex (1,8,9),true,(49597/200000)⟩⟩,
   .regular ⟨.polynomial 54,[400, 358, 391, 15, 300, 11, 349],⟨areaIndex (1,4,8),true,(51147/500000)⟩⟩, .regular ⟨.polynomial 40,[398, 360, 21, 370, 39, 363, 321],⟨areaIndex (0,7,9),true,(127151/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 361, 386, 371, 41, 367, 316],⟨areaIndex (1,7,9),true,(8213/62500)⟩⟩, .regular ⟨.polynomial 41,[394, 8, 6],⟨areaIndex (0,4,5),true,(29607/100000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 5, 362],⟨areaIndex (0,5,9),true,(209979/500000)⟩⟩, .regular ⟨.polynomial 13,[14, 388, 381],⟨areaIndex (1,2,3),true,(84473/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 10, 9],⟨areaIndex (1,4,5),true,(322323/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 4, 369],⟨areaIndex (1,4,9),true,(19531/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(19531/50000)⟩, ⟨areaIndex (1,4,5),true,(322323/1000000)⟩, ⟨areaIndex (1,2,3),true,(84473/250000)⟩,
   ⟨areaIndex (0,5,9),true,(209979/500000)⟩, ⟨areaIndex (0,4,5),true,(29607/100000)⟩, ⟨areaIndex (1,7,9),true,(8213/62500)⟩,
   ⟨areaIndex (0,7,9),true,(127151/1000000)⟩, ⟨areaIndex (1,4,8),true,(51147/500000)⟩, ⟨areaIndex (1,8,9),true,(49597/200000)⟩,
   ⟨areaIndex (0,8,9),true,(112711/500000)⟩, ⟨areaIndex (1,4,7),true,(41553/250000)⟩, ⟨areaIndex (4,5,8),true,(50767/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 52,[12, 44, 368],⟨areaIndex (1,5,7),true,(183631/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 380, 12],⟨areaIndex (2,4,5),true,(91951/250000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,5,9),false,(163397/250000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (4,5,9),false,(132947/200000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(84473/250000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(29607/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[365, 17, 19, 405, 415, 22, 398],⟨areaIndex (1,3,8),true,(230061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[366, 18, 20, 406, 43, 17, 6],⟨areaIndex (1,7,8),true,(2436/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[367, 19, 21, 407, 414, 394, 197],⟨areaIndex (2,3,8),true,(169779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[368, 20, 22, 408, 38, 391, 30],⟨areaIndex (2,7,8),true,(128921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[366, 394, 401, 27, 418, 415, 25],⟨areaIndex (0,4,7),true,(175267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[367, 395, 402, 28, 12, 9, 387],⟨areaIndex (4,5,7),true,(32111/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(32111/200000)⟩, ⟨areaIndex (0,4,7),true,(175267/1000000)⟩, ⟨areaIndex (2,7,8),true,(128921/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(169779/500000)⟩, ⟨areaIndex (1,7,8),true,(2436/15625)⟩, ⟨areaIndex (1,3,8),true,(230061/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(29607/100000)⟩, ⟨areaIndex (1,2,5),true,(84473/250000)⟩, ⟨areaIndex (4,5,9),false,(132947/200000)⟩,
   ⟨areaIndex (2,5,9),false,(163397/250000)⟩, ⟨areaIndex (2,4,5),true,(91951/250000)⟩, ⟨areaIndex (1,5,7),true,(183631/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[367, 43, 24, 5, 405, 395, 32],⟨areaIndex (2,8,9),true,(149289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[367, 386, 18, 404, 20, 46, 31],⟨areaIndex (4,7,8),true,(8427/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[367, 384, 19, 24, 9, 342, 11],⟨areaIndex (2,5,7),false,(594471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[337, 250, 36, 399, 17, 10],⟨areaIndex (1,2,7),true,(151939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[338, 47, 395, 7, 11, 408],⟨areaIndex (1,5,8),true,(4741/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 385, 7, 396, 403, 393, 392],⟨areaIndex (3,4,8),true,(61049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 384, 5, 397, 12, 21],⟨areaIndex (0,5,8),true,(25471/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[16, 385, 6, 398, 208, 232],⟨areaIndex (3,5,8),true,(75709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 386, 7, 399, 18, 39],⟨areaIndex (4,5,8),true,(50813/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[17, 388, 391, 9, 426, 15, 424],⟨areaIndex (0,2,7),true,(20453/125000)⟩⟩,
   .regular ⟨.polynomial 26,[421, 3, 1],⟨areaIndex (0,4,5),true,(29651/100000)⟩⟩, .regular ⟨.polynomial 27,[12, 29, 393],⟨areaIndex (0,4,9),true,(197709/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(197709/500000)⟩, ⟨areaIndex (0,4,5),true,(29651/100000)⟩, ⟨areaIndex (0,2,7),true,(20453/125000)⟩,
   ⟨areaIndex (4,5,8),true,(50813/500000)⟩, ⟨areaIndex (3,5,8),true,(75709/500000)⟩, ⟨areaIndex (0,5,8),true,(25471/250000)⟩,
   ⟨areaIndex (3,4,8),true,(61049/500000)⟩, ⟨areaIndex (1,5,8),true,(4741/40000)⟩, ⟨areaIndex (1,2,7),true,(151939/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(594471/1000000)⟩, ⟨areaIndex (4,7,8),true,(8427/62500)⟩, ⟨areaIndex (2,8,9),true,(149289/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 45,[5, 33, 390],⟨areaIndex (0,5,9),true,(210153/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 416, 409],⟨areaIndex (1,2,3),true,(337939/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 18, 394],⟨areaIndex (1,5,7),true,(367429/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 35, 393],⟨areaIndex (1,5,9),true,(45951/100000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 407, 7],⟨areaIndex (2,4,5),true,(45987/125000)⟩⟩, .regular ⟨.polynomial 30,[408, 19, 397],⟨areaIndex (2,5,7),true,(314921/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[409, 17, 396],⟨areaIndex (2,5,9),true,(335289/1000000)⟩⟩, .regular ⟨.polynomial 0,[19, 401, 398],⟨areaIndex (4,5,9),true,(69311/200000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 402, 397],⟨areaIndex (4,8,9),true,(5013/15625)⟩⟩, .regular ⟨.polynomial 47,[7, 3, 28, 417, 355],⟨areaIndex (1,2,7),true,(75991/500000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 410, 426, 420, 356],⟨areaIndex (1,3,4),true,(221079/1000000)⟩⟩, .regular ⟨.polynomial 33,[440, 411, 12, 421, 363],⟨areaIndex (0,3,4),true,(165653/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(165653/1000000)⟩, ⟨areaIndex (1,3,4),true,(221079/1000000)⟩, ⟨areaIndex (1,2,7),true,(75991/500000)⟩,
   ⟨areaIndex (4,8,9),true,(5013/15625)⟩, ⟨areaIndex (4,5,9),true,(69311/200000)⟩, ⟨areaIndex (2,5,9),true,(335289/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(314921/1000000)⟩, ⟨areaIndex (2,4,5),true,(45987/125000)⟩, ⟨areaIndex (1,5,9),true,(45951/100000)⟩,
   ⟨areaIndex (1,5,7),true,(367429/1000000)⟩, ⟨areaIndex (1,2,3),true,(337939/1000000)⟩, ⟨areaIndex (0,5,9),true,(210153/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 6,[441, 3, 435, 417, 394],⟨areaIndex (2,4,8),true,(173369/1000000)⟩⟩, .regular ⟨.polynomial 48,[31, 403, 12, 416, 34],⟨areaIndex (0,5,8),true,(50967/500000)⟩⟩,
   .regular ⟨.polynomial 34,[33, 18, 430, 417, 360],⟨areaIndex (1,5,8),true,(118551/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 405, 418, 7, 36],⟨areaIndex (4,5,8),true,(5083/50000)⟩⟩,
   .regular ⟨.polynomial 36,[426, 13, 416, 6, 11, 431, 362],⟨areaIndex (1,4,7),true,(16633/100000)⟩⟩, .regular ⟨.polynomial 38,[440, 10, 8, 35, 17, 420, 369],⟨areaIndex (0,8,9),true,(225997/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[49, 11, 9, 37, 42, 421, 370],⟨areaIndex (1,8,9),true,(248311/1000000)⟩⟩, .regular ⟨.polynomial 54,[451, 409, 442, 15, 351, 11, 400],⟨areaIndex (1,4,8),true,(102401/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[449, 411, 21, 421, 38, 414, 372],⟨areaIndex (0,7,9),true,(2547/20000)⟩⟩, .regular ⟨.polynomial 12,[19, 412, 437, 422, 40, 418, 367],⟨areaIndex (1,7,9),true,(131439/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[445, 8, 6],⟨areaIndex (0,4,5),true,(148297/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 413],⟨areaIndex (0,5,9),true,(420931/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(420931/1000000)⟩, ⟨areaIndex (0,4,5),true,(148297/500000)⟩, ⟨areaIndex (1,7,9),true,(131439/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(2547/20000)⟩, ⟨areaIndex (1,4,8),true,(102401/1000000)⟩, ⟨areaIndex (1,8,9),true,(248311/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(225997/1000000)⟩, ⟨areaIndex (1,4,7),true,(16633/100000)⟩, ⟨areaIndex (4,5,8),true,(5083/50000)⟩,
   ⟨areaIndex (1,5,8),true,(118551/1000000)⟩, ⟨areaIndex (0,5,8),true,(50967/500000)⟩, ⟨areaIndex (2,4,8),true,(173369/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 13,[14, 439, 432],⟨areaIndex (1,2,3),true,(168991/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 10, 9],⟨areaIndex (1,4,5),true,(80653/250000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 429, 10],⟨areaIndex (2,4,5),true,(368029/1000000)⟩⟩, .regular ⟨.polynomial 20,[19],⟨areaIndex (2,5,9),false,(130689/200000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (4,5,9),false,(664711/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(168991/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(148297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[414, 15, 17, 454, 464, 20, 447],⟨areaIndex (1,3,8),true,(28761/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[415, 16, 18, 455, 462, 442, 245],⟨areaIndex (2,3,8),true,(33957/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[416, 17, 19, 456, 35, 439, 27],⟨areaIndex (2,7,8),true,(128959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[414, 442, 449, 24, 466, 463, 22],⟨areaIndex (0,4,7),true,(87661/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[415, 443, 450, 25, 9, 8, 435],⟨areaIndex (4,5,7),true,(10039/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(10039/62500)⟩, ⟨areaIndex (0,4,7),true,(87661/500000)⟩, ⟨areaIndex (2,7,8),true,(128959/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33957/100000)⟩, ⟨areaIndex (1,3,8),true,(28761/125000)⟩, ⟨areaIndex (0,2,5),true,(148297/500000)⟩,
   ⟨areaIndex (1,2,5),true,(168991/500000)⟩, ⟨areaIndex (4,5,9),false,(664711/1000000)⟩, ⟨areaIndex (2,5,9),false,(130689/200000)⟩,
   ⟨areaIndex (2,4,5),true,(368029/1000000)⟩, ⟨areaIndex (1,4,5),true,(80653/250000)⟩, ⟨areaIndex (1,2,3),true,(168991/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[415, 40, 21, 4, 453, 443, 29],⟨areaIndex (2,8,9),true,(149301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[415, 434, 15, 452, 17, 43, 28],⟨areaIndex (4,7,8),true,(16867/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[415, 432, 16, 21, 8, 390, 10],⟨areaIndex (2,5,7),false,(23777/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[385, 298, 33, 447, 14, 9],⟨areaIndex (1,2,7),true,(76003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[386, 44, 443, 7, 10, 456],⟨areaIndex (1,5,8),true,(59283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 433, 7, 444, 451, 441, 440],⟨areaIndex (3,4,8),true,(1221/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 432, 5, 445, 11, 18],⟨areaIndex (0,5,8),true,(2553/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 433, 6, 446, 256, 280],⟨areaIndex (3,5,8),true,(151451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[16, 434, 7, 447, 17, 36],⟨areaIndex (4,5,8),true,(101701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[16, 436, 439, 9, 474, 14, 472],⟨areaIndex (0,2,7),true,(1637/10000)⟩⟩,
   .regular ⟨.polynomial 26,[469, 3, 1],⟨areaIndex (0,4,5),true,(296821/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 26, 441],⟨areaIndex (0,4,9),true,(49459/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(49459/125000)⟩, ⟨areaIndex (0,4,5),true,(296821/1000000)⟩, ⟨areaIndex (0,2,7),true,(1637/10000)⟩,
   ⟨areaIndex (4,5,8),true,(101701/1000000)⟩, ⟨areaIndex (3,5,8),true,(151451/1000000)⟩, ⟨areaIndex (0,5,8),true,(2553/25000)⟩,
   ⟨areaIndex (3,4,8),true,(1221/10000)⟩, ⟨areaIndex (1,5,8),true,(59283/500000)⟩, ⟨areaIndex (1,2,7),true,(76003/500000)⟩,
   ⟨areaIndex (2,5,7),false,(23777/40000)⟩, ⟨areaIndex (4,7,8),true,(16867/125000)⟩, ⟨areaIndex (2,8,9),true,(149301/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 45,[5, 30, 438],⟨areaIndex (0,5,9),true,(421117/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 464, 457],⟨areaIndex (1,2,3),true,(169003/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 31, 440],⟨areaIndex (1,5,9),true,(459877/1000000)⟩⟩, .regular ⟨.polynomial 29,[38, 454, 6],⟨areaIndex (2,4,5),true,(36807/100000)⟩⟩,
   .regular ⟨.polynomial 30,[455, 18, 444],⟨areaIndex (2,5,7),true,(314959/1000000)⟩⟩, .regular ⟨.polynomial 31,[456, 16, 443],⟨areaIndex (2,5,9),true,(335301/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 448, 445],⟨areaIndex (4,5,9),true,(5416/15625)⟩⟩, .regular ⟨.polynomial 32,[17, 449, 444],⟨areaIndex (4,8,9),true,(40117/125000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 3, 26, 464, 402],⟨areaIndex (1,2,7),true,(152029/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 457, 473, 467, 403],⟨areaIndex (1,3,4),true,(110543/500000)⟩⟩,
   .regular ⟨.polynomial 33,[487, 458, 11, 468, 410],⟨areaIndex (0,3,4),true,(165773/1000000)⟩⟩, .regular ⟨.polynomial 6,[488, 3, 482, 464, 441],⟨areaIndex (2,4,8),true,(21677/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(21677/125000)⟩, ⟨areaIndex (0,3,4),true,(165773/1000000)⟩, ⟨areaIndex (1,3,4),true,(110543/500000)⟩,
   ⟨areaIndex (1,2,7),true,(152029/1000000)⟩, ⟨areaIndex (4,8,9),true,(40117/125000)⟩, ⟨areaIndex (4,5,9),true,(5416/15625)⟩,
   ⟨areaIndex (2,5,9),true,(335301/1000000)⟩, ⟨areaIndex (2,5,7),true,(314959/1000000)⟩, ⟨areaIndex (2,4,5),true,(36807/100000)⟩,
   ⟨areaIndex (1,5,9),true,(459877/1000000)⟩, ⟨areaIndex (1,2,3),true,(169003/500000)⟩, ⟨areaIndex (0,5,9),true,(421117/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 48,[29, 450, 11, 463, 32],⟨areaIndex (0,5,8),true,(51073/500000)⟩⟩, .regular ⟨.polynomial 34,[31, 17, 477, 464, 407],⟨areaIndex (1,5,8),true,(118579/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 452, 465, 7, 34],⟨areaIndex (4,5,8),true,(101717/1000000)⟩⟩, .regular ⟨.polynomial 38,[486, 9, 7, 32, 15, 466, 415],⟨areaIndex (0,8,9),true,(56577/250000)⟩⟩,
   .regular ⟨.polynomial 54,[496, 454, 487, 13, 396, 9, 445],⟨areaIndex (1,4,8),true,(6403/62500)⟩⟩, .regular ⟨.polynomial 40,[494, 456, 18, 466, 34, 459, 417],⟨areaIndex (0,7,9),true,(63729/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 457, 482, 467, 36, 463, 412],⟨areaIndex (1,7,9),true,(26291/200000)⟩⟩, .regular ⟨.polynomial 41,[490, 6, 4],⟨areaIndex (0,4,5),true,(296863/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 4, 458],⟨areaIndex (0,5,9),true,(210727/500000)⟩⟩, .regular ⟨.polynomial 13,[12, 484, 477],⟨areaIndex (1,2,3),true,(338029/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 8, 7],⟨areaIndex (1,4,5),true,(40343/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 474, 8],⟨areaIndex (2,4,5),true,(368133/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(368133/1000000)⟩, ⟨areaIndex (1,4,5),true,(40343/125000)⟩, ⟨areaIndex (1,2,3),true,(338029/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(210727/500000)⟩, ⟨areaIndex (0,4,5),true,(296863/1000000)⟩, ⟨areaIndex (1,7,9),true,(26291/200000)⟩,
   ⟨areaIndex (0,7,9),true,(63729/500000)⟩, ⟨areaIndex (1,4,8),true,(6403/62500)⟩, ⟨areaIndex (0,8,9),true,(56577/250000)⟩,
   ⟨areaIndex (4,5,8),true,(101717/1000000)⟩, ⟨areaIndex (1,5,8),true,(118579/1000000)⟩, ⟨areaIndex (0,5,8),true,(51073/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 20,[17],⟨areaIndex (2,5,9),false,(10209/15625)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(338029/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(296863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[458, 12, 14, 498, 508, 17, 491],⟨areaIndex (1,3,8),true,(230103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[459, 13, 15, 499, 30, 482, 23],⟨areaIndex (2,7,8),true,(128979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[457, 485, 492, 20, 509, 506, 18],⟨areaIndex (0,4,7),true,(3507/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[458, 486, 493, 21, 7, 6, 478],⟨areaIndex (4,5,7),true,(10041/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[458, 35, 17, 3, 496, 486, 25],⟨areaIndex (2,8,9),true,(149307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[458, 477, 13, 495, 15, 38, 24],⟨areaIndex (4,7,8),true,(134983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[427, 340, 28, 489, 11, 7],⟨areaIndex (1,2,7),true,(152041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[9, 472, 2, 485, 7, 13],⟨areaIndex (0,5,8),true,(102243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 473, 3, 486, 296, 320],⟨areaIndex (3,5,8),true,(151467/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(151467/1000000)⟩, ⟨areaIndex (0,5,8),true,(102243/1000000)⟩, ⟨areaIndex (1,2,7),true,(152041/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(134983/1000000)⟩, ⟨areaIndex (2,8,9),true,(149307/1000000)⟩, ⟨areaIndex (4,5,7),true,(10041/62500)⟩,
   ⟨areaIndex (0,4,7),true,(3507/20000)⟩, ⟨areaIndex (2,7,8),true,(128979/1000000)⟩, ⟨areaIndex (1,3,8),true,(230103/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(296863/1000000)⟩, ⟨areaIndex (1,2,5),true,(338029/1000000)⟩, ⟨areaIndex (2,5,9),false,(10209/15625)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 474, 4, 487, 12, 29],⟨areaIndex (4,5,8),true,(12717/125000)⟩⟩, .regular ⟨.polynomial 27,[7, 19, 479],⟨areaIndex (0,4,9),true,(12369/31250)⟩⟩,
   .regular ⟨.polynomial 45,[3, 22, 476],⟨areaIndex (0,5,9),true,(421551/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 502, 495],⟨areaIndex (1,2,3),true,(338041/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 491, 3],⟨areaIndex (2,4,5),true,(46019/125000)⟩⟩, .regular ⟨.polynomial 30,[492, 12, 481],⟨areaIndex (2,5,7),true,(314979/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[493, 10, 480],⟨areaIndex (2,5,9),true,(335307/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 485, 482],⟨areaIndex (4,5,9),true,(10833/31250)⟩⟩,
   .regular ⟨.polynomial 32,[11, 486, 481],⟨areaIndex (4,8,9),true,(320983/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 3, 19, 501, 439],⟨areaIndex (1,2,7),true,(152053/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 494, 510, 504, 440],⟨areaIndex (1,3,4),true,(22109/100000)⟩⟩, .regular ⟨.polynomial 48,[20, 485, 8, 498, 22],⟨areaIndex (0,5,8),true,(102257/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(102257/1000000)⟩, ⟨areaIndex (1,3,4),true,(22109/100000)⟩, ⟨areaIndex (1,2,7),true,(152053/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(320983/1000000)⟩, ⟨areaIndex (4,5,9),true,(10833/31250)⟩, ⟨areaIndex (2,5,9),true,(335307/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(314979/1000000)⟩, ⟨areaIndex (2,4,5),true,(46019/125000)⟩, ⟨areaIndex (1,2,3),true,(338041/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(421551/1000000)⟩, ⟨areaIndex (0,4,9),true,(12369/31250)⟩, ⟨areaIndex (4,5,8),true,(12717/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 34,[22, 12, 512, 499, 442],⟨areaIndex (1,5,8),true,(118593/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 487, 500, 5, 24],⟨areaIndex (4,5,8),true,(6359/62500)⟩⟩,
   .regular ⟨.polynomial 38,[521, 7, 5, 23, 12, 501, 450],⟨areaIndex (0,8,9),true,(45293/200000)⟩⟩, .regular ⟨.polynomial 12,[11, 490, 515, 500, 25, 496, 445],⟨areaIndex (1,7,9),true,(16433/125000)⟩⟩,
   .regular ⟨.polynomial 41,[523, 4, 2],⟨areaIndex (0,4,5),true,(297001/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 2, 491],⟨areaIndex (0,5,9),true,(210861/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 517, 510],⟨areaIndex (1,2,3),true,(338053/1000000)⟩⟩, .regular ⟨.polynomial 55,[518, 3, 500],⟨areaIndex (1,3,9),true,(39683/125000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,5,9),false,(20417/31250)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(297001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[489, 8, 10, 529, 539, 11, 522],⟨areaIndex (1,3,8),true,(230111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[486, 23, 10, 0, 524, 514, 16],⟨areaIndex (2,8,9),true,(149311/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(149311/1000000)⟩, ⟨areaIndex (1,3,8),true,(230111/1000000)⟩, ⟨areaIndex (0,2,5),true,(297001/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(20417/31250)⟩, ⟨areaIndex (1,3,9),true,(39683/125000)⟩, ⟨areaIndex (1,2,3),true,(338053/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(210861/500000)⟩, ⟨areaIndex (0,4,5),true,(297001/1000000)⟩, ⟨areaIndex (1,7,9),true,(16433/125000)⟩,
   ⟨areaIndex (0,8,9),true,(45293/200000)⟩, ⟨areaIndex (4,5,8),true,(6359/62500)⟩, ⟨areaIndex (1,5,8),true,(118593/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[3, 498, 0, 511, 2, 6],⟨areaIndex (0,5,8),true,(51153/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[4, 499, 1, 512, 322, 346],⟨areaIndex (3,5,8),true,(75737/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(75737/500000)⟩, ⟨areaIndex (0,5,8),true,(51153/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(297001/1000000)⟩, ⟨areaIndex (0,5,8),true,(51153/500000)⟩, ⟨areaIndex (0,5,9),true,(210861/500000)⟩,
   ⟨areaIndex (0,8,9),true,(45293/200000)⟩, ⟨areaIndex (1,2,3),true,(338053/1000000)⟩, ⟨areaIndex (1,3,9),true,(39683/125000)⟩,
   ⟨areaIndex (1,7,9),true,(16433/125000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(75737/500000)⟩, ⟨areaIndex (4,8,9),true,(320983/1000000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmpStage1
