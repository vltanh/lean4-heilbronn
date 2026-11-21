module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) false,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩,
   ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩,
   ⟨areaIndex (0,2,8),false,(15385637873/20000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (844145763417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401149209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (12801267/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (362268413/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (120431961/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (334607913/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (84536417/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (15385637873/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (318878499293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (175426260319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (165392087/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 4 1 2 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 4 2 3 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 4 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 4 3 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 7 2 3 5 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 7 2 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 3 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 4 2 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 8 4 5 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 5 0 2 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 9 0 2 4 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 7 0 2 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 0 1 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 9 1 4 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 8 0 1 2 4

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 1 4 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 8 3 4 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 0 2 4 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 9 0 3 5 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,3,5,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,5,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (3,5,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (4,5,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (5,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[(1,5,8),(5,8,9)]), ((1023/1000),[(1,5,8)]), ((-1023/1000),[(1,5,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,1,4) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,1,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,2,8) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,3,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,4,5) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,5,8) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (4,5,7) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 4 1 3 5 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 4 1 5 7 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 4 2 5 7 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 8 2 4 5 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 1 9 0 2 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 3 1 4 5 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 2 5 0 1 7 8

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 2 5 0 4 7 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 2 5 1 4 7 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 3 5 0 1 7 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 3 5 1 4 7 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 4 7 0 1 2 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 4 7 3 5 8 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 5 7 0 1 4 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 5 7 1 2 3 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 5 9 1 3 7 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 7 8 0 1 2 9

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 7 8 1 2 4 5

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 7 9 0 2 5 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,1,5,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (0,2,3,4)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (0,2,7,8)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (0,3,5,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (1,3,5,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (2,3,5,8)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .fan (1,3,5) 8

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (1,4,5) 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .fan (2,3,5) 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 25],⟨areaIndex (3,7,8),false,(202449/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 61, 36],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 61, 36],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 44, 37],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 39, 31],⟨areaIndex (3,7,9),false,(430299/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 39, 31],⟨areaIndex (3,8,9),false,(430299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 65, 71, 70, 24],⟨areaIndex (0,1,3),true,(4803/31250)⟩⟩, .regular ⟨.polynomial 7,[71, 65, 70, 67, 23],⟨areaIndex (0,2,7),true,(35603/250000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 50, 71, 60, 19],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 8,[76, 51, 72, 61, 26],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 9,[65, 54, 62, 55, 13],⟨areaIndex (1,2,3),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 45, 70, 61, 26],⟨areaIndex (1,3,8),true,(47247/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(47247/200000)⟩, ⟨areaIndex (1,2,3),true,(101017/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,7),true,(35603/250000)⟩, ⟨areaIndex (0,1,3),true,(4803/31250)⟩,
   ⟨areaIndex (3,8,9),false,(430299/1000000)⟩, ⟨areaIndex (3,7,9),false,(430299/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩,
   ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (3,7,8),false,(202449/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[75, 43, 69, 55, 25],⟨areaIndex (2,4,8),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 12,[79, 58, 74, 68, 23],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩,
   .regular ⟨.polynomial 13,[80, 47, 75, 62, 24],⟨areaIndex (0,5,9),true,(188137/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 21, 1, 49, 76],⟨areaIndex (2,5,8),false,(33373/50000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 17, 1, 50, 77],⟨areaIndex (5,8,9),false,(562221/1000000)⟩⟩, .regular ⟨.polynomial 16,[67, 44, 65, 52, 18],⟨areaIndex (1,5,7),true,(141451/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 44, 52, 48, 19],⟨areaIndex (4,5,8),true,(112787/1000000)⟩⟩, .regular ⟨.polynomial 18,[79, 51, 77, 54, 17],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 49, 67, 57, 19],⟨areaIndex (1,4,8),true,(75621/500000)⟩⟩, .regular ⟨.polynomial 20,[73, 54, 69, 65, 30],⟨areaIndex (2,5,9),true,(57431/500000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 52, 0, 58, 23],⟨areaIndex (2,4,9),true,(293/3125)⟩⟩, .regular ⟨.polynomial 22,[77, 80, 70, 86, 76, 81, 47],⟨areaIndex (2,7,8),true,(97943/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(97943/1000000)⟩, ⟨areaIndex (2,4,9),true,(293/3125)⟩, ⟨areaIndex (2,5,9),true,(57431/500000)⟩,
   ⟨areaIndex (1,4,8),true,(75621/500000)⟩, ⟨areaIndex (3,4,7),true,(51063/500000)⟩, ⟨areaIndex (4,5,8),true,(112787/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(141451/1000000)⟩, ⟨areaIndex (5,8,9),false,(562221/1000000)⟩, ⟨areaIndex (2,5,8),false,(33373/50000)⟩,
   ⟨areaIndex (0,5,9),true,(188137/1000000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (2,4,8),true,(41591/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69, 81, 58, 87, 65, 86, 37],⟨areaIndex (2,3,8),true,(266687/1000000)⟩⟩, .regular ⟨.polynomial 23,[70, 82, 59, 88, 66, 87, 21],⟨areaIndex (0,4,5),true,(367241/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[59, 89, 4, 88, 70, 0, 32],⟨areaIndex (0,4,9),true,(585633/1000000)⟩⟩, .regular ⟨.polynomial 25,[61, 0, 53, 89, 60, 84, 40],⟨areaIndex (3,8,9),true,(126849/500000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 1, 54, 90, 61, 85, 22],⟨areaIndex (0,4,5),true,(91493/200000)⟩⟩, .regular ⟨.polynomial 26,[74, 85, 63, 21, 70, 89, 25],⟨areaIndex (0,5,7),true,(184101/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[63, 22, 8, 90, 74, 0, 36],⟨areaIndex (0,7,9),true,(67687/500000)⟩⟩, .regular ⟨.polynomial 28,[65, 0, 57, 91, 64, 87, 25],⟨areaIndex (0,5,7),true,(239551/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[65, 22, 10, 83, 76, 81, 38],⟨areaIndex (1,4,9),true,(41789/250000)⟩⟩, .regular ⟨.polynomial 30,[65, 72, 60, 20, 63, 9, 17],⟨areaIndex (4,7,9),true,(163891/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[97, 67, 11, 95, 25, 72, 40],⟨areaIndex (0,4,9),true,(593803/1000000)⟩⟩, .regular ⟨.polynomial 32,[98, 68, 6, 79, 54, 37, 39],⟨areaIndex (0,3,9),true,(46157/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(46157/125000)⟩, ⟨areaIndex (0,4,9),true,(593803/1000000)⟩, ⟨areaIndex (4,7,9),true,(163891/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(41789/250000)⟩, ⟨areaIndex (0,5,7),true,(239551/1000000)⟩, ⟨areaIndex (0,7,9),true,(67687/500000)⟩,
   ⟨areaIndex (0,5,7),true,(184101/1000000)⟩, ⟨areaIndex (0,4,5),true,(91493/200000)⟩, ⟨areaIndex (3,8,9),true,(126849/500000)⟩,
   ⟨areaIndex (0,4,9),true,(585633/1000000)⟩, ⟨areaIndex (0,4,5),true,(367241/1000000)⟩, ⟨areaIndex (2,3,8),true,(266687/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[99, 63, 13, 4, 27, 68, 48],⟨areaIndex (2,5,7),true,(128753/1000000)⟩⟩, .regular ⟨.polynomial 34,[84, 22, 93, 85, 102, 64, 20],⟨areaIndex (0,1,7),true,(106289/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[67, 86, 85, 68, 17, 65, 21],⟨areaIndex (1,4,7),true,(84417/500000)⟩⟩, .regular ⟨.polynomial 36,[106, 68, 29, 95, 102, 86, 63],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 37,[70, 87, 88, 69, 7, 68, 48],⟨areaIndex (7,8,9),true,(109351/1000000)⟩⟩, .regular ⟨.polynomial 38,[79, 0, 74, 70, 77, 69, 41],⟨areaIndex (3,7,8),true,(98751/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[105, 69, 13, 82, 28, 8, 46],⟨areaIndex (0,7,9),true,(72853/500000)⟩⟩, .regular ⟨.polynomial 40,[104, 2, 77, 0, 102, 70, 38],⟨areaIndex (0,5,8),true,(53631/200000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 100, 91],⟨areaIndex (0,1,8),true,(292289/1000000)⟩⟩, .regular ⟨.polynomial 42,[105, 103, 25],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 43,[107, 10, 47],⟨areaIndex (0,5,9),true,(260957/1000000)⟩⟩, .regular ⟨.polynomial 44,[107, 103, 5],⟨areaIndex (0,3,8),true,(284751/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(284751/1000000)⟩, ⟨areaIndex (0,5,9),true,(260957/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩,
   ⟨areaIndex (0,1,8),true,(292289/1000000)⟩, ⟨areaIndex (0,5,8),true,(53631/200000)⟩, ⟨areaIndex (0,7,9),true,(72853/500000)⟩,
   ⟨areaIndex (3,7,8),true,(98751/1000000)⟩, ⟨areaIndex (7,8,9),true,(109351/1000000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩,
   ⟨areaIndex (1,4,7),true,(84417/500000)⟩, ⟨areaIndex (0,1,7),true,(106289/1000000)⟩, ⟨areaIndex (2,5,7),true,(128753/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[105, 4, 29],⟨areaIndex (0,4,5),true,(236971/500000)⟩⟩, .regular ⟨.polynomial 46,[31, 96, 77],⟨areaIndex (1,5,8),true,(327451/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[56, 55, 83],⟨areaIndex (2,5,9),false,(241161/500000)⟩⟩, .regular ⟨.polynomial 48,[14, 11, 79],⟨areaIndex (2,5,8),true,(321391/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[86, 10, 80],⟨areaIndex (3,5,7),true,(284751/1000000)⟩⟩, .regular ⟨.polynomial 50,[0, 54, 80],⟨areaIndex (3,7,9),false,(106137/250000)⟩⟩,
   .regular ⟨.polynomial 51,[88, 55, 26],⟨areaIndex (5,8,9),false,(455601/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 84, 83],⟨areaIndex (4,5,7),true,(298787/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[84, 83, 15],⟨areaIndex (5,8,9),true,(295351/1000000)⟩⟩, .support 54 ⟨areaIndex (1,5,8), areaIndex (5,8,9), areaIndex (1,5,9), (1023/1000)⟩ [7, 2] ⟨areaIndex (1,5,9),true,(90809/500000)⟩,
   .regular ⟨.polynomial 55,[47],⟨areaIndex (1,2,5),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 56,[10],⟨areaIndex (0,2,5),true,(236971/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(236971/500000)⟩, ⟨areaIndex (1,2,5),true,(101017/1000000)⟩, ⟨areaIndex (1,5,9),true,(90809/500000)⟩,
   ⟨areaIndex (5,8,9),true,(295351/1000000)⟩, ⟨areaIndex (4,5,7),true,(298787/1000000)⟩, ⟨areaIndex (5,8,9),false,(455601/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(106137/250000)⟩, ⟨areaIndex (3,5,7),true,(284751/1000000)⟩, ⟨areaIndex (2,5,8),true,(321391/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(241161/500000)⟩, ⟨areaIndex (1,5,8),true,(327451/1000000)⟩, ⟨areaIndex (0,4,5),true,(236971/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 57,[98],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 57,[106],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[84, 109, 118, 24, 16, 113, 99],⟨areaIndex (3,4,7),true,(129117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[78, 97, 19, 15, 129, 73],⟨areaIndex (1,5,8),false,(555367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[79, 98, 20, 16, 4, 3],⟨areaIndex (2,5,8),false,(467641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[80, 99, 21, 17, 56, 109, 43],⟨areaIndex (2,8,9),true,(100213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[81, 100, 22, 18, 30, 99],⟨areaIndex (3,8,9),true,(263547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[82, 101, 23, 19, 20, 68],⟨areaIndex (5,8,9),false,(215191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[81, 49, 24, 125, 33, 98],⟨areaIndex (4,8,9),true,(84749/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[5, 97, 116, 51, 5],⟨areaIndex (1,5,7),false,(369367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[6, 98, 117, 52, 122, 48, 4],⟨areaIndex (2,7,9),true,(49249/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[7, 99, 118, 53, 38, 101, 2],⟨areaIndex (4,7,9),true,(31997/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(31997/125000)⟩, ⟨areaIndex (2,7,9),true,(49249/500000)⟩, ⟨areaIndex (1,5,7),false,(369367/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(84749/500000)⟩, ⟨areaIndex (5,8,9),false,(215191/500000)⟩, ⟨areaIndex (3,8,9),true,(263547/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(100213/1000000)⟩, ⟨areaIndex (2,5,8),false,(467641/1000000)⟩, ⟨areaIndex (1,5,8),false,(555367/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129117/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 106, 20, 47, 12, 133],⟨areaIndex (0,5,8),true,(294511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 101, 33, 36, 140, 139, 28],⟨areaIndex (0,1,7),true,(147869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[9, 102, 34, 37, 9],⟨areaIndex (2,5,7),false,(275003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 103, 35, 38, 119, 108, 8],⟨areaIndex (3,7,9),true,(268007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,5, true⟩,[77, 103, 0, 23, 126, 18],⟨areaIndex (1,5,7),true,(72453/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,4, true⟩,[78, 104, 1, 24, 123, 81, 54],⟨areaIndex (2,4,7),false,(83899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,8, true⟩,[79, 105, 2, 25, 53, 13, 12],⟨areaIndex (2,7,8),false,(90489/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[80, 106, 3, 26, 80],⟨areaIndex (3,5,7),false,(110323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[81, 107, 4, 27, 18, 80],⟨areaIndex (4,5,7),false,(24989/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,8, false⟩,[82, 108, 5, 28, 115, 13],⟨areaIndex (5,7,8),false,(45189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[83, 25, 15, 116, 21, 126],⟨areaIndex (2,3,8),false,(457189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[84, 26, 16, 117, 84],⟨areaIndex (3,8,9),false,(103487/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(103487/250000)⟩, ⟨areaIndex (2,3,8),false,(457189/1000000)⟩, ⟨areaIndex (5,7,8),false,(45189/200000)⟩,
   ⟨areaIndex (4,5,7),false,(24989/50000)⟩, ⟨areaIndex (3,5,7),false,(110323/250000)⟩, ⟨areaIndex (2,7,8),false,(90489/500000)⟩,
   ⟨areaIndex (2,4,7),false,(83899/200000)⟩, ⟨areaIndex (1,5,7),true,(72453/500000)⟩, ⟨areaIndex (3,7,9),true,(268007/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(275003/1000000)⟩, ⟨areaIndex (0,1,7),true,(147869/1000000)⟩, ⟨areaIndex (0,5,8),true,(294511/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[85, 27, 17, 118, 122, 114],⟨areaIndex (4,5,8),true,(57341/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[4, 113, 114, 0, 115, 13],⟨areaIndex (4,8,9),true,(93939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[86, 113, 14, 30, 149, 26, 77],⟨areaIndex (0,2,7),true,(275509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[87, 114, 15, 31, 77, 28, 139],⟨areaIndex (1,2,7),true,(24277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[88, 31, 2, 3, 78, 29, 140],⟨areaIndex (1,2,8),true,(10011/100000)⟩⟩, .regular ⟨.polynomial 58,[136, 47],⟨areaIndex (1,3,5),true,(698601/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[50, 48],⟨areaIndex (2,3,5),true,(705239/1000000)⟩⟩, .regular ⟨.polynomial 60,[51, 120],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 0,[50, 51],⟨areaIndex (3,5,9),true,(89369/125000)⟩⟩, .regular ⟨.polynomial 61,[122, 52],⟨areaIndex (4,5,9),true,(709201/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 152, 55],⟨areaIndex (0,1,4),true,(409703/1000000)⟩⟩, .regular ⟨.polynomial 63,[21, 151, 142],⟨areaIndex (0,1,8),true,(333869/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(333869/1000000)⟩, ⟨areaIndex (0,1,4),true,(409703/1000000)⟩, ⟨areaIndex (4,5,9),true,(709201/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(89369/125000)⟩, ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (2,3,5),true,(705239/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(698601/1000000)⟩, ⟨areaIndex (1,2,8),true,(10011/100000)⟩, ⟨areaIndex (1,2,7),true,(24277/250000)⟩,
   ⟨areaIndex (0,2,7),true,(275509/1000000)⟩, ⟨areaIndex (4,8,9),true,(93939/500000)⟩, ⟨areaIndex (4,5,8),true,(57341/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[9, 152, 56],⟨areaIndex (0,2,8),true,(468147/1000000)⟩⟩, .regular ⟨.polynomial 65,[157, 155, 34],⟨areaIndex (0,3,4),true,(315117/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[155, 25, 13],⟨areaIndex (0,4,5),true,(502193/1000000)⟩⟩, .regular ⟨.polynomial 67,[22, 146, 127],⟨areaIndex (1,5,8),true,(165453/500000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 129, 128],⟨areaIndex (4,5,7),true,(150341/500000)⟩⟩, .regular ⟨.polynomial 69,[168, 66, 6, 92, 121],⟨areaIndex (0,1,9),true,(106481/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[169, 10, 42, 92, 122],⟨areaIndex (1,2,5),true,(32993/250000)⟩⟩, .regular ⟨.polynomial 8,[170, 80, 166, 155, 114],⟨areaIndex (0,2,9),true,(94423/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[44, 81, 0, 12, 124],⟨areaIndex (2,5,9),true,(62663/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 149, 157, 14, 54],⟨areaIndex (1,2,3),true,(40357/250000)⟩⟩,
   .regular ⟨.polynomial 72,[3, 83, 158, 14, 55],⟨areaIndex (1,2,4),true,(160527/1000000)⟩⟩, .regular ⟨.polynomial 73,[1, 14, 17, 151, 46],⟨areaIndex (1,3,9),true,(99439/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(99439/500000)⟩, ⟨areaIndex (1,2,4),true,(160527/1000000)⟩, ⟨areaIndex (1,2,3),true,(40357/250000)⟩,
   ⟨areaIndex (2,5,9),true,(62663/500000)⟩, ⟨areaIndex (0,2,9),true,(94423/1000000)⟩, ⟨areaIndex (1,2,5),true,(32993/250000)⟩,
   ⟨areaIndex (0,1,9),true,(106481/1000000)⟩, ⟨areaIndex (4,5,7),true,(150341/500000)⟩, ⟨areaIndex (1,5,8),true,(165453/500000)⟩,
   ⟨areaIndex (0,4,5),true,(502193/1000000)⟩, ⟨areaIndex (0,3,4),true,(315117/1000000)⟩, ⟨areaIndex (0,2,8),true,(468147/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 74,[48, 15, 169, 3, 47],⟨areaIndex (0,5,9),true,(117371/250000)⟩⟩, .regular ⟨.polynomial 15,[170, 52, 0, 143, 110],⟨areaIndex (0,5,8),true,(19369/62500)⟩⟩,
   .regular ⟨.polynomial 75,[7, 16, 159, 5, 114],⟨areaIndex (1,5,9),true,(204827/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 138, 0, 58, 112],⟨areaIndex (1,5,7),true,(38419/250000)⟩⟩,
   .regular ⟨.polynomial 17,[150, 55, 146, 18, 113],⟨areaIndex (4,5,8),true,(29111/250000)⟩⟩, .regular ⟨.polynomial 76,[13, 142, 160, 0, 31],⟨areaIndex (1,4,8),true,(184131/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[10, 21, 5, 158, 128],⟨areaIndex (2,5,9),true,(141233/1000000)⟩⟩, .regular ⟨.polynomial 21,[159, 21, 0, 151, 116],⟨areaIndex (2,4,9),true,(98579/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 173, 163, 179, 27, 174, 37],⟨areaIndex (0,1,4),true,(228987/500000)⟩⟩, .regular ⟨.polynomial 78,[27, 174, 151, 0, 17, 19, 130],⟨areaIndex (1,3,8),true,(34127/125000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 175, 165, 19, 18, 176, 142],⟨areaIndex (5,7,8),true,(109827/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 176, 153, 182, 67, 21, 132],⟨areaIndex (2,3,8),true,(298237/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(298237/1000000)⟩, ⟨areaIndex (5,7,8),true,(109827/1000000)⟩, ⟨areaIndex (1,3,8),true,(34127/125000)⟩,
   ⟨areaIndex (0,1,4),true,(228987/500000)⟩, ⟨areaIndex (2,4,9),true,(98579/1000000)⟩, ⟨areaIndex (2,5,9),true,(141233/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(184131/1000000)⟩, ⟨areaIndex (4,5,8),true,(29111/250000)⟩, ⟨areaIndex (1,5,7),true,(38419/250000)⟩,
   ⟨areaIndex (1,5,9),true,(204827/1000000)⟩, ⟨areaIndex (0,5,8),true,(19369/62500)⟩, ⟨areaIndex (0,5,9),true,(117371/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[29, 177, 154, 183, 68, 22, 37],⟨areaIndex (0,4,5),true,(506147/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 184, 6, 23, 165, 0, 60],⟨areaIndex (0,4,9),true,(648019/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[149, 185, 51, 1, 7, 180, 134],⟨areaIndex (2,5,7),true,(144899/1000000)⟩⟩, .regular ⟨.polynomial 25,[157, 1, 66, 25, 30, 180, 136],⟨areaIndex (3,8,9),true,(141657/500000)⟩⟩,
   .regular ⟨.polynomial 26,[33, 180, 158, 37, 72, 184, 41],⟨areaIndex (0,5,7),true,(264877/1000000)⟩⟩, .regular ⟨.polynomial 27,[32, 38, 10, 185, 169, 0, 64],⟨areaIndex (0,7,9),true,(258813/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[160, 0, 69, 186, 33, 182, 42],⟨areaIndex (0,5,7),true,(285127/1000000)⟩⟩, .regular ⟨.polynomial 81,[49, 63, 35, 174, 4, 13, 26],⟨areaIndex (1,2,8),false,(58717/125000)⟩⟩,
   .regular ⟨.polynomial 82,[37, 26, 189, 180, 68, 20, 149],⟨areaIndex (1,5,9),true,(260071/1000000)⟩⟩, .regular ⟨.polynomial 83,[178, 173, 35, 23, 0, 175, 68],⟨areaIndex (1,4,9),true,(231339/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[177, 70, 186, 27, 34, 7, 65],⟨areaIndex (0,1,7),true,(55987/250000)⟩⟩, .regular ⟨.polynomial 85,[189, 79, 160, 71, 188, 8, 135],⟨areaIndex (0,7,8),true,(99187/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(99187/1000000)⟩, ⟨areaIndex (0,1,7),true,(55987/250000)⟩, ⟨areaIndex (1,4,9),true,(231339/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(260071/1000000)⟩, ⟨areaIndex (1,2,8),false,(58717/125000)⟩, ⟨areaIndex (0,5,7),true,(285127/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(258813/1000000)⟩, ⟨areaIndex (0,5,7),true,(264877/1000000)⟩, ⟨areaIndex (3,8,9),true,(141657/500000)⟩,
   ⟨areaIndex (2,5,7),true,(144899/1000000)⟩, ⟨areaIndex (0,4,9),true,(648019/1000000)⟩, ⟨areaIndex (0,4,5),true,(506147/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 86,[161, 29, 179, 40, 18, 9, 67],⟨areaIndex (1,4,7),true,(111203/500000)⟩⟩, .regular ⟨.polynomial 87,[2, 167, 180, 194, 1, 43, 53],⟨areaIndex (0,1,8),true,(350473/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[1, 168, 163, 44, 181, 172, 54],⟨areaIndex (1,4,8),true,(3339/15625)⟩⟩, .regular ⟨.polynomial 89,[202, 63, 187, 193, 31, 2, 57],⟨areaIndex (0,1,9),true,(127427/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[170, 64, 79, 73, 43, 165, 52],⟨areaIndex (4,5,7),true,(310259/1000000)⟩⟩, .regular ⟨.polynomial 91,[20, 164, 7, 10, 1, 0, 149],⟨areaIndex (1,5,7),true,(33651/200000)⟩⟩,
   .regular ⟨.polynomial 92,[32, 165, 182, 0, 190, 85, 63],⟨areaIndex (1,3,9),true,(51947/250000)⟩⟩, .regular ⟨.polynomial 34,[186, 30, 7, 10, 5, 166, 71],⟨areaIndex (0,1,7),true,(118559/500000)⟩⟩,
   .regular ⟨.polynomial 93,[98, 11, 187, 47, 22, 167, 72],⟨areaIndex (1,3,7),true,(6829/25000)⟩⟩, .regular ⟨.polynomial 35,[170, 12, 188, 47, 6, 168, 73],⟨areaIndex (1,4,7),true,(31953/125000)⟩⟩,
   .regular ⟨.polynomial 94,[209, 101, 194, 10, 38, 189, 63],⟨areaIndex (0,1,9),true,(155683/1000000)⟩⟩, .regular ⟨.polynomial 95,[36, 24, 51, 190, 40, 172, 151],⟨areaIndex (2,7,8),true,(107711/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107711/1000000)⟩, ⟨areaIndex (0,1,9),true,(155683/1000000)⟩, ⟨areaIndex (1,4,7),true,(31953/125000)⟩,
   ⟨areaIndex (1,3,7),true,(6829/25000)⟩, ⟨areaIndex (0,1,7),true,(118559/500000)⟩, ⟨areaIndex (1,3,9),true,(51947/250000)⟩,
   ⟨areaIndex (1,5,7),true,(33651/200000)⟩, ⟨areaIndex (4,5,7),true,(310259/1000000)⟩, ⟨areaIndex (0,1,9),true,(127427/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(3339/15625)⟩, ⟨areaIndex (0,1,8),true,(350473/1000000)⟩, ⟨areaIndex (1,4,7),true,(111203/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[50, 191, 15, 173, 14, 25, 152],⟨areaIndex (7,8,9),true,(131071/1000000)⟩⟩, .regular ⟨.polynomial 38,[183, 0, 52, 174, 181, 26, 145],⟨areaIndex (3,7,8),true,(52653/500000)⟩⟩,
   .regular ⟨.polynomial 96,[86, 1, 36, 75, 49, 173, 81],⟨areaIndex (0,7,9),true,(291211/1000000)⟩⟩, .regular ⟨.polynomial 40,[208, 2, 181, 0, 99, 174, 93],⟨areaIndex (0,5,8),true,(340427/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[8, 21, 78],⟨areaIndex (0,1,5),true,(76439/500000)⟩⟩, .regular ⟨.polynomial 98,[169, 51, 156],⟨areaIndex (0,2,3),false,(43623/50000)⟩⟩,
   .regular ⟨.polynomial 99,[63, 18, 6],⟨areaIndex (0,2,8),true,(482407/1000000)⟩⟩, .regular ⟨.polynomial 100,[103, 3, 185],⟨areaIndex (0,3,5),true,(359089/500000)⟩⟩,
   .regular ⟨.polynomial 44,[212, 20, 6],⟨areaIndex (0,3,8),true,(297493/1000000)⟩⟩, .regular ⟨.polynomial 45,[210, 5, 40],⟨areaIndex (0,4,5),true,(549871/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[13, 16, 101],⟨areaIndex (1,3,5),true,(363083/500000)⟩⟩, .regular ⟨.polynomial 46,[17, 202, 36],⟨areaIndex (1,5,8),true,(185541/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(185541/500000)⟩, ⟨areaIndex (1,3,5),true,(363083/500000)⟩, ⟨areaIndex (0,4,5),true,(549871/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(297493/1000000)⟩, ⟨areaIndex (0,3,5),true,(359089/500000)⟩, ⟨areaIndex (0,2,8),true,(482407/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(43623/50000)⟩, ⟨areaIndex (0,1,5),true,(76439/500000)⟩, ⟨areaIndex (0,5,8),true,(340427/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(291211/1000000)⟩, ⟨areaIndex (3,7,8),true,(52653/500000)⟩, ⟨areaIndex (7,8,9),true,(131071/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 102,[36, 104, 190],⟨areaIndex (2,3,5),true,(178157/250000)⟩⟩, .regular ⟨.polynomial 49,[191, 11, 38],⟨areaIndex (3,5,7),true,(308133/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 159, 185],⟨areaIndex (3,7,9),false,(200583/500000)⟩⟩, .regular ⟨.polynomial 52,[46, 188, 40],⟨areaIndex (4,5,7),true,(319271/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[41, 187, 15],⟨areaIndex (5,8,9),true,(166949/500000)⟩⟩, .regular ⟨.polynomial 55,[55],⟨areaIndex (1,2,5),true,(40357/250000)⟩⟩,
   .regular ⟨.polynomial 56,[8],⟨areaIndex (0,2,5),true,(549871/1000000)⟩⟩, .regular ⟨.polynomial 57,[6],⟨areaIndex (3,4,5),false,(71843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[179, 6, 37, 224, 21, 25, 35],⟨areaIndex (1,7,9),true,(183593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[180, 199, 17, 12, 180],⟨areaIndex (0,5,8),false,(122411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[181, 200, 18, 13, 17, 176],⟨areaIndex (1,5,8),false,(106941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[182, 201, 19, 14, 4, 106],⟨areaIndex (2,5,8),false,(446487/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(446487/1000000)⟩, ⟨areaIndex (1,5,8),false,(106941/200000)⟩, ⟨areaIndex (0,5,8),false,(122411/250000)⟩,
   ⟨areaIndex (1,7,9),true,(183593/1000000)⟩, ⟨areaIndex (3,4,5),false,(71843/250000)⟩, ⟨areaIndex (0,2,5),true,(549871/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(40357/250000)⟩, ⟨areaIndex (5,8,9),true,(166949/500000)⟩, ⟨areaIndex (4,5,7),true,(319271/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(200583/500000)⟩, ⟨areaIndex (3,5,7),true,(308133/1000000)⟩, ⟨areaIndex (2,3,5),true,(178157/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[183, 202, 20, 15, 64, 212, 53],⟨areaIndex (2,8,9),true,(109453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[184, 203, 21, 16, 60, 170],⟨areaIndex (5,8,9),false,(396733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, true⟩,[185, 204, 22, 17, 23, 11, 197],⟨areaIndex (7,8,9),false,(80487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[179, 11, 33, 29, 65, 217, 14],⟨areaIndex (2,3,7),true,(153147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[180, 12, 34, 30, 224, 56, 57],⟨areaIndex (2,7,9),true,(2161/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[6, 54, 220, 35, 196, 7],⟨areaIndex (0,5,7),false,(209787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[7, 55, 221, 36, 35, 81, 50],⟨areaIndex (3,7,9),true,(319763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[176, 202, 0, 17, 69, 13, 227],⟨areaIndex (1,2,7),true,(32051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,4, true⟩,[177, 203, 1, 18, 227, 184, 46],⟨areaIndex (1,4,7),false,(167543/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,5, true⟩,[178, 204, 2, 19, 22, 48],⟨areaIndex (1,5,7),true,(92029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,4, true⟩,[179, 205, 3, 20, 224, 182, 62],⟨areaIndex (2,4,7),false,(389219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,8, true⟩,[180, 206, 4, 21, 59, 11, 10],⟨areaIndex (2,7,8),false,(29329/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(29329/200000)⟩, ⟨areaIndex (2,4,7),false,(389219/1000000)⟩, ⟨areaIndex (1,5,7),true,(92029/500000)⟩,
   ⟨areaIndex (1,4,7),false,(167543/500000)⟩, ⟨areaIndex (1,2,7),true,(32051/250000)⟩, ⟨areaIndex (3,7,9),true,(319763/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(209787/500000)⟩, ⟨areaIndex (2,7,9),true,(2161/20000)⟩, ⟨areaIndex (2,3,7),true,(153147/500000)⟩,
   ⟨areaIndex (7,8,9),false,(80487/500000)⟩, ⟨areaIndex (5,8,9),false,(396733/1000000)⟩, ⟨areaIndex (2,8,9),true,(109453/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[181, 207, 5, 22, 16, 180],⟨areaIndex (4,5,7),false,(88633/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[182, 20, 57, 215, 29, 72],⟨areaIndex (0,5,8),true,(35331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, true⟩,[183, 21, 58, 216, 242, 8, 35],⟨areaIndex (0,7,8),false,(123861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[184, 22, 59, 217, 184],⟨areaIndex (3,8,9),false,(375401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[185, 23, 60, 218, 222, 90],⟨areaIndex (4,5,8),true,(7557/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[4, 66, 214, 0, 236, 30, 44],⟨areaIndex (1,3,8),true,(75553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 67, 215, 1, 70, 71, 13],⟨areaIndex (2,8,9),true,(55057/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[6, 68, 216, 2, 6],⟨areaIndex (4,5,8),false,(120169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[18, 43, 215, 69, 25, 37, 84],⟨areaIndex (0,2,7),true,(335841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,8, true⟩,[19, 44, 216, 70, 223, 5],⟨areaIndex (3,7,8),false,(66327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,5, true⟩,[20, 45, 217, 71, 2, 190],⟨areaIndex (4,5,7),false,(10593/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,5,8, false⟩,[21, 46, 218, 72, 21],⟨areaIndex (5,7,8),false,(86331/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(86331/500000)⟩, ⟨areaIndex (4,5,7),false,(10593/25000)⟩, ⟨areaIndex (3,7,8),false,(66327/500000)⟩,
   ⟨areaIndex (0,2,7),true,(335841/1000000)⟩, ⟨areaIndex (4,5,8),false,(120169/500000)⟩, ⟨areaIndex (2,8,9),true,(55057/500000)⟩,
   ⟨areaIndex (1,3,8),true,(75553/250000)⟩, ⟨areaIndex (4,5,8),true,(7557/62500)⟩, ⟨areaIndex (3,8,9),false,(375401/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(123861/1000000)⟩, ⟨areaIndex (0,5,8),true,(35331/100000)⟩, ⟨areaIndex (4,5,7),false,(88633/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 0,[46, 47],⟨areaIndex (3,5,9),true,(743227/1000000)⟩⟩, .regular ⟨.polynomial 61,[222, 48],⟨areaIndex (4,5,9),true,(730921/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 62, 50],⟨areaIndex (0,2,8),true,(542739/1000000)⟩⟩, .regular ⟨.polynomial 2,[42, 13, 229],⟨areaIndex (0,3,5),true,(743803/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[10, 40, 230],⟨areaIndex (1,3,5),true,(383147/500000)⟩⟩, .regular ⟨.polynomial 104,[55, 19, 37],⟨areaIndex (1,4,5),true,(758953/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[26, 75, 40],⟨areaIndex (2,3,5),true,(379663/500000)⟩⟩, .regular ⟨.polynomial 106,[266, 0, 36, 93, 49],⟨areaIndex (1,2,5),true,(182681/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[267, 13, 5, 252, 72],⟨areaIndex (0,2,9),true,(64627/500000)⟩⟩, .regular ⟨.polynomial 108,[38, 245, 0, 2, 51],⟨areaIndex (2,5,9),true,(85553/500000)⟩⟩,
   .regular ⟨.polynomial 74,[39, 9, 6, 0, 141],⟨areaIndex (0,5,9),true,(295451/500000)⟩⟩, .regular ⟨.polynomial 109,[7, 230, 0, 45, 204],⟨areaIndex (0,5,7),true,(156581/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(156581/500000)⟩, ⟨areaIndex (0,5,9),true,(295451/500000)⟩, ⟨areaIndex (2,5,9),true,(85553/500000)⟩,
   ⟨areaIndex (0,2,9),true,(64627/500000)⟩, ⟨areaIndex (1,2,5),true,(182681/1000000)⟩, ⟨areaIndex (2,3,5),true,(379663/500000)⟩,
   ⟨areaIndex (1,4,5),true,(758953/1000000)⟩, ⟨areaIndex (1,3,5),true,(383147/500000)⟩, ⟨areaIndex (0,3,5),true,(743803/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(542739/1000000)⟩, ⟨areaIndex (4,5,9),true,(730921/1000000)⟩, ⟨areaIndex (3,5,9),true,(743227/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 75,[4, 10, 6, 2, 208],⟨areaIndex (1,5,9),true,(298767/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 232, 0, 47, 206],⟨areaIndex (1,5,7),true,(203571/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[17, 253, 74, 30, 26],⟨areaIndex (0,1,7),true,(299699/1000000)⟩⟩, .regular ⟨.polynomial 111,[0, 236, 265, 254, 30],⟨areaIndex (0,7,8),true,(108989/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[1, 237, 266, 255, 25],⟨areaIndex (1,4,7),true,(147427/500000)⟩⟩, .regular ⟨.polynomial 111,[26, 32, 267, 256, 238],⟨areaIndex (0,1,7),false,(353281/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[6, 257, 2, 4, 0],⟨areaIndex (5,7,8),true,(145241/1000000)⟩⟩, .regular ⟨.polynomial 113,[1, 40, 3, 46, 258],⟨areaIndex (0,7,9),false,(396339/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[23, 239, 8, 39, 0],⟨areaIndex (2,5,7),true,(82089/500000)⟩⟩, .regular ⟨.polynomial 115,[273, 242, 271, 67, 30],⟨areaIndex (3,4,7),true,(4653/31250)⟩⟩,
   .regular ⟨.polynomial 116,[274, 3, 6, 56, 24],⟨areaIndex (0,5,7),true,(354987/1000000)⟩⟩, .regular ⟨.polynomial 117,[273, 4, 0, 244, 32],⟨areaIndex (4,5,7),true,(46949/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(46949/125000)⟩, ⟨areaIndex (0,5,7),true,(354987/1000000)⟩, ⟨areaIndex (3,4,7),true,(4653/31250)⟩,
   ⟨areaIndex (2,5,7),true,(82089/500000)⟩, ⟨areaIndex (0,7,9),false,(396339/1000000)⟩, ⟨areaIndex (5,7,8),true,(145241/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(353281/1000000)⟩, ⟨areaIndex (1,4,7),true,(147427/500000)⟩, ⟨areaIndex (0,7,8),true,(108989/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(299699/1000000)⟩, ⟨areaIndex (1,5,7),true,(203571/1000000)⟩, ⟨areaIndex (1,5,9),true,(298767/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 118,[40, 0, 7, 3, 37],⟨areaIndex (1,5,7),true,(31011/125000)⟩⟩, .regular ⟨.polynomial 119,[8, 59, 0, 3, 26],⟨areaIndex (1,3,7),true,(301599/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[0, 247, 265, 4, 41],⟨areaIndex (3,7,8),true,(12503/100000)⟩⟩, .regular ⟨.polynomial 120,[42, 29, 266, 5, 248],⟨areaIndex (1,3,7),false,(329067/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[3, 1, 267, 62, 28],⟨areaIndex (1,3,7),true,(21601/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(21601/62500)⟩, ⟨areaIndex (1,3,7),false,(329067/1000000)⟩, ⟨areaIndex (3,7,8),true,(12503/100000)⟩,
   ⟨areaIndex (1,3,7),true,(301599/1000000)⟩, ⟨areaIndex (1,5,7),true,(31011/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,3,7)) (low := (21601/62500))
    (high := (329067/1000000)) hb19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmpmStage0
