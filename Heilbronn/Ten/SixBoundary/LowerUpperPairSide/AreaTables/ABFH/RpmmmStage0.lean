module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmmStage0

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
   Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,4,5),false,(72027/125000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,7,9),false,(300920283973/500000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩,
   ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (12801267/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72027/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (300920283973/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (164757799557/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (16124768847/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52973/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (52973/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,4,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 2 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 3 1 4 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 1 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 1 2 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 1 4 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (5,7,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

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

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,5,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 2 1 4 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 7 0 2 4 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 9 0 1 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,4,5,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (4,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 8 1 2 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,1,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,2,4,7)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,5,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 5 0 1 4 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,7,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 8 3 4 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 0 2 4 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,2,4) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,4,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (4,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 4 2 3 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 7 2 3 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 7 2 4 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 8 2 4 5 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 8 4 5 7 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 9 2 3 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 3 0 4 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 5 0 3 4 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 3 7 0 2 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 8 0 1 2 3

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 7 8 0 1 2 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,3,5,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,3,7,8)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,4,7,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,5,7,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,7,8,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,2,5,7)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,5,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def terms87 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87]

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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   clause87_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 29],⟨areaIndex (7,8,9),false,(30537/125000)⟩⟩, .regular ⟨.polynomial 1,[22, 53, 46],⟨areaIndex (0,1,7),false,(451757/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 55, 33],⟨areaIndex (0,5,8),false,(589909/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 34, 28],⟨areaIndex (4,8,9),false,(236073/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 35, 32],⟨areaIndex (5,8,9),false,(329073/500000)⟩⟩, .regular ⟨.polynomial 4,[68, 45, 62, 54, 18],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 46, 63, 55, 24],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 5,[69, 38, 60, 54, 22],⟨areaIndex (1,4,8),true,(116623/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 39, 61, 49, 23],⟨areaIndex (2,4,8),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 7,[66, 39, 64, 49, 13],⟨areaIndex (0,4,9),true,(575767/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 40, 0, 41, 25],⟨areaIndex (4,8,9),true,(152193/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 37, 57, 43, 11],⟨areaIndex (1,5,7),true,(67219/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(67219/500000)⟩, ⟨areaIndex (4,8,9),true,(152193/1000000)⟩, ⟨areaIndex (0,4,9),true,(575767/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(41591/250000)⟩, ⟨areaIndex (1,4,8),true,(116623/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (5,8,9),false,(329073/500000)⟩, ⟨areaIndex (4,8,9),false,(236073/500000)⟩,
   ⟨areaIndex (0,5,8),false,(589909/1000000)⟩, ⟨areaIndex (0,1,7),false,(451757/1000000)⟩, ⟨areaIndex (7,8,9),false,(30537/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[65, 37, 63, 43, 8],⟨areaIndex (0,5,8),true,(10991/100000)⟩⟩, .regular ⟨.polynomial 11,[62, 43, 59, 53, 21],⟨areaIndex (2,5,9),true,(12269/125000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 71, 53, 69, 0, 68, 28],⟨areaIndex (2,5,7),true,(113183/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 57, 45, 65, 61, 59, 21],⟨areaIndex (1,4,9),true,(80099/500000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 62, 61, 46, 8, 42, 11],⟨areaIndex (1,4,7),true,(69667/500000)⟩⟩, .regular ⟨.polynomial 15,[80, 46, 10, 69, 74, 62, 40],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 63, 64, 47, 2, 45, 27],⟨areaIndex (7,8,9),true,(108617/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 6, 50],⟨areaIndex (0,4,5),true,(29591/100000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 11, 51],⟨areaIndex (2,5,8),false,(622213/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 24, 51],⟨areaIndex (2,5,9),false,(493577/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 4, 49],⟨areaIndex (2,5,8),true,(305821/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 49, 4],⟨areaIndex (5,8,9),true,(294617/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(294617/1000000)⟩, ⟨areaIndex (2,5,8),true,(305821/1000000)⟩, ⟨areaIndex (2,5,9),false,(493577/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(622213/1000000)⟩, ⟨areaIndex (0,4,5),true,(29591/100000)⟩, ⟨areaIndex (7,8,9),true,(108617/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (1,4,7),true,(69667/500000)⟩, ⟨areaIndex (1,4,9),true,(80099/500000)⟩,
   ⟨areaIndex (2,5,7),true,(113183/1000000)⟩, ⟨areaIndex (2,5,9),true,(12269/125000)⟩, ⟨areaIndex (0,5,8),true,(10991/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[4],⟨areaIndex (0,2,5),true,(29591/100000)⟩⟩, .regular ⟨.polynomial 23,[63],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[47, 71, 78, 86, 48, 23],⟨areaIndex (0,5,7),false,(493569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[42, 58, 14, 80, 88, 36],⟨areaIndex (1,5,8),false,(6591/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[0, 55, 73, 16, 21, 69, 19],⟨areaIndex (2,4,7),true,(12671/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[1, 56, 74, 17, 13, 59, 18],⟨areaIndex (4,7,9),true,(57443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[34, 62, 15, 1, 72, 66, 63],⟨areaIndex (3,7,9),true,(67887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[35, 62, 8, 22, 6, 11],⟨areaIndex (0,5,8),true,(33467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[36, 63, 9, 23, 18, 32],⟨areaIndex (5,8,9),false,(3659/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 60, 15, 18, 96, 94, 92],⟨areaIndex (0,1,7),true,(63417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[34, 60, 4, 66, 91, 9, 28],⟨areaIndex (0,2,7),true,(107633/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[35, 61, 5, 67, 35],⟨areaIndex (4,5,7),false,(260687/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(260687/500000)⟩, ⟨areaIndex (0,2,7),true,(107633/500000)⟩, ⟨areaIndex (0,1,7),true,(63417/500000)⟩,
   ⟨areaIndex (5,8,9),false,(3659/6250)⟩, ⟨areaIndex (0,5,8),true,(33467/250000)⟩, ⟨areaIndex (3,7,9),true,(67887/500000)⟩,
   ⟨areaIndex (4,7,9),true,(57443/250000)⟩, ⟨areaIndex (2,4,7),true,(12671/62500)⟩, ⟨areaIndex (1,5,8),false,(6591/10000)⟩,
   ⟨areaIndex (0,5,7),false,(493569/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(29591/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[36, 12, 25, 67, 40, 76],⟨areaIndex (2,4,8),false,(466527/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 66],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 0,[67, 19],⟨areaIndex (4,5,9),true,(708467/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 91, 84],⟨areaIndex (0,1,8),true,(156417/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 92, 22],⟨areaIndex (0,2,8),true,(12747/31250)⟩⟩, .regular ⟨.polynomial 2,[94, 9, 72],⟨areaIndex (0,4,5),true,(79967/250000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 11, 68],⟨areaIndex (3,5,9),true,(160887/500000)⟩⟩, .regular ⟨.polynomial 27,[106, 5, 18, 36, 63],⟨areaIndex (1,2,5),true,(110117/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 84, 38, 6, 64],⟨areaIndex (2,5,9),true,(6629/62500)⟩⟩, .regular ⟨.polynomial 29,[1, 87, 94, 88, 23],⟨areaIndex (1,2,3),true,(100597/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 86, 95, 8, 24],⟨areaIndex (1,2,4),true,(76273/500000)⟩⟩, .regular ⟨.polynomial 31,[91, 2, 89, 9, 21],⟨areaIndex (2,4,9),true,(53823/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(53823/500000)⟩, ⟨areaIndex (1,2,4),true,(76273/500000)⟩, ⟨areaIndex (1,2,3),true,(100597/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(6629/62500)⟩, ⟨areaIndex (1,2,5),true,(110117/1000000)⟩, ⟨areaIndex (3,5,9),true,(160887/500000)⟩,
   ⟨areaIndex (0,4,5),true,(79967/250000)⟩, ⟨areaIndex (0,2,8),true,(12747/31250)⟩, ⟨areaIndex (0,1,8),true,(156417/500000)⟩,
   ⟨areaIndex (4,5,9),true,(708467/1000000)⟩, ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (2,4,8),false,(466527/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 6,[105, 79, 101, 10, 63],⟨areaIndex (2,4,8),true,(83511/500000)⟩⟩, .regular ⟨.polynomial 32,[2, 10, 96, 1, 53],⟨areaIndex (1,4,9),true,(207333/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[97, 79, 33, 81, 14],⟨areaIndex (1,4,8),true,(29729/200000)⟩⟩, .regular ⟨.polynomial 34,[82, 21, 12, 80, 15],⟨areaIndex (4,8,9),true,(83679/500000)⟩⟩,
   .regular ⟨.polynomial 35,[27, 84, 10, 37, 56],⟨areaIndex (0,5,7),true,(26943/200000)⟩⟩, .regular ⟨.polynomial 36,[28, 14, 11, 8, 57],⟨areaIndex (0,5,9),true,(276287/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 85, 107, 31, 17],⟨areaIndex (0,5,8),true,(142277/1000000)⟩⟩, .regular ⟨.polynomial 38,[49, 16, 1, 7, 69],⟨areaIndex (2,5,9),true,(27431/250000)⟩⟩,
   .regular ⟨.polynomial 39,[103, 50, 17, 119, 6, 31, 76],⟨areaIndex (1,5,9),true,(6831/31250)⟩⟩, .regular ⟨.polynomial 13,[104, 99, 18, 11, 0, 101, 31],⟨areaIndex (1,4,9),true,(224269/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[115, 84, 10, 5, 52, 90, 72],⟨areaIndex (2,5,7),true,(119711/1000000)⟩⟩, .regular ⟨.polynomial 41,[104, 5, 111, 2, 19, 85, 26],⟨areaIndex (0,1,7),true,(128309/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128309/1000000)⟩, ⟨areaIndex (2,5,7),true,(119711/1000000)⟩, ⟨areaIndex (1,4,9),true,(224269/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(6831/31250)⟩, ⟨areaIndex (2,5,9),true,(27431/250000)⟩, ⟨areaIndex (0,5,8),true,(142277/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(276287/1000000)⟩, ⟨areaIndex (0,5,7),true,(26943/200000)⟩, ⟨areaIndex (4,8,9),true,(83679/500000)⟩,
   ⟨areaIndex (1,4,8),true,(29729/200000)⟩, ⟨areaIndex (1,4,9),true,(207333/1000000)⟩, ⟨areaIndex (2,4,8),true,(83511/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[89, 3, 105, 21, 9, 86, 27],⟨areaIndex (1,4,7),true,(534/3125)⟩⟩, .regular ⟨.polynomial 15,[124, 90, 14, 113, 118, 106, 84],⟨areaIndex (2,7,8),true,(104571/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 107, 5, 91, 4, 89, 71],⟨areaIndex (7,8,9),true,(7591/62500)⟩⟩, .regular ⟨.polynomial 42,[3, 115, 108],⟨areaIndex (0,1,8),true,(314309/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[117, 9, 95],⟨areaIndex (0,4,5),true,(328277/1000000)⟩⟩, .regular ⟨.polynomial 43,[74, 4, 97],⟨areaIndex (1,5,7),false,(431697/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[75, 15, 97],⟨areaIndex (1,5,8),false,(159983/250000)⟩⟩, .regular ⟨.polynomial 45,[1, 74, 93],⟨areaIndex (1,5,9),false,(470269/500000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 19, 99],⟨areaIndex (2,5,8),false,(124311/200000)⟩⟩, .regular ⟨.polynomial 19,[73, 72, 30],⟨areaIndex (2,5,9),false,(47911/100000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 8, 97],⟨areaIndex (2,5,8),true,(158641/500000)⟩⟩, .regular ⟨.polynomial 21,[98, 97, 8],⟨areaIndex (5,8,9),true,(4804/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(4804/15625)⟩, ⟨areaIndex (2,5,8),true,(158641/500000)⟩, ⟨areaIndex (2,5,9),false,(47911/100000)⟩,
   ⟨areaIndex (2,5,8),false,(124311/200000)⟩, ⟨areaIndex (1,5,9),false,(470269/500000)⟩, ⟨areaIndex (1,5,8),false,(159983/250000)⟩,
   ⟨areaIndex (1,5,7),false,(431697/1000000)⟩, ⟨areaIndex (0,4,5),true,(328277/1000000)⟩, ⟨areaIndex (0,1,8),true,(314309/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(7591/62500)⟩, ⟨areaIndex (2,7,8),true,(104571/1000000)⟩, ⟨areaIndex (1,4,7),true,(534/3125)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(328277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[82, 105, 61, 12, 122, 25, 17],⟨areaIndex (2,7,9),true,(3939/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[7, 101, 119, 62, 27, 36, 25],⟨areaIndex (2,4,7),true,(235073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[8, 102, 120, 63, 17, 36, 23],⟨areaIndex (4,7,9),true,(254267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[80, 108, 17, 1, 125, 84, 8],⟨areaIndex (1,7,9),false,(597593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[81, 109, 18, 2, 119, 113, 34],⟨areaIndex (3,7,9),true,(77001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[82, 109, 7, 29, 5, 13],⟨areaIndex (0,5,8),true,(76389/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 106, 17, 20, 142, 140, 15],⟨areaIndex (0,1,7),true,(135623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[44, 107, 109, 111, 95, 53],⟨areaIndex (0,5,8),false,(73393/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[45, 108, 110, 112, 42, 5],⟨areaIndex (4,8,9),true,(171727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[82, 108, 6, 114, 91, 24],⟨areaIndex (1,4,7),false,(418959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[83, 109, 7, 115, 130, 26],⟨areaIndex (1,5,7),true,(29741/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(29741/200000)⟩, ⟨areaIndex (1,4,7),false,(418959/1000000)⟩, ⟨areaIndex (4,8,9),true,(171727/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(73393/125000)⟩, ⟨areaIndex (0,1,7),true,(135623/1000000)⟩, ⟨areaIndex (0,5,8),true,(76389/500000)⟩,
   ⟨areaIndex (3,7,9),true,(77001/500000)⟩, ⟨areaIndex (1,7,9),false,(597593/1000000)⟩, ⟨areaIndex (4,7,9),true,(254267/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(235073/1000000)⟩, ⟨areaIndex (2,7,9),true,(3939/40000)⟩, ⟨areaIndex (0,2,5),true,(328277/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[84, 110, 8, 116, 84],⟨areaIndex (4,5,7),false,(496879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[85, 13, 3, 116, 85],⟨areaIndex (5,8,9),false,(579419/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 115],⟨areaIndex (2,4,5),true,(704421/1000000)⟩⟩, .regular ⟨.polynomial 0,[116, 24],⟨areaIndex (4,5,9),true,(360653/500000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 140, 133],⟨areaIndex (0,1,8),true,(321623/1000000)⟩⟩, .regular ⟨.polynomial 2,[142, 10, 120],⟨areaIndex (0,4,5),true,(169389/500000)⟩⟩,
   .regular ⟨.polynomial 26,[125, 12, 116],⟨areaIndex (3,5,9),true,(170001/500000)⟩⟩, .regular ⟨.polynomial 27,[154, 4, 18, 44, 111],⟨areaIndex (1,2,5),true,(26223/200000)⟩⟩,
   .regular ⟨.polynomial 4,[155, 44, 149, 141, 105],⟨areaIndex (0,2,9),true,(12011/125000)⟩⟩, .regular ⟨.polynomial 28,[20, 45, 0, 6, 113],⟨areaIndex (2,5,9),true,(116863/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 136, 143, 137, 24],⟨areaIndex (1,2,3),true,(107711/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 47, 144, 8, 25],⟨areaIndex (1,2,4),true,(166193/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(166193/1000000)⟩, ⟨areaIndex (1,2,3),true,(107711/1000000)⟩, ⟨areaIndex (2,5,9),true,(116863/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(12011/125000)⟩, ⟨areaIndex (1,2,5),true,(26223/200000)⟩, ⟨areaIndex (3,5,9),true,(170001/500000)⟩,
   ⟨areaIndex (0,4,5),true,(169389/500000)⟩, ⟨areaIndex (0,1,8),true,(321623/1000000)⟩, ⟨areaIndex (4,5,9),true,(360653/500000)⟩,
   ⟨areaIndex (2,4,5),true,(704421/1000000)⟩, ⟨areaIndex (5,8,9),false,(579419/1000000)⟩, ⟨areaIndex (4,5,7),false,(496879/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[140, 2, 138, 9, 70],⟨areaIndex (2,4,9),true,(13757/125000)⟩⟩, .regular ⟨.polynomial 33,[144, 126, 36, 128, 12],⟨areaIndex (1,4,8),true,(80939/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 127, 23, 129, 13],⟨areaIndex (2,4,8),true,(175843/1000000)⟩⟩, .regular ⟨.polynomial 34,[130, 23, 11, 128, 14],⟨areaIndex (4,8,9),true,(45649/250000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 12, 10, 6, 104],⟨areaIndex (0,5,9),true,(9797/31250)⟩⟩, .regular ⟨.polynomial 47,[11, 29, 0, 132, 101],⟨areaIndex (0,5,8),true,(157929/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 131, 147, 134, 19],⟨areaIndex (5,7,8),true,(94941/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 15, 2, 6, 117],⟨areaIndex (2,5,9),true,(117949/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[151, 11, 16, 167, 46, 31, 124],⟨areaIndex (1,5,9),true,(235247/1000000)⟩⟩, .regular ⟨.polynomial 12,[131, 162, 31, 15, 1, 159, 119],⟨areaIndex (2,5,7),true,(123699/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[153, 148, 18, 11, 1, 150, 80],⟨areaIndex (1,4,9),true,(29489/125000)⟩⟩, .regular ⟨.polynomial 41,[152, 6, 159, 2, 18, 133, 21],⟨areaIndex (0,1,7),true,(139699/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(139699/1000000)⟩, ⟨areaIndex (1,4,9),true,(29489/125000)⟩, ⟨areaIndex (2,5,7),true,(123699/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(235247/1000000)⟩, ⟨areaIndex (2,5,9),true,(117949/1000000)⟩, ⟨areaIndex (5,7,8),true,(94941/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(157929/1000000)⟩, ⟨areaIndex (0,5,9),true,(9797/31250)⟩, ⟨areaIndex (4,8,9),true,(45649/250000)⟩,
   ⟨areaIndex (2,4,8),true,(175843/1000000)⟩, ⟨areaIndex (1,4,8),true,(80939/500000)⟩, ⟨areaIndex (2,4,9),true,(13757/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[137, 3, 153, 20, 10, 134, 22],⟨areaIndex (1,4,7),true,(89757/500000)⟩⟩, .regular ⟨.polynomial 15,[172, 138, 13, 161, 166, 154, 132],⟨areaIndex (2,7,8),true,(106089/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 155, 5, 139, 3, 7, 119],⟨areaIndex (7,8,9),true,(25263/200000)⟩⟩, .regular ⟨.polynomial 42,[3, 163, 156],⟨areaIndex (0,1,8),true,(325699/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[165, 10, 143],⟨areaIndex (0,4,5),true,(343929/1000000)⟩⟩, .regular ⟨.polynomial 43,[122, 4, 145],⟨areaIndex (1,5,7),false,(423063/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[123, 16, 145],⟨areaIndex (1,5,8),false,(626699/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 38, 141],⟨areaIndex (1,5,9),false,(115957/125000)⟩⟩,
   .regular ⟨.polynomial 18,[120, 17, 147],⟨areaIndex (2,5,8),false,(306367/500000)⟩⟩, .regular ⟨.polynomial 19,[121, 120, 29],⟨areaIndex (2,5,9),false,(466271/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 8, 15],⟨areaIndex (2,5,8),true,(324729/1000000)⟩⟩, .regular ⟨.polynomial 49,[150, 148, 16],⟨areaIndex (4,5,7),true,(280941/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(280941/1000000)⟩, ⟨areaIndex (2,5,8),true,(324729/1000000)⟩, ⟨areaIndex (2,5,9),false,(466271/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(306367/500000)⟩, ⟨areaIndex (1,5,9),false,(115957/125000)⟩, ⟨areaIndex (1,5,8),false,(626699/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(423063/1000000)⟩, ⟨areaIndex (0,4,5),true,(343929/1000000)⟩, ⟨areaIndex (0,1,8),true,(325699/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25263/200000)⟩, ⟨areaIndex (2,7,8),true,(106089/1000000)⟩, ⟨areaIndex (1,4,7),true,(89757/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[17, 146, 9],⟨areaIndex (5,8,9),true,(19641/62500)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(343929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[131, 2, 38, 13, 171, 25, 18],⟨areaIndex (2,7,9),true,(100957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 20, 168, 39, 145, 42],⟨areaIndex (0,5,7),false,(244857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[9, 21, 169, 40, 28, 37, 25],⟨areaIndex (2,4,7),true,(248353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[10, 22, 170, 41, 18, 37, 25],⟨areaIndex (4,7,9),true,(54123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[130, 6, 20, 1, 175, 134, 10],⟨areaIndex (1,7,9),false,(29391/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[131, 7, 21, 2, 169, 163, 36],⟨areaIndex (3,7,9),true,(20323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[132, 159, 9, 29, 6, 15],⟨areaIndex (0,5,8),true,(20371/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 26, 19, 23, 192, 190, 17],⟨areaIndex (0,1,7),true,(139977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[45, 27, 159, 161, 145, 6],⟨areaIndex (0,5,8),false,(577117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[46, 28, 160, 162, 43, 5],⟨areaIndex (4,8,9),true,(23207/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(23207/125000)⟩, ⟨areaIndex (0,5,8),false,(577117/1000000)⟩, ⟨areaIndex (0,1,7),true,(139977/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(20371/125000)⟩, ⟨areaIndex (3,7,9),true,(20323/125000)⟩, ⟨areaIndex (1,7,9),false,(29391/50000)⟩,
   ⟨areaIndex (4,7,9),true,(54123/200000)⟩, ⟨areaIndex (2,4,7),true,(248353/1000000)⟩, ⟨areaIndex (0,5,7),false,(244857/500000)⟩,
   ⟨areaIndex (2,7,9),true,(100957/1000000)⟩, ⟨areaIndex (0,2,5),true,(343929/1000000)⟩, ⟨areaIndex (5,8,9),true,(19641/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[132, 158, 6, 12, 141, 25],⟨areaIndex (1,4,7),false,(412541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[133, 159, 7, 13, 180, 28],⟨areaIndex (1,5,7),true,(154751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[134, 160, 8, 14, 134],⟨areaIndex (4,5,7),false,(480531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[135, 14, 3, 166, 135],⟨areaIndex (5,8,9),false,(56549/100000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 165],⟨areaIndex (2,4,5),true,(705939/1000000)⟩⟩, .regular ⟨.polynomial 0,[166, 26],⟨areaIndex (4,5,9),true,(145233/200000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 190, 183],⟨areaIndex (0,1,8),true,(325977/1000000)⟩⟩, .regular ⟨.polynomial 2,[192, 10, 170],⟨areaIndex (0,4,5),true,(43621/125000)⟩⟩,
   .regular ⟨.polynomial 26,[175, 12, 166],⟨areaIndex (3,5,9),true,(43573/125000)⟩⟩, .regular ⟨.polynomial 27,[204, 4, 19, 45, 161],⟨areaIndex (1,2,5),true,(34827/250000)⟩⟩,
   .regular ⟨.polynomial 4,[205, 45, 199, 191, 155],⟨areaIndex (0,2,9),true,(96377/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 46, 0, 6, 163],⟨areaIndex (2,5,9),true,(120111/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(120111/1000000)⟩, ⟨areaIndex (0,2,9),true,(96377/1000000)⟩, ⟨areaIndex (1,2,5),true,(34827/250000)⟩,
   ⟨areaIndex (3,5,9),true,(43573/125000)⟩, ⟨areaIndex (0,4,5),true,(43621/125000)⟩, ⟨areaIndex (0,1,8),true,(325977/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(145233/200000)⟩, ⟨areaIndex (2,4,5),true,(705939/1000000)⟩, ⟨areaIndex (5,8,9),false,(56549/100000)⟩,
   ⟨areaIndex (4,5,7),false,(480531/1000000)⟩, ⟨areaIndex (1,5,7),true,(154751/1000000)⟩, ⟨areaIndex (1,4,7),false,(412541/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[2, 186, 193, 187, 26],⟨areaIndex (1,2,3),true,(112311/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 48, 194, 8, 27],⟨areaIndex (1,2,4),true,(43421/250000)⟩⟩,
   .regular ⟨.polynomial 31,[190, 2, 188, 9, 120],⟨areaIndex (2,4,9),true,(22157/200000)⟩⟩, .regular ⟨.polynomial 33,[194, 176, 38, 178, 12],⟨areaIndex (1,4,8),true,(5283/31250)⟩⟩,
   .regular ⟨.polynomial 46,[11, 177, 23, 179, 13],⟨areaIndex (2,4,8),true,(184689/1000000)⟩⟩, .regular ⟨.polynomial 34,[180, 23, 11, 178, 14],⟨areaIndex (4,8,9),true,(12057/62500)⟩⟩,
   .regular ⟨.polynomial 36,[28, 12, 10, 6, 154],⟨areaIndex (0,5,9),true,(330843/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 30, 0, 182, 151],⟨areaIndex (0,5,8),true,(166361/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 181, 197, 32, 19],⟨areaIndex (5,7,8),true,(49109/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 15, 2, 6, 167],⟨areaIndex (2,5,9),true,(3029/25000)⟩⟩,
   .regular ⟨.polynomial 39,[201, 11, 16, 217, 47, 32, 174],⟨areaIndex (1,5,9),true,(244511/1000000)⟩⟩, .regular ⟨.polynomial 12,[181, 212, 32, 15, 1, 209, 169],⟨areaIndex (2,5,7),true,(63081/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(63081/500000)⟩, ⟨areaIndex (1,5,9),true,(244511/1000000)⟩, ⟨areaIndex (2,5,9),true,(3029/25000)⟩,
   ⟨areaIndex (5,7,8),true,(49109/500000)⟩, ⟨areaIndex (0,5,8),true,(166361/1000000)⟩, ⟨areaIndex (0,5,9),true,(330843/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(12057/62500)⟩, ⟨areaIndex (2,4,8),true,(184689/1000000)⟩, ⟨areaIndex (1,4,8),true,(5283/31250)⟩,
   ⟨areaIndex (2,4,9),true,(22157/200000)⟩, ⟨areaIndex (1,2,4),true,(43421/250000)⟩, ⟨areaIndex (1,2,3),true,(112311/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[203, 198, 18, 11, 1, 200, 130],⟨areaIndex (1,4,9),true,(242793/1000000)⟩⟩, .regular ⟨.polynomial 41,[202, 6, 209, 2, 18, 183, 21],⟨areaIndex (0,1,7),true,(18529/125000)⟩⟩,
   .regular ⟨.polynomial 14,[187, 3, 203, 20, 10, 184, 22],⟨areaIndex (1,4,7),true,(187439/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 6, 22, 204, 17, 188, 168],⟨areaIndex (2,7,8),true,(108517/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 205, 5, 189, 3, 7, 169],⟨areaIndex (7,8,9),true,(129449/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 213, 206],⟨areaIndex (0,1,8),true,(41779/125000)⟩⟩,
   .regular ⟨.polynomial 17,[215, 10, 193],⟨areaIndex (0,4,5),true,(352361/1000000)⟩⟩, .regular ⟨.polynomial 43,[172, 4, 43],⟨areaIndex (1,5,7),false,(413197/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[173, 16, 195],⟨areaIndex (1,5,8),false,(619521/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 38, 191],⟨areaIndex (1,5,9),false,(908017/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[170, 169, 28],⟨areaIndex (2,5,9),false,(115353/250000)⟩⟩, .regular ⟨.polynomial 49,[198, 196, 14],⟨areaIndex (4,5,7),true,(142109/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(142109/500000)⟩, ⟨areaIndex (2,5,9),false,(115353/250000)⟩, ⟨areaIndex (1,5,9),false,(908017/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(619521/1000000)⟩, ⟨areaIndex (1,5,7),false,(413197/1000000)⟩, ⟨areaIndex (0,4,5),true,(352361/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(41779/125000)⟩, ⟨areaIndex (7,8,9),true,(129449/1000000)⟩, ⟨areaIndex (2,7,8),true,(108517/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(187439/1000000)⟩, ⟨areaIndex (0,1,7),true,(18529/125000)⟩, ⟨areaIndex (1,4,9),true,(242793/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[15, 194, 7],⟨areaIndex (5,8,9),true,(320667/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(352361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[179, 2, 36, 11, 219, 23, 16],⟨areaIndex (2,7,9),true,(102109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[6, 18, 216, 37, 193, 40],⟨areaIndex (0,5,7),false,(240647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[7, 19, 217, 38, 26, 35, 23],⟨areaIndex (2,4,7),true,(64083/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[8, 20, 218, 39, 16, 35, 23],⟨areaIndex (4,7,9),true,(280869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[178, 6, 18, 1, 223, 182, 8],⟨areaIndex (1,7,9),false,(573239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[179, 7, 19, 2, 217, 211, 34],⟨areaIndex (3,7,9),true,(83657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[41, 23, 205, 207, 191, 4],⟨areaIndex (0,5,8),false,(142181/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[42, 24, 206, 208, 39, 3],⟨areaIndex (4,8,9),true,(194897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[178, 204, 4, 10, 187, 21],⟨areaIndex (1,4,7),false,(202943/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[179, 205, 5, 11, 226, 24],⟨areaIndex (1,5,7),true,(158783/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(158783/1000000)⟩, ⟨areaIndex (1,4,7),false,(202943/500000)⟩, ⟨areaIndex (4,8,9),true,(194897/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(142181/250000)⟩, ⟨areaIndex (3,7,9),true,(83657/500000)⟩, ⟨areaIndex (1,7,9),false,(573239/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(280869/1000000)⟩, ⟨areaIndex (2,4,7),true,(64083/250000)⟩, ⟨areaIndex (0,5,7),false,(240647/500000)⟩,
   ⟨areaIndex (2,7,9),true,(102109/1000000)⟩, ⟨areaIndex (0,2,5),true,(352361/1000000)⟩, ⟨areaIndex (5,8,9),true,(320667/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[180, 206, 6, 12, 180],⟨areaIndex (4,5,7),false,(470277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[181, 12, 3, 212, 18, 30],⟨areaIndex (0,5,8),true,(170301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[182, 13, 4, 213, 182],⟨areaIndex (5,8,9),false,(556249/1000000)⟩⟩, .regular ⟨.polynomial 24,[23, 212],⟨areaIndex (2,4,5),true,(708367/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[213, 23],⟨areaIndex (4,5,9),true,(729299/1000000)⟩⟩, .regular ⟨.polynomial 2,[238, 3, 216],⟨areaIndex (0,4,5),true,(356301/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[221, 10, 212],⟨areaIndex (3,5,9),true,(176657/500000)⟩⟩, .regular ⟨.polynomial 27,[250, 3, 17, 41, 207],⟨areaIndex (1,2,5),true,(36037/250000)⟩⟩,
   .regular ⟨.polynomial 4,[251, 41, 245, 237, 201],⟨areaIndex (0,2,9),true,(6029/62500)⟩⟩, .regular ⟨.polynomial 28,[19, 42, 0, 5, 209],⟨areaIndex (2,5,9),true,(121791/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 232, 239, 233, 23],⟨areaIndex (1,2,3),true,(114469/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 44, 240, 7, 24],⟨areaIndex (1,2,4),true,(22173/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(22173/125000)⟩, ⟨areaIndex (1,2,3),true,(114469/1000000)⟩, ⟨areaIndex (2,5,9),true,(121791/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(6029/62500)⟩, ⟨areaIndex (1,2,5),true,(36037/250000)⟩, ⟨areaIndex (3,5,9),true,(176657/500000)⟩,
   ⟨areaIndex (0,4,5),true,(356301/1000000)⟩, ⟨areaIndex (4,5,9),true,(729299/1000000)⟩, ⟨areaIndex (2,4,5),true,(708367/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(556249/1000000)⟩, ⟨areaIndex (0,5,8),true,(170301/1000000)⟩, ⟨areaIndex (4,5,7),false,(470277/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[236, 2, 234, 8, 166],⟨areaIndex (2,4,9),true,(55687/500000)⟩⟩, .regular ⟨.polynomial 33,[240, 222, 34, 224, 12],⟨areaIndex (1,4,8),true,(174309/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 223, 21, 225, 13],⟨areaIndex (2,4,8),true,(95387/500000)⟩⟩, .regular ⟨.polynomial 34,[226, 21, 10, 224, 14],⟨areaIndex (4,8,9),true,(99883/500000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 11, 10, 6, 200],⟨areaIndex (0,5,9),true,(340719/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 28, 0, 228, 197],⟨areaIndex (0,5,8),true,(34577/200000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 227, 243, 30, 19],⟨areaIndex (5,7,8),true,(1586/15625)⟩⟩, .regular ⟨.polynomial 38,[10, 14, 2, 6, 213],⟨areaIndex (2,5,9),true,(123047/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[247, 11, 15, 263, 43, 30, 220],⟨areaIndex (1,5,9),true,(249917/1000000)⟩⟩, .regular ⟨.polynomial 12,[227, 258, 30, 15, 1, 255, 215],⟨areaIndex (2,5,7),true,(127669/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[249, 244, 17, 11, 1, 246, 176],⟨areaIndex (1,4,9),true,(15397/62500)⟩⟩, .regular ⟨.polynomial 41,[248, 6, 255, 2, 41, 229, 20],⟨areaIndex (0,1,7),true,(154629/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(154629/1000000)⟩, ⟨areaIndex (1,4,9),true,(15397/62500)⟩, ⟨areaIndex (2,5,7),true,(127669/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(249917/1000000)⟩, ⟨areaIndex (2,5,9),true,(123047/1000000)⟩, ⟨areaIndex (5,7,8),true,(1586/15625)⟩,
   ⟨areaIndex (0,5,8),true,(34577/200000)⟩, ⟨areaIndex (0,5,9),true,(340719/1000000)⟩, ⟨areaIndex (4,8,9),true,(99883/500000)⟩,
   ⟨areaIndex (2,4,8),true,(95387/500000)⟩, ⟨areaIndex (1,4,8),true,(174309/1000000)⟩, ⟨areaIndex (2,4,9),true,(55687/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[233, 3, 249, 19, 10, 230, 21],⟨areaIndex (1,4,7),true,(192859/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 6, 21, 250, 17, 234, 214],⟨areaIndex (2,7,8),true,(55179/500000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 251, 5, 235, 3, 7, 215],⟨areaIndex (7,8,9),true,(8229/62500)⟩⟩, .regular ⟨.polynomial 42,[3, 259, 252],⟨areaIndex (0,1,8),true,(340629/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[261, 10, 239],⟨areaIndex (0,4,5),true,(71777/200000)⟩⟩, .regular ⟨.polynomial 43,[218, 4, 41],⟨areaIndex (1,5,7),false,(809/2000)⟩⟩,
   .regular ⟨.polynomial 44,[219, 16, 241],⟨areaIndex (1,5,8),false,(153567/250000)⟩⟩, .regular ⟨.polynomial 45,[1, 36, 237],⟨areaIndex (1,5,9),false,(884739/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[216, 215, 27],⟨areaIndex (2,5,9),false,(229139/500000)⟩⟩, .regular ⟨.polynomial 49,[244, 242, 14],⟨areaIndex (4,5,7),true,(17969/62500)⟩⟩,
   .regular ⟨.polynomial 21,[15, 240, 7],⟨areaIndex (5,8,9),true,(40771/125000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(71777/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(71777/200000)⟩, ⟨areaIndex (5,8,9),true,(40771/125000)⟩, ⟨areaIndex (4,5,7),true,(17969/62500)⟩,
   ⟨areaIndex (2,5,9),false,(229139/500000)⟩, ⟨areaIndex (1,5,9),false,(884739/1000000)⟩, ⟨areaIndex (1,5,8),false,(153567/250000)⟩,
   ⟨areaIndex (1,5,7),false,(809/2000)⟩, ⟨areaIndex (0,4,5),true,(71777/200000)⟩, ⟨areaIndex (0,1,8),true,(340629/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(8229/62500)⟩, ⟨areaIndex (2,7,8),true,(55179/500000)⟩, ⟨areaIndex (1,4,7),true,(192859/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,2, true⟩,[225, 2, 36, 11, 229, 228],⟨areaIndex (1,2,7),false,(16339/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[226, 3, 37, 12, 266, 24, 17],⟨areaIndex (2,7,9),true,(51441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[7, 19, 263, 38, 240, 41],⟨areaIndex (0,5,7),false,(474429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[8, 20, 264, 39, 27, 35, 24],⟨areaIndex (2,4,7),true,(52247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[9, 21, 265, 40, 17, 35, 24],⟨areaIndex (4,7,9),true,(57527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[225, 7, 19, 1, 270, 229, 9],⟨areaIndex (1,7,9),false,(69631/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[226, 8, 20, 2, 264, 258, 35],⟨areaIndex (3,7,9),true,(85069/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[42, 24, 252, 254, 238, 4],⟨areaIndex (0,5,8),false,(562849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[43, 25, 253, 255, 39, 3],⟨areaIndex (4,8,9),true,(12569/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[225, 251, 4, 11, 234, 22],⟨areaIndex (1,4,7),false,(400297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[226, 252, 5, 12, 273, 25],⟨areaIndex (1,5,7),true,(20197/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[227, 253, 6, 13, 231, 34],⟨areaIndex (2,4,7),false,(446269/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(446269/1000000)⟩, ⟨areaIndex (1,5,7),true,(20197/125000)⟩, ⟨areaIndex (1,4,7),false,(400297/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(12569/62500)⟩, ⟨areaIndex (0,5,8),false,(562849/1000000)⟩, ⟨areaIndex (3,7,9),true,(85069/500000)⟩,
   ⟨areaIndex (1,7,9),false,(69631/125000)⟩, ⟨areaIndex (4,7,9),true,(57527/200000)⟩, ⟨areaIndex (2,4,7),true,(52247/200000)⟩,
   ⟨areaIndex (0,5,7),false,(474429/1000000)⟩, ⟨areaIndex (2,7,9),true,(51441/500000)⟩, ⟨areaIndex (1,2,7),false,(16339/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[228, 254, 7, 14, 228],⟨areaIndex (4,5,7),false,(463511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[229, 14, 4, 260, 20, 32],⟨areaIndex (0,5,8),true,(88103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[230, 15, 5, 261, 230],⟨areaIndex (5,8,9),false,(275021/500000)⟩⟩, .regular ⟨.polynomial 24,[25, 260],⟨areaIndex (2,4,5),true,(11097/15625)⟩⟩,
   .regular ⟨.polynomial 0,[261, 25],⟨areaIndex (4,5,9),true,(365757/500000)⟩⟩, .regular ⟨.polynomial 2,[286, 3, 264],⟨areaIndex (0,4,5),true,(181103/500000)⟩⟩,
   .regular ⟨.polynomial 26,[269, 11, 260],⟨areaIndex (3,5,9),true,(178069/500000)⟩⟩, .regular ⟨.polynomial 27,[298, 3, 19, 43, 255],⟨areaIndex (1,2,5),true,(147133/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[299, 43, 293, 285, 249],⟨areaIndex (0,2,9),true,(19307/200000)⟩⟩, .regular ⟨.polynomial 28,[21, 44, 0, 5, 257],⟨areaIndex (2,5,9),true,(123109/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 280, 287, 281, 25],⟨areaIndex (1,2,3),true,(57929/500000)⟩⟩, .regular ⟨.polynomial 30,[3, 46, 288, 7, 26],⟨areaIndex (1,2,4),true,(89941/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(89941/500000)⟩, ⟨areaIndex (1,2,3),true,(57929/500000)⟩, ⟨areaIndex (2,5,9),true,(123109/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(19307/200000)⟩, ⟨areaIndex (1,2,5),true,(147133/1000000)⟩, ⟨areaIndex (3,5,9),true,(178069/500000)⟩,
   ⟨areaIndex (0,4,5),true,(181103/500000)⟩, ⟨areaIndex (4,5,9),true,(365757/500000)⟩, ⟨areaIndex (2,4,5),true,(11097/15625)⟩,
   ⟨areaIndex (5,8,9),false,(275021/500000)⟩, ⟨areaIndex (0,5,8),true,(88103/500000)⟩, ⟨areaIndex (4,5,7),false,(463511/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[284, 2, 282, 8, 214],⟨areaIndex (2,4,9),true,(27957/250000)⟩⟩, .regular ⟨.polynomial 33,[288, 270, 36, 272, 12],⟨areaIndex (1,4,8),true,(177941/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 271, 22, 273, 13],⟨areaIndex (2,4,8),true,(6091/31250)⟩⟩, .regular ⟨.polynomial 34,[274, 22, 10, 272, 14],⟨areaIndex (4,8,9),true,(51121/250000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 11, 10, 6, 248],⟨areaIndex (0,5,9),true,(2787/8000)⟩⟩, .regular ⟨.polynomial 47,[11, 30, 0, 276, 245],⟨areaIndex (0,5,8),true,(44583/250000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 275, 291, 32, 20],⟨areaIndex (5,7,8),true,(104333/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 14, 2, 6, 261],⟨areaIndex (2,5,9),true,(124497/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[295, 11, 15, 311, 45, 32, 268],⟨areaIndex (1,5,9),true,(63363/250000)⟩⟩, .regular ⟨.polynomial 12,[275, 306, 31, 15, 1, 303, 263],⟨areaIndex (2,5,7),true,(64413/500000)⟩⟩,
   .regular ⟨.polynomial 13,[297, 292, 17, 11, 1, 294, 224],⟨areaIndex (1,4,9),true,(248693/1000000)⟩⟩, .regular ⟨.polynomial 41,[296, 6, 303, 2, 43, 277, 20],⟨areaIndex (0,1,7),true,(39837/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(39837/250000)⟩, ⟨areaIndex (1,4,9),true,(248693/1000000)⟩, ⟨areaIndex (2,5,7),true,(64413/500000)⟩,
   ⟨areaIndex (1,5,9),true,(63363/250000)⟩, ⟨areaIndex (2,5,9),true,(124497/1000000)⟩, ⟨areaIndex (5,7,8),true,(104333/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(44583/250000)⟩, ⟨areaIndex (0,5,9),true,(2787/8000)⟩, ⟨areaIndex (4,8,9),true,(51121/250000)⟩,
   ⟨areaIndex (2,4,8),true,(6091/31250)⟩, ⟨areaIndex (1,4,8),true,(177941/1000000)⟩, ⟨areaIndex (2,4,9),true,(27957/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[281, 3, 297, 19, 10, 278, 21],⟨areaIndex (1,4,7),true,(196621/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 6, 21, 298, 17, 282, 262],⟨areaIndex (2,7,8),true,(111731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 299, 5, 283, 3, 7, 263],⟨areaIndex (7,8,9),true,(133339/1000000)⟩⟩, .regular ⟨.polynomial 51,[3, 309, 2],⟨areaIndex (0,1,4),true,(448969/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[309, 10, 287],⟨areaIndex (0,4,5),true,(91083/250000)⟩⟩, .regular ⟨.polynomial 52,[40, 4, 29],⟨areaIndex (1,2,4),false,(48281/62500)⟩⟩,
   .regular ⟨.polynomial 43,[267, 5, 44],⟨areaIndex (1,5,7),false,(99363/250000)⟩⟩, .regular ⟨.polynomial 44,[268, 17, 290],⟨areaIndex (1,5,8),false,(152659/250000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 38, 286],⟨areaIndex (1,5,9),false,(1723/2000)⟩⟩, .regular ⟨.polynomial 19,[265, 264, 28],⟨areaIndex (2,5,9),false,(456063/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[293, 291, 15],⟨areaIndex (4,5,7),true,(290333/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 263, 289],⟨areaIndex (4,7,9),false,(460813/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(460813/1000000)⟩, ⟨areaIndex (4,5,7),true,(290333/1000000)⟩, ⟨areaIndex (2,5,9),false,(456063/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(1723/2000)⟩, ⟨areaIndex (1,5,8),false,(152659/250000)⟩, ⟨areaIndex (1,5,7),false,(99363/250000)⟩,
   ⟨areaIndex (1,2,4),false,(48281/62500)⟩, ⟨areaIndex (0,4,5),true,(91083/250000)⟩, ⟨areaIndex (0,1,4),true,(448969/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(133339/1000000)⟩, ⟨areaIndex (2,7,8),true,(111731/1000000)⟩, ⟨areaIndex (1,4,7),true,(196621/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[17, 290, 9],⟨areaIndex (5,8,9),true,(20667/62500)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(91083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[275, 3, 39, 13, 275],⟨areaIndex (1,5,7),false,(394623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[276, 4, 40, 14, 316, 26, 19],⟨areaIndex (2,7,9),true,(4139/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 21, 313, 41, 290, 44],⟨areaIndex (0,5,7),false,(234831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[9, 22, 314, 42, 29, 37, 26],⟨areaIndex (2,4,7),true,(264627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[10, 23, 315, 43, 19, 37, 26],⟨areaIndex (4,7,9),true,(18269/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[275, 8, 21, 1, 320, 279, 10],⟨areaIndex (1,7,9),false,(541641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[276, 9, 22, 2, 314, 308, 37],⟨areaIndex (3,7,9),true,(171987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[44, 26, 302, 304, 288, 4],⟨areaIndex (0,5,8),false,(558783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[45, 27, 303, 305, 283, 7],⟨areaIndex (1,5,8),false,(37937/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[46, 28, 304, 306, 42, 4],⟨areaIndex (4,8,9),true,(205421/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(205421/1000000)⟩, ⟨areaIndex (1,5,8),false,(37937/62500)⟩, ⟨areaIndex (0,5,8),false,(558783/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(171987/1000000)⟩, ⟨areaIndex (1,7,9),false,(541641/1000000)⟩, ⟨areaIndex (4,7,9),true,(18269/62500)⟩,
   ⟨areaIndex (2,4,7),true,(264627/1000000)⟩, ⟨areaIndex (0,5,7),false,(234831/500000)⟩, ⟨areaIndex (2,7,9),true,(4139/40000)⟩,
   ⟨areaIndex (1,5,7),false,(394623/1000000)⟩, ⟨areaIndex (0,2,5),true,(91083/250000)⟩, ⟨areaIndex (5,8,9),true,(20667/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[276, 302, 5, 13, 285, 25],⟨areaIndex (1,4,7),false,(6183/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[277, 303, 6, 14, 324, 28],⟨areaIndex (1,5,7),true,(163629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[278, 304, 7, 15, 282, 37],⟨areaIndex (2,4,7),false,(88557/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[279, 305, 8, 16, 279],⟨areaIndex (4,5,7),false,(229421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[280, 15, 4, 311, 23, 35],⟨areaIndex (0,5,8),true,(90549/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[281, 16, 5, 312, 281],⟨areaIndex (5,8,9),false,(21829/40000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 311],⟨areaIndex (2,4,5),true,(711581/1000000)⟩⟩, .regular ⟨.polynomial 0,[312, 28],⟨areaIndex (4,5,9),true,(733189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[337, 3, 315],⟨areaIndex (0,4,5),true,(183549/500000)⟩⟩, .regular ⟨.polynomial 26,[320, 12, 311],⟨areaIndex (3,5,9),true,(357987/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[349, 3, 20, 46, 306],⟨areaIndex (1,2,5),true,(149407/1000000)⟩⟩, .regular ⟨.polynomial 4,[350, 46, 344, 336, 29],⟨areaIndex (0,2,9),true,(24253/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(24253/250000)⟩, ⟨areaIndex (1,2,5),true,(149407/1000000)⟩, ⟨areaIndex (3,5,9),true,(357987/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(183549/500000)⟩, ⟨areaIndex (4,5,9),true,(733189/1000000)⟩, ⟨areaIndex (2,4,5),true,(711581/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(21829/40000)⟩, ⟨areaIndex (0,5,8),true,(90549/500000)⟩, ⟨areaIndex (4,5,7),false,(229421/500000)⟩,
   ⟨areaIndex (2,4,7),false,(88557/200000)⟩, ⟨areaIndex (1,5,7),true,(163629/1000000)⟩, ⟨areaIndex (1,4,7),false,(6183/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[22, 47, 0, 5, 308],⟨areaIndex (2,5,9),true,(3113/25000)⟩⟩, .regular ⟨.polynomial 29,[2, 331, 338, 332, 27],⟨areaIndex (1,2,3),true,(29221/250000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 49, 339, 7, 28],⟨areaIndex (1,2,4),true,(9087/50000)⟩⟩, .regular ⟨.polynomial 31,[335, 2, 333, 8, 265],⟨areaIndex (2,4,9),true,(112237/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[339, 321, 39, 323, 12],⟨areaIndex (1,4,8),true,(90257/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 322, 23, 324, 13],⟨areaIndex (2,4,8),true,(197861/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[325, 23, 10, 323, 14],⟨areaIndex (4,8,9),true,(207851/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 11, 10, 6, 299],⟨areaIndex (0,5,9),true,(177429/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 31, 0, 327, 296],⟨areaIndex (0,5,8),true,(36579/200000)⟩⟩, .regular ⟨.polynomial 54,[30, 18, 44, 47, 34],⟨areaIndex (1,2,7),false,(514593/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 327, 343, 35, 21],⟨areaIndex (5,7,8),true,(106689/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 15, 3, 7, 313],⟨areaIndex (2,5,9),true,(126067/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(126067/1000000)⟩, ⟨areaIndex (5,7,8),true,(106689/1000000)⟩, ⟨areaIndex (1,2,7),false,(514593/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(36579/200000)⟩, ⟨areaIndex (0,5,9),true,(177429/500000)⟩, ⟨areaIndex (4,8,9),true,(207851/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(197861/1000000)⟩, ⟨areaIndex (1,4,8),true,(90257/500000)⟩, ⟨areaIndex (2,4,9),true,(112237/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(9087/50000)⟩, ⟨areaIndex (1,2,3),true,(29221/250000)⟩, ⟨areaIndex (2,5,9),true,(3113/25000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[347, 12, 16, 363, 49, 34, 320],⟨areaIndex (1,5,9),true,(128247/500000)⟩⟩, .regular ⟨.polynomial 12,[327, 358, 33, 16, 1, 355, 315],⟨areaIndex (2,5,7),true,(129811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[349, 344, 18, 12, 1, 346, 276],⟨areaIndex (1,4,9),true,(125253/500000)⟩⟩, .regular ⟨.polynomial 55,[47, 1, 50, 37, 357, 16, 307],⟨areaIndex (0,1,7),true,(163129/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[333, 3, 349, 20, 11, 330, 22],⟨areaIndex (1,4,7),true,(199419/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 6, 22, 350, 18, 334, 314],⟨areaIndex (2,7,8),true,(56411/500000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 351, 5, 335, 3, 7, 315],⟨areaIndex (7,8,9),true,(421/3125)⟩⟩, .regular ⟨.polynomial 51,[3, 361, 2],⟨areaIndex (0,1,4),true,(113887/250000)⟩⟩,
   .regular ⟨.polynomial 17,[361, 11, 339],⟨areaIndex (0,4,5),true,(73779/200000)⟩⟩, .regular ⟨.polynomial 52,[11, 4, 30],⟨areaIndex (1,2,4),false,(757959/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[319, 5, 47],⟨areaIndex (1,5,7),false,(15673/40000)⟩⟩, .regular ⟨.polynomial 56,[6, 39, 47],⟨areaIndex (1,4,9),false,(160607/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(160607/200000)⟩, ⟨areaIndex (1,5,7),false,(15673/40000)⟩, ⟨areaIndex (1,2,4),false,(757959/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73779/200000)⟩, ⟨areaIndex (0,1,4),true,(113887/250000)⟩, ⟨areaIndex (7,8,9),true,(421/3125)⟩,
   ⟨areaIndex (2,7,8),true,(56411/500000)⟩, ⟨areaIndex (1,4,7),true,(199419/1000000)⟩, ⟨areaIndex (0,1,7),true,(163129/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(125253/500000)⟩, ⟨areaIndex (2,5,7),true,(129811/1000000)⟩, ⟨areaIndex (1,5,9),true,(128247/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[1, 40, 338],⟨areaIndex (1,5,9),false,(420233/500000)⟩⟩, .regular ⟨.polynomial 19,[317, 316, 29],⟨areaIndex (2,5,9),false,(113597/250000)⟩⟩,
   .regular ⟨.polynomial 49,[345, 343, 15],⟨areaIndex (4,5,7),true,(292689/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 315, 341],⟨areaIndex (4,7,9),false,(458457/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 342, 9],⟨areaIndex (5,8,9),true,(334409/1000000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(73779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[327, 3, 40, 13, 327],⟨areaIndex (1,5,7),false,(389469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[328, 4, 41, 14, 368, 27, 19],⟨areaIndex (2,7,9),true,(2081/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[45, 21, 365, 42, 342, 46],⟨areaIndex (0,5,7),false,(93241/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[46, 22, 366, 43, 30, 38, 27],⟨areaIndex (2,4,7),true,(53453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[47, 23, 367, 44, 19, 38, 27],⟨areaIndex (4,7,9),true,(295837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[327, 8, 21, 1, 372, 11, 10],⟨areaIndex (1,7,9),false,(262519/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(262519/500000)⟩, ⟨areaIndex (4,7,9),true,(295837/1000000)⟩, ⟨areaIndex (2,4,7),true,(53453/200000)⟩,
   ⟨areaIndex (0,5,7),false,(93241/200000)⟩, ⟨areaIndex (2,7,9),true,(2081/20000)⟩, ⟨areaIndex (1,5,7),false,(389469/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(73779/200000)⟩, ⟨areaIndex (5,8,9),true,(334409/1000000)⟩, ⟨areaIndex (4,7,9),false,(458457/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(292689/1000000)⟩, ⟨areaIndex (2,5,9),false,(113597/250000)⟩, ⟨areaIndex (1,5,9),false,(420233/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[328, 9, 22, 2, 366, 360, 38],⟨areaIndex (3,7,9),true,(34667/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[45, 26, 354, 356, 340, 4],⟨areaIndex (0,5,8),false,(555873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[46, 27, 355, 357, 335, 7],⟨areaIndex (1,5,8),false,(603153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[47, 28, 356, 358, 43, 4],⟨areaIndex (4,8,9),true,(208567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[328, 354, 5, 13, 337, 25],⟨areaIndex (1,4,7),false,(391929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[329, 355, 6, 14, 376, 28],⟨areaIndex (1,5,7),true,(10337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[330, 356, 7, 15, 334, 38],⟨areaIndex (2,4,7),false,(439871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[331, 357, 8, 16, 331],⟨areaIndex (4,5,7),false,(455309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[332, 15, 4, 363, 23, 36],⟨areaIndex (0,5,8),true,(11577/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[333, 16, 5, 364, 333],⟨areaIndex (5,8,9),false,(542579/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 363],⟨areaIndex (2,4,5),true,(22271/31250)⟩⟩, .regular ⟨.polynomial 0,[364, 28],⟨areaIndex (4,5,9),true,(73457/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(73457/100000)⟩, ⟨areaIndex (2,4,5),true,(22271/31250)⟩, ⟨areaIndex (5,8,9),false,(542579/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(11577/62500)⟩, ⟨areaIndex (4,5,7),false,(455309/1000000)⟩, ⟨areaIndex (2,4,7),false,(439871/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10337/62500)⟩, ⟨areaIndex (1,4,7),false,(391929/1000000)⟩, ⟨areaIndex (4,8,9),true,(208567/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(603153/1000000)⟩, ⟨areaIndex (0,5,8),false,(555873/1000000)⟩, ⟨areaIndex (3,7,9),true,(34667/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 2,[389, 3, 367],⟨areaIndex (0,4,5),true,(11601/31250)⟩⟩, .regular ⟨.polynomial 26,[372, 12, 363],⟨areaIndex (3,5,9),true,(71867/200000)⟩⟩,
   .regular ⟨.polynomial 27,[401, 3, 20, 47, 358],⟨areaIndex (1,2,5),true,(15123/100000)⟩⟩, .regular ⟨.polynomial 4,[402, 47, 396, 388, 29],⟨areaIndex (0,2,9),true,(98923/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 48, 0, 5, 360],⟨areaIndex (2,5,9),true,(25387/200000)⟩⟩, .regular ⟨.polynomial 29,[2, 383, 390, 384, 27],⟨areaIndex (1,2,3),true,(14711/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 50, 391, 7, 28],⟨areaIndex (1,2,4),true,(91609/500000)⟩⟩, .regular ⟨.polynomial 31,[387, 2, 385, 8, 317],⟨areaIndex (2,4,9),true,(56387/500000)⟩⟩,
   .regular ⟨.polynomial 33,[391, 373, 39, 375, 12],⟨areaIndex (1,4,8),true,(91243/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 374, 23, 376, 13],⟨areaIndex (2,4,8),true,(100079/500000)⟩⟩,
   .regular ⟨.polynomial 34,[377, 23, 10, 375, 14],⟨areaIndex (4,8,9),true,(210467/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 11, 10, 6, 351],⟨areaIndex (0,5,9),true,(5638/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(5638/15625)⟩, ⟨areaIndex (4,8,9),true,(210467/1000000)⟩, ⟨areaIndex (2,4,8),true,(100079/500000)⟩,
   ⟨areaIndex (1,4,8),true,(91243/500000)⟩, ⟨areaIndex (2,4,9),true,(56387/500000)⟩, ⟨areaIndex (1,2,4),true,(91609/500000)⟩,
   ⟨areaIndex (1,2,3),true,(14711/125000)⟩, ⟨areaIndex (2,5,9),true,(25387/200000)⟩, ⟨areaIndex (0,2,9),true,(98923/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(15123/100000)⟩, ⟨areaIndex (3,5,9),true,(71867/200000)⟩, ⟨areaIndex (0,4,5),true,(11601/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[11, 31, 0, 379, 348],⟨areaIndex (0,5,8),true,(2919/15625)⟩⟩, .regular ⟨.polynomial 54,[30, 18, 44, 47, 34],⟨areaIndex (1,2,7),false,(248437/500000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 379, 395, 35, 21],⟨areaIndex (5,7,8),true,(108697/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 15, 3, 7, 365],⟨areaIndex (2,5,9),true,(32199/250000)⟩⟩,
   .regular ⟨.polynomial 39,[399, 12, 16, 415, 49, 34, 372],⟨areaIndex (1,5,9),true,(26019/100000)⟩⟩, .regular ⟨.polynomial 12,[379, 410, 33, 16, 1, 407, 367],⟨areaIndex (2,5,7),true,(32707/250000)⟩⟩,
   .regular ⟨.polynomial 13,[401, 396, 18, 12, 1, 398, 328],⟨areaIndex (1,4,9),true,(63039/250000)⟩⟩, .regular ⟨.polynomial 55,[47, 1, 50, 37, 409, 16, 359],⟨areaIndex (0,1,7),true,(41751/250000)⟩⟩,
   .regular ⟨.polynomial 14,[385, 3, 401, 20, 11, 382, 22],⟨areaIndex (1,4,7),true,(25223/125000)⟩⟩, .regular ⟨.polynomial 50,[14, 6, 22, 402, 18, 386, 366],⟨areaIndex (2,7,8),true,(4549/40000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 403, 5, 387, 3, 7, 367],⟨areaIndex (7,8,9),true,(13603/100000)⟩⟩, .regular ⟨.polynomial 51,[3, 413, 2],⟨areaIndex (0,1,4),true,(115447/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(115447/250000)⟩, ⟨areaIndex (7,8,9),true,(13603/100000)⟩, ⟨areaIndex (2,7,8),true,(4549/40000)⟩,
   ⟨areaIndex (1,4,7),true,(25223/125000)⟩, ⟨areaIndex (0,1,7),true,(41751/250000)⟩, ⟨areaIndex (1,4,9),true,(63039/250000)⟩,
   ⟨areaIndex (2,5,7),true,(32707/250000)⟩, ⟨areaIndex (1,5,9),true,(26019/100000)⟩, ⟨areaIndex (2,5,9),true,(32199/250000)⟩,
   ⟨areaIndex (5,7,8),true,(108697/1000000)⟩, ⟨areaIndex (1,2,7),false,(248437/500000)⟩, ⟨areaIndex (0,5,8),true,(2919/15625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 17,[413, 11, 391],⟨areaIndex (0,4,5),true,(23301/62500)⟩⟩, .regular ⟨.polynomial 52,[11, 4, 30],⟨areaIndex (1,2,4),false,(734961/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[371, 5, 47],⟨areaIndex (1,5,7),false,(12097/31250)⟩⟩, .regular ⟨.polynomial 56,[6, 39, 47],⟨areaIndex (1,4,9),false,(781711/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 40, 390],⟨areaIndex (1,5,9),false,(409571/500000)⟩⟩, .regular ⟨.polynomial 19,[369, 368, 29],⟨areaIndex (2,5,9),false,(453007/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[397, 395, 15],⟨areaIndex (4,5,7),true,(294697/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 367, 393],⟨areaIndex (4,7,9),false,(456449/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 394, 9],⟨areaIndex (5,8,9),true,(337727/1000000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(23301/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[379, 3, 40, 13, 379],⟨areaIndex (1,5,7),false,(48137/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[380, 4, 41, 14, 420, 27, 19],⟨areaIndex (2,7,9),true,(104903/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(104903/1000000)⟩, ⟨areaIndex (1,5,7),false,(48137/125000)⟩, ⟨areaIndex (0,2,5),true,(23301/62500)⟩,
   ⟨areaIndex (5,8,9),true,(337727/1000000)⟩, ⟨areaIndex (4,7,9),false,(456449/1000000)⟩, ⟨areaIndex (4,5,7),true,(294697/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(453007/1000000)⟩, ⟨areaIndex (1,5,9),false,(409571/500000)⟩, ⟨areaIndex (1,4,9),false,(781711/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(12097/31250)⟩, ⟨areaIndex (1,2,4),false,(734961/1000000)⟩, ⟨areaIndex (0,4,5),true,(23301/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[45, 21, 417, 42, 394, 46],⟨areaIndex (0,5,7),false,(231773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[46, 22, 418, 43, 30, 38, 27],⟨areaIndex (2,4,7),true,(269499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[47, 23, 419, 44, 19, 38, 27],⟨areaIndex (4,7,9),true,(298791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[379, 8, 21, 1, 424, 11, 10],⟨areaIndex (1,7,9),false,(508673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[380, 9, 22, 2, 418, 412, 38],⟨areaIndex (3,7,9),true,(87209/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[45, 26, 406, 408, 392, 4],⟨areaIndex (0,5,8),false,(276811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[46, 27, 407, 409, 387, 7],⟨areaIndex (1,5,8),false,(6001/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[47, 28, 408, 410, 43, 4],⟨areaIndex (4,8,9),true,(211071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[380, 406, 5, 13, 389, 25],⟨areaIndex (1,4,7),false,(19433/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[381, 407, 6, 14, 428, 28],⟨areaIndex (1,5,7),true,(41823/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[382, 408, 7, 15, 386, 38],⟨areaIndex (2,4,7),false,(437319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[383, 409, 8, 16, 383],⟨areaIndex (4,5,7),false,(90471/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(90471/200000)⟩, ⟨areaIndex (2,4,7),false,(437319/1000000)⟩, ⟨areaIndex (1,5,7),true,(41823/250000)⟩,
   ⟨areaIndex (1,4,7),false,(19433/50000)⟩, ⟨areaIndex (4,8,9),true,(211071/1000000)⟩, ⟨areaIndex (1,5,8),false,(6001/10000)⟩,
   ⟨areaIndex (0,5,8),false,(276811/500000)⟩, ⟨areaIndex (3,7,9),true,(87209/500000)⟩, ⟨areaIndex (1,7,9),false,(508673/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(298791/1000000)⟩, ⟨areaIndex (2,4,7),true,(269499/1000000)⟩, ⟨areaIndex (0,5,7),false,(231773/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[384, 15, 4, 415, 23, 36],⟨areaIndex (0,5,8),true,(188909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[385, 16, 5, 416, 385],⟨areaIndex (5,8,9),false,(21603/40000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 415],⟨areaIndex (2,4,5),true,(28543/40000)⟩⟩, .regular ⟨.polynomial 0,[416, 28],⟨areaIndex (4,5,9),true,(18397/25000)⟩⟩,
   .regular ⟨.polynomial 2,[441, 3, 419],⟨areaIndex (0,4,5),true,(374909/1000000)⟩⟩, .regular ⟨.polynomial 26,[424, 12, 415],⟨areaIndex (3,5,9),true,(180209/500000)⟩⟩,
   .regular ⟨.polynomial 27,[453, 3, 20, 47, 410],⟨areaIndex (1,2,5),true,(152759/1000000)⟩⟩, .regular ⟨.polynomial 4,[454, 47, 448, 440, 29],⟨areaIndex (0,2,9),true,(102087/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 48, 0, 5, 412],⟨areaIndex (2,5,9),true,(32581/250000)⟩⟩, .regular ⟨.polynomial 29,[2, 435, 442, 436, 27],⟨areaIndex (1,2,3),true,(118361/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 50, 443, 7, 28],⟨areaIndex (1,2,4),true,(184521/1000000)⟩⟩, .regular ⟨.polynomial 31,[439, 2, 437, 8, 369],⟨areaIndex (2,4,9),true,(113447/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(113447/1000000)⟩, ⟨areaIndex (1,2,4),true,(184521/1000000)⟩, ⟨areaIndex (1,2,3),true,(118361/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(32581/250000)⟩, ⟨areaIndex (0,2,9),true,(102087/1000000)⟩, ⟨areaIndex (1,2,5),true,(152759/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(180209/500000)⟩, ⟨areaIndex (0,4,5),true,(374909/1000000)⟩, ⟨areaIndex (4,5,9),true,(18397/25000)⟩,
   ⟨areaIndex (2,4,5),true,(28543/40000)⟩, ⟨areaIndex (5,8,9),false,(21603/40000)⟩, ⟨areaIndex (0,5,8),true,(188909/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 33,[443, 425, 39, 427, 12],⟨areaIndex (1,4,8),true,(46041/250000)⟩⟩, .regular ⟨.polynomial 46,[10, 426, 23, 428, 13],⟨areaIndex (2,4,8),true,(20211/100000)⟩⟩,
   .regular ⟨.polynomial 34,[429, 23, 10, 427, 14],⟨areaIndex (4,8,9),true,(106359/500000)⟩⟩, .regular ⟨.polynomial 36,[29, 11, 10, 6, 403],⟨areaIndex (0,5,9),true,(11457/31250)⟩⟩,
   .regular ⟨.polynomial 47,[11, 31, 0, 431, 400],⟨areaIndex (0,5,8),true,(38077/200000)⟩⟩, .regular ⟨.polynomial 54,[30, 18, 44, 47, 34],⟨areaIndex (1,2,7),false,(15059/31250)⟩⟩,
   .regular ⟨.polynomial 48,[20, 431, 447, 35, 21],⟨areaIndex (5,7,8),true,(55273/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 15, 3, 7, 417],⟨areaIndex (2,5,9),true,(132611/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[451, 12, 16, 467, 49, 34, 424],⟨areaIndex (1,5,9),true,(264631/1000000)⟩⟩, .regular ⟨.polynomial 12,[431, 462, 33, 16, 1, 459, 419],⟨areaIndex (2,5,7),true,(132029/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[453, 448, 18, 12, 1, 450, 380],⟨areaIndex (1,4,9),true,(126893/500000)⟩⟩, .regular ⟨.polynomial 55,[47, 1, 50, 37, 461, 16, 411],⟨areaIndex (0,1,7),true,(10663/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(10663/62500)⟩, ⟨areaIndex (1,4,9),true,(126893/500000)⟩, ⟨areaIndex (2,5,7),true,(132029/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(264631/1000000)⟩, ⟨areaIndex (2,5,9),true,(132611/1000000)⟩, ⟨areaIndex (5,7,8),true,(55273/500000)⟩,
   ⟨areaIndex (1,2,7),false,(15059/31250)⟩, ⟨areaIndex (0,5,8),true,(38077/200000)⟩, ⟨areaIndex (0,5,9),true,(11457/31250)⟩,
   ⟨areaIndex (4,8,9),true,(106359/500000)⟩, ⟨areaIndex (2,4,8),true,(20211/100000)⟩, ⟨areaIndex (1,4,8),true,(46041/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 14,[437, 3, 453, 20, 11, 434, 22],⟨areaIndex (1,4,7),true,(203999/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 6, 22, 454, 18, 438, 418],⟨areaIndex (2,7,8),true,(11453/100000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 455, 5, 439, 3, 7, 419],⟨areaIndex (7,8,9),true,(13737/100000)⟩⟩, .regular ⟨.polynomial 57,[449, 0, 21, 440, 447, 8, 411],⟨areaIndex (3,7,8),true,(12161/125000)⟩⟩,
   .regular ⟨.polynomial 58,[469, 438, 23, 40, 42, 37, 416],⟨areaIndex (0,7,9),true,(244181/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 467, 4],⟨areaIndex (0,1,4),true,(467607/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[467, 13, 445],⟨areaIndex (0,4,5),true,(75277/200000)⟩⟩, .regular ⟨.polynomial 52,[13, 6, 32],⟨areaIndex (1,2,4),false,(89401/125000)⟩⟩,
   .regular ⟨.polynomial 43,[425, 7, 49],⟨areaIndex (1,5,7),false,(382881/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 41, 49],⟨areaIndex (1,4,9),false,(761123/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 42, 444],⟨areaIndex (1,5,9),false,(399277/500000)⟩⟩, .regular ⟨.polynomial 19,[423, 422, 31],⟨areaIndex (2,5,9),false,(451697/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(451697/1000000)⟩, ⟨areaIndex (1,5,9),false,(399277/500000)⟩, ⟨areaIndex (1,4,9),false,(761123/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(382881/1000000)⟩, ⟨areaIndex (1,2,4),false,(89401/125000)⟩, ⟨areaIndex (0,4,5),true,(75277/200000)⟩,
   ⟨areaIndex (0,1,4),true,(467607/1000000)⟩, ⟨areaIndex (0,7,9),true,(244181/1000000)⟩, ⟨areaIndex (3,7,8),true,(12161/125000)⟩,
   ⟨areaIndex (7,8,9),true,(13737/100000)⟩, ⟨areaIndex (2,7,8),true,(11453/100000)⟩, ⟨areaIndex (1,4,7),true,(203999/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[451, 449, 17],⟨areaIndex (4,5,7),true,(148273/500000)⟩⟩, .regular ⟨.polynomial 53,[0, 421, 447],⟨areaIndex (4,7,9),false,(2273/5000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 448, 11],⟨areaIndex (5,8,9),true,(85229/250000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(75277/200000)⟩⟩,
   .regular ⟨.polynomial 59,[37],⟨areaIndex (2,3,4),false,(11457/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[434, 4, 43, 16, 434],⟨areaIndex (1,5,7),false,(47629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[435, 5, 44, 17, 475, 30, 22],⟨areaIndex (2,7,9),true,(53023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[48, 24, 472, 45, 449, 49],⟨areaIndex (0,5,7),false,(115369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[49, 25, 473, 46, 33, 41, 30],⟨areaIndex (2,4,7),true,(135707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[50, 26, 474, 47, 22, 41, 30],⟨areaIndex (4,7,9),true,(301359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[434, 9, 24, 1, 479, 12, 11],⟨areaIndex (1,7,9),false,(493047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[435, 10, 25, 2, 473, 467, 41],⟨areaIndex (3,7,9),true,(17533/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(17533/100000)⟩, ⟨areaIndex (1,7,9),false,(493047/1000000)⟩, ⟨areaIndex (4,7,9),true,(301359/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(135707/500000)⟩, ⟨areaIndex (0,5,7),false,(115369/250000)⟩, ⟨areaIndex (2,7,9),true,(53023/500000)⟩,
   ⟨areaIndex (1,5,7),false,(47629/125000)⟩, ⟨areaIndex (2,3,4),false,(11457/40000)⟩, ⟨areaIndex (0,2,5),true,(75277/200000)⟩,
   ⟨areaIndex (5,8,9),true,(85229/250000)⟩, ⟨areaIndex (4,7,9),false,(2273/5000)⟩, ⟨areaIndex (4,5,7),true,(148273/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[48, 29, 461, 463, 447, 4],⟨areaIndex (0,5,8),false,(110349/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[49, 30, 462, 464, 442, 7],⟨areaIndex (1,5,8),false,(298713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[50, 31, 463, 465, 51, 28],⟨areaIndex (2,7,8),false,(115179/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[51, 32, 464, 466, 47, 5],⟨areaIndex (4,8,9),true,(106623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[436, 462, 6, 15, 493, 12, 44],⟨areaIndex (0,2,7),true,(132611/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[437, 463, 7, 16, 42, 46, 486],⟨areaIndex (1,2,7),true,(1944/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[438, 464, 8, 17, 447, 31],⟨areaIndex (1,4,7),false,(96401/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[439, 465, 9, 18, 486, 34],⟨areaIndex (1,5,7),true,(84711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,3, true⟩,[440, 466, 10, 19, 15, 414, 482],⟨areaIndex (2,3,7),false,(387167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[441, 467, 11, 20, 445, 45],⟨areaIndex (2,4,7),false,(86981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[442, 468, 12, 21, 442],⟨areaIndex (4,5,7),false,(449787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[443, 20, 7, 474, 28, 43],⟨areaIndex (0,5,8),true,(192397/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(192397/1000000)⟩, ⟨areaIndex (4,5,7),false,(449787/1000000)⟩, ⟨areaIndex (2,4,7),false,(86981/200000)⟩,
   ⟨areaIndex (2,3,7),false,(387167/1000000)⟩, ⟨areaIndex (1,5,7),true,(84711/500000)⟩, ⟨areaIndex (1,4,7),false,(96401/250000)⟩,
   ⟨areaIndex (1,2,7),true,(1944/15625)⟩, ⟨areaIndex (0,2,7),true,(132611/500000)⟩, ⟨areaIndex (4,8,9),true,(106623/500000)⟩,
   ⟨areaIndex (2,7,8),false,(115179/500000)⟩, ⟨areaIndex (1,5,8),false,(298713/500000)⟩, ⟨areaIndex (0,5,8),false,(110349/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[444, 21, 8, 475, 444],⟨areaIndex (5,8,9),false,(5379/10000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[0, 34, 471, 42, 483, 482, 481],⟨areaIndex (3,4,7),true,(140501/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[36, 475],⟨areaIndex (2,4,5),true,(35719/50000)⟩⟩, .regular ⟨.polynomial 0,[476, 36],⟨areaIndex (4,5,9),true,(36861/50000)⟩⟩,
   .regular ⟨.polynomial 60,[468, 502, 19],⟨areaIndex (0,2,7),false,(517163/1000000)⟩⟩, .regular ⟨.polynomial 61,[505, 503, 3],⟨areaIndex (0,3,4),true,(326501/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[503, 6, 481],⟨areaIndex (0,4,5),true,(378397/1000000)⟩⟩, .regular ⟨.polynomial 62,[505, 38, 21],⟨areaIndex (0,4,9),true,(31927/50000)⟩⟩,
   .regular ⟨.polynomial 62,[466, 506, 22],⟨areaIndex (0,7,9),false,(242889/500000)⟩⟩, .regular ⟨.polynomial 26,[488, 21, 479],⟨areaIndex (3,5,9),true,(36133/100000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 485, 483],⟨areaIndex (5,7,8),false,(263787/1000000)⟩⟩, .regular ⟨.polynomial 27,[518, 8, 31, 60, 475],⟨areaIndex (1,2,5),true,(77071/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(77071/500000)⟩, ⟨areaIndex (5,7,8),false,(263787/1000000)⟩, ⟨areaIndex (3,5,9),true,(36133/100000)⟩,
   ⟨areaIndex (0,7,9),false,(242889/500000)⟩, ⟨areaIndex (0,4,9),true,(31927/50000)⟩, ⟨areaIndex (0,4,5),true,(378397/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(326501/1000000)⟩, ⟨areaIndex (0,2,7),false,(517163/1000000)⟩, ⟨areaIndex (4,5,9),true,(36861/50000)⟩,
   ⟨areaIndex (2,4,5),true,(35719/50000)⟩, ⟨areaIndex (3,4,7),true,(140501/1000000)⟩, ⟨areaIndex (5,8,9),false,(5379/10000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 4,[519, 60, 513, 505, 40],⟨areaIndex (0,2,9),true,(52497/500000)⟩⟩, .regular ⟨.polynomial 28,[33, 61, 0, 10, 477],⟨areaIndex (2,5,9),true,(33379/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 500, 507, 501, 38],⟨areaIndex (1,2,3),true,(118989/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 63, 508, 12, 39],⟨areaIndex (1,2,4),true,(185797/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[504, 2, 502, 13, 434],⟨areaIndex (2,4,9),true,(4563/40000)⟩⟩, .regular ⟨.polynomial 64,[508, 497, 54, 499, 461],⟨areaIndex (1,3,4),true,(160337/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[509, 491, 53, 493, 19],⟨areaIndex (1,4,8),true,(92837/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 492, 34, 494, 20],⟨areaIndex (2,4,8),true,(203827/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[495, 34, 16, 493, 21],⟨areaIndex (4,8,9),true,(214741/1000000)⟩⟩, .regular ⟨.polynomial 35,[41, 44, 14, 59, 469],⟨areaIndex (0,5,7),true,(183279/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[42, 18, 15, 8, 470],⟨areaIndex (0,5,9),true,(372061/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 44, 0, 498, 467],⟨areaIndex (0,5,8),true,(193809/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(193809/1000000)⟩, ⟨areaIndex (0,5,9),true,(372061/1000000)⟩, ⟨areaIndex (0,5,7),true,(183279/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(214741/1000000)⟩, ⟨areaIndex (2,4,8),true,(203827/1000000)⟩, ⟨areaIndex (1,4,8),true,(92837/500000)⟩,
   ⟨areaIndex (1,3,4),true,(160337/1000000)⟩, ⟨areaIndex (2,4,9),true,(4563/40000)⟩, ⟨areaIndex (1,2,4),true,(185797/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(118989/1000000)⟩, ⟨areaIndex (2,5,9),true,(33379/250000)⟩, ⟨areaIndex (0,2,9),true,(52497/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 54,[42, 26, 59, 62, 47],⟨areaIndex (1,2,7),false,(93597/200000)⟩⟩, .regular ⟨.polynomial 48,[29, 498, 514, 48, 30],⟨areaIndex (5,7,8),true,(56191/500000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 506, 18, 512, 473],⟨areaIndex (0,3,9),true,(28247/125000)⟩⟩, .regular ⟨.polynomial 38,[14, 23, 4, 10, 485],⟨areaIndex (2,5,9),true,(17021/125000)⟩⟩,
   .regular ⟨.polynomial 38,[486, 52, 5, 11, 24],⟨areaIndex (0,2,9),false,(120423/250000)⟩⟩, .regular ⟨.polynomial 66,[522, 19, 68, 515, 53],⟨areaIndex (1,3,9),true,(128879/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[56, 54, 69, 13, 26],⟨areaIndex (1,2,9),false,(85079/200000)⟩⟩, .regular ⟨.polynomial 39,[522, 18, 27, 538, 68, 51, 495],⟨areaIndex (1,5,9),true,(134389/500000)⟩⟩,
   .regular ⟨.polynomial 67,[450, 490, 4, 26, 518, 25, 533],⟨areaIndex (3,5,9),false,(79961/100000)⟩⟩, .regular ⟨.polynomial 12,[503, 534, 50, 26, 5, 531, 491],⟨areaIndex (2,5,7),true,(2083/15625)⟩⟩,
   .regular ⟨.polynomial 68,[522, 38, 516, 40, 521, 69, 482],⟨areaIndex (1,3,7),true,(80099/500000)⟩⟩, .regular ⟨.polynomial 69,[31, 41, 7, 70, 18, 39, 483],⟨areaIndex (1,7,9),true,(6299/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6299/40000)⟩, ⟨areaIndex (1,3,7),true,(80099/500000)⟩, ⟨areaIndex (2,5,7),true,(2083/15625)⟩,
   ⟨areaIndex (3,5,9),false,(79961/100000)⟩, ⟨areaIndex (1,5,9),true,(134389/500000)⟩, ⟨areaIndex (1,2,9),false,(85079/200000)⟩,
   ⟨areaIndex (1,3,9),true,(128879/1000000)⟩, ⟨areaIndex (0,2,9),false,(120423/250000)⟩, ⟨areaIndex (2,5,9),true,(17021/125000)⟩,
   ⟨areaIndex (0,3,9),true,(28247/125000)⟩, ⟨areaIndex (5,7,8),true,(56191/500000)⟩, ⟨areaIndex (1,2,7),false,(93597/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 70,[38, 46, 33, 525, 2, 17, 59],⟨areaIndex (1,2,8),false,(28433/50000)⟩⟩, .regular ⟨.polynomial 71,[59, 47, 507, 18, 33, 526, 60],⟨areaIndex (1,8,9),false,(125283/200000)⟩⟩,
   .regular ⟨.polynomial 72,[456, 64, 526, 6, 520, 531, 35],⟨areaIndex (1,3,9),false,(6873/10000)⟩⟩, .regular ⟨.polynomial 73,[497, 457, 32, 525, 16, 527, 35],⟨areaIndex (0,2,3),false,(753273/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[66, 458, 531, 526, 8, 528, 36],⟨areaIndex (1,2,3),false,(122731/200000)⟩⟩, .regular ⟨.polynomial 13,[532, 527, 37, 26, 9, 529, 459],⟨areaIndex (1,4,9),true,(255329/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[72, 8, 77, 62, 540, 30, 490],⟨areaIndex (0,1,7),true,(43517/250000)⟩⟩, .regular ⟨.polynomial 74,[501, 461, 37, 15, 523, 63, 40],⟨areaIndex (0,3,9),false,(38853/50000)⟩⟩,
   .regular ⟨.polynomial 75,[502, 47, 27, 544, 31, 42, 545],⟨areaIndex (3,7,9),false,(227233/500000)⟩⟩, .regular ⟨.polynomial 14,[518, 13, 534, 41, 26, 515, 44],⟨areaIndex (1,4,7),true,(206033/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[553, 78, 31, 542, 548, 535, 55],⟨areaIndex (0,1,3),true,(220859/1000000)⟩⟩, .regular ⟨.polynomial 77,[554, 80, 540, 543, 34, 536, 56],⟨areaIndex (0,1,9),true,(4231/31250)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(4231/31250)⟩, ⟨areaIndex (0,1,3),true,(220859/1000000)⟩, ⟨areaIndex (1,4,7),true,(206033/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(227233/500000)⟩, ⟨areaIndex (0,3,9),false,(38853/50000)⟩, ⟨areaIndex (0,1,7),true,(43517/250000)⟩,
   ⟨areaIndex (1,4,9),true,(255329/1000000)⟩, ⟨areaIndex (1,2,3),false,(122731/200000)⟩, ⟨areaIndex (0,2,3),false,(753273/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(6873/10000)⟩, ⟨areaIndex (1,8,9),false,(125283/200000)⟩, ⟨areaIndex (1,2,8),false,(28433/50000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 50,[32, 22, 45, 537, 36, 521, 501],⟨areaIndex (2,7,8),true,(115307/1000000)⟩⟩, .regular ⟨.polynomial 16,[45, 538, 17, 522, 7, 23, 502],⟨areaIndex (7,8,9),true,(69337/500000)⟩⟩,
   .regular ⟨.polynomial 57,[532, 0, 40, 523, 530, 24, 494],⟨areaIndex (3,7,8),true,(49011/500000)⟩⟩, .regular ⟨.polynomial 58,[552, 521, 44, 68, 71, 65, 499],⟨areaIndex (0,7,9),true,(247393/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 550, 6],⟨areaIndex (0,1,4),true,(473101/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 549, 542],⟨areaIndex (0,1,8),true,(90017/250000)⟩⟩,
   .regular ⟨.polynomial 78,[496, 2, 67],⟨areaIndex (0,1,9),false,(697411/1000000)⟩⟩, .regular ⟨.polynomial 79,[62, 551, 6],⟨areaIndex (0,2,8),true,(473529/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[556, 34, 535],⟨areaIndex (0,3,5),true,(369279/1000000)⟩⟩, .regular ⟨.polynomial 81,[557, 553, 6],⟨areaIndex (0,3,8),true,(142011/500000)⟩⟩,
   .regular ⟨.polynomial 17,[555, 34, 533],⟨areaIndex (0,4,5),true,(379809/1000000)⟩⟩, .regular ⟨.polynomial 82,[557, 7, 73],⟨areaIndex (0,4,9),true,(80219/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(80219/125000)⟩, ⟨areaIndex (0,4,5),true,(379809/1000000)⟩, ⟨areaIndex (0,3,8),true,(142011/500000)⟩,
   ⟨areaIndex (0,3,5),true,(369279/1000000)⟩, ⟨areaIndex (0,2,8),true,(473529/1000000)⟩, ⟨areaIndex (0,1,9),false,(697411/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(90017/250000)⟩, ⟨areaIndex (0,1,4),true,(473101/1000000)⟩, ⟨areaIndex (0,7,9),true,(247393/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(49011/500000)⟩, ⟨areaIndex (7,8,9),true,(69337/500000)⟩, ⟨areaIndex (2,7,8),true,(115307/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 83,[76, 51, 530],⟨areaIndex (0,5,9),false,(427127/500000)⟩⟩, .regular ⟨.polynomial 84,[557, 9, 11],⟨areaIndex (0,8,9),true,(479067/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 16, 64],⟨areaIndex (1,2,4),false,(696857/1000000)⟩⟩, .regular ⟨.polynomial 85,[38, 81, 29],⟨areaIndex (1,2,5),false,(143141/200000)⟩⟩,
   .regular ⟨.polynomial 43,[517, 18, 87],⟨areaIndex (1,5,7),false,(189499/500000)⟩⟩, .regular ⟨.polynomial 56,[19, 78, 87],⟨areaIndex (1,4,9),false,(370807/500000)⟩⟩,
   .regular ⟨.polynomial 86,[70, 555, 40],⟨areaIndex (1,5,8),true,(93701/250000)⟩⟩, .regular ⟨.polynomial 45,[2, 80, 537],⟨areaIndex (1,5,9),false,(155809/200000)⟩⟩,
   .regular ⟨.polynomial 19,[516, 515, 64],⟨areaIndex (2,5,9),false,(450357/1000000)⟩⟩, .regular ⟨.polynomial 20,[35, 20, 43],⟨areaIndex (2,5,8),true,(361001/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[545, 543, 44],⟨areaIndex (4,5,7),true,(149191/500000)⟩⟩, .regular ⟨.polynomial 49,[72, 544, 45],⟨areaIndex (4,5,8),false,(48881/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(48881/200000)⟩, ⟨areaIndex (4,5,7),true,(149191/500000)⟩, ⟨areaIndex (2,5,8),true,(361001/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(450357/1000000)⟩, ⟨areaIndex (1,5,9),false,(155809/200000)⟩, ⟨areaIndex (1,5,8),true,(93701/250000)⟩,
   ⟨areaIndex (1,4,9),false,(370807/500000)⟩, ⟨areaIndex (1,5,7),false,(189499/500000)⟩, ⟨areaIndex (1,2,5),false,(143141/200000)⟩,
   ⟨areaIndex (1,2,4),false,(696857/1000000)⟩, ⟨areaIndex (0,8,9),true,(479067/1000000)⟩, ⟨areaIndex (0,5,9),false,(427127/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 53,[1, 516, 542],⟨areaIndex (4,7,9),false,(113191/250000)⟩⟩, .regular ⟨.polynomial 21,[47, 543, 23],⟨areaIndex (5,8,9),true,(43007/125000)⟩⟩,
   .regular ⟨.polynomial 87,[33],⟨areaIndex (0,1,2),false,(122731/200000)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (0,2,5),true,(379809/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[73],⟨areaIndex (2,3,4),false,(14281/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[535, 91, 25, 575, 538, 50],⟨areaIndex (0,3,7),false,(172743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[531, 7, 82, 32, 531],⟨areaIndex (1,5,7),false,(188581/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[532, 8, 83, 33, 64, 567, 566],⟨areaIndex (2,3,7),true,(9499/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[533, 9, 84, 34, 573, 63, 52],⟨areaIndex (2,7,9),true,(53569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[534, 556, 14, 62, 588, 545, 544],⟨areaIndex (0,2,8),false,(756511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[535, 557, 15, 63, 34, 540, 21],⟨areaIndex (0,8,9),false,(153511/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[93, 57, 572, 87, 549, 94],⟨areaIndex (0,5,7),false,(229863/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(229863/500000)⟩, ⟨areaIndex (0,8,9),false,(153511/200000)⟩, ⟨areaIndex (0,2,8),false,(756511/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(53569/500000)⟩, ⟨areaIndex (2,3,7),true,(9499/50000)⟩, ⟨areaIndex (1,5,7),false,(188581/500000)⟩,
   ⟨areaIndex (0,3,7),false,(172743/500000)⟩, ⟨areaIndex (2,3,4),false,(14281/50000)⟩, ⟨areaIndex (0,2,5),true,(379809/1000000)⟩,
   ⟨areaIndex (0,1,2),false,(122731/200000)⟩, ⟨areaIndex (5,8,9),true,(43007/125000)⟩, ⟨areaIndex (4,7,9),false,(113191/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,8, false⟩,[94, 58, 573, 88, 549, 60],⟨areaIndex (0,7,8),false,(6549/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[95, 59, 574, 89, 69, 82, 65],⟨areaIndex (2,4,7),true,(273193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[96, 60, 575, 90, 44, 82, 65],⟨areaIndex (4,7,9),true,(303709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[535, 16, 53, 1, 11, 28],⟨areaIndex (0,5,7),true,(92993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[536, 17, 54, 2, 581, 22, 20],⟨areaIndex (1,7,9),false,(478229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[537, 18, 55, 3, 537],⟨areaIndex (2,5,7),false,(155001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[538, 19, 56, 4, 13, 536],⟨areaIndex (3,4,7),false,(15629/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[539, 20, 57, 5, 509, 573],⟨areaIndex (3,5,7),false,(346349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[540, 21, 58, 6, 578, 572, 82],⟨areaIndex (3,7,9),true,(176153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[541, 568, 23, 73, 595, 554, 553],⟨areaIndex (0,3,8),false,(666023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, true⟩,[542, 569, 24, 74, 595, 553],⟨areaIndex (0,4,8),false,(151557/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[96, 69, 568, 570, 554, 11],⟨areaIndex (0,5,8),false,(550103/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(550103/1000000)⟩, ⟨areaIndex (0,4,8),false,(151557/500000)⟩, ⟨areaIndex (0,3,8),false,(666023/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(176153/1000000)⟩, ⟨areaIndex (3,5,7),false,(346349/1000000)⟩, ⟨areaIndex (3,4,7),false,(15629/40000)⟩,
   ⟨areaIndex (2,5,7),false,(155001/500000)⟩, ⟨areaIndex (1,7,9),false,(478229/1000000)⟩, ⟨areaIndex (0,5,7),true,(92993/500000)⟩,
   ⟨areaIndex (4,7,9),true,(303709/1000000)⟩, ⟨areaIndex (2,4,7),true,(273193/1000000)⟩, ⟨areaIndex (0,7,8),false,(6549/20000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[97, 70, 569, 571, 78, 588, 61],⟨areaIndex (1,3,8),true,(53683/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[98, 71, 570, 572, 588, 51],⟨areaIndex (1,4,8),true,(93047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[99, 72, 571, 573, 551, 19],⟨areaIndex (1,5,8),false,(148751/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[100, 73, 572, 574, 104, 103],⟨areaIndex (1,7,8),false,(47779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[101, 74, 573, 575, 58, 68, 64],⟨areaIndex (1,8,9),true,(204937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[102, 75, 574, 576, 589, 588, 21],⟨areaIndex (2,3,8),true,(49089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[103, 76, 575, 577, 99, 16],⟨areaIndex (2,4,8),true,(40839/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[104, 77, 576, 578, 551, 13],⟨areaIndex (2,5,8),false,(581117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[105, 78, 577, 579, 106, 70],⟨areaIndex (2,7,8),false,(45499/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[106, 79, 578, 580, 88, 77, 24],⟨areaIndex (2,8,9),true,(114873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, false⟩,[107, 80, 579, 581, 552, 585],⟨areaIndex (3,5,8),false,(63741/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, false⟩,[108, 81, 580, 582, 16, 15],⟨areaIndex (3,7,8),false,(150381/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(150381/500000)⟩, ⟨areaIndex (3,5,8),false,(63741/200000)⟩, ⟨areaIndex (2,8,9),true,(114873/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(45499/200000)⟩, ⟨areaIndex (2,5,8),false,(581117/1000000)⟩, ⟨areaIndex (2,4,8),true,(40839/200000)⟩,
   ⟨areaIndex (2,3,8),true,(49089/250000)⟩, ⟨areaIndex (1,8,9),true,(204937/1000000)⟩, ⟨areaIndex (1,7,8),false,(47779/250000)⟩,
   ⟨areaIndex (1,5,8),false,(148751/250000)⟩, ⟨areaIndex (1,4,8),true,(93047/500000)⟩, ⟨areaIndex (1,3,8),true,(53683/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[109, 82, 581, 583, 588, 98, 15],⟨areaIndex (3,8,9),true,(82837/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[110, 83, 582, 584, 105, 22],⟨areaIndex (4,8,9),true,(215227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[554, 580, 23, 39, 611, 34, 97],⟨areaIndex (0,2,7),true,(134379/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[555, 581, 24, 40, 52, 569],⟨areaIndex (0,4,7),false,(164933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[556, 582, 25, 41, 96, 100, 605],⟨areaIndex (1,2,7),true,(125221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,3, true⟩,[557, 583, 26, 42, 568, 567, 83],⟨areaIndex (1,3,7),false,(556589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, true⟩,[558, 584, 27, 43, 567, 72],⟨areaIndex (1,4,7),false,(382589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,5, true⟩,[559, 585, 28, 44, 606, 83],⟨areaIndex (1,5,7),true,(171463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,3, true⟩,[560, 586, 29, 45, 39, 534, 602],⟨areaIndex (2,3,7),false,(96327/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[561, 587, 30, 46, 565, 100],⟨areaIndex (2,4,7),false,(216259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, true⟩,[562, 588, 31, 47, 565, 49],⟨areaIndex (2,7,9),false,(55053/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[563, 589, 32, 48, 563],⟨areaIndex (4,5,7),false,(447437/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(447437/1000000)⟩, ⟨areaIndex (2,7,9),false,(55053/200000)⟩, ⟨areaIndex (2,4,7),false,(216259/500000)⟩,
   ⟨areaIndex (2,3,7),false,(96327/250000)⟩, ⟨areaIndex (1,5,7),true,(171463/1000000)⟩, ⟨areaIndex (1,4,7),false,(382589/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(556589/1000000)⟩, ⟨areaIndex (1,2,7),true,(125221/1000000)⟩, ⟨areaIndex (0,4,7),false,(164933/500000)⟩,
   ⟨areaIndex (0,2,7),true,(134379/500000)⟩, ⟨areaIndex (4,8,9),true,(215227/1000000)⟩, ⟨areaIndex (3,8,9),true,(82837/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[564, 590, 33, 49, 564],⟨areaIndex (5,7,9),false,(48411/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[565, 47, 11, 596, 62, 98],⟨areaIndex (0,5,8),true,(12237/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[566, 48, 12, 597, 106, 110, 615],⟨areaIndex (1,2,8),true,(146411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,3, true⟩,[567, 49, 13, 598, 578, 577, 93],⟨areaIndex (1,3,8),false,(726197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[568, 50, 14, 599, 577, 82],⟨areaIndex (1,4,8),false,(99253/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[569, 51, 15, 600, 48, 543, 611],⟨areaIndex (2,3,8),false,(45387/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[570, 52, 16, 601, 574, 109],⟨areaIndex (2,4,8),false,(206287/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[571, 53, 17, 602, 574, 58],⟨areaIndex (2,8,9),false,(68381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[572, 54, 18, 603, 574, 573],⟨areaIndex (3,4,8),false,(306087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,9, false⟩,[573, 55, 19, 604, 574, 96],⟨areaIndex (3,8,9),false,(489963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,7, false⟩,[574, 56, 20, 605, 10, 43],⟨areaIndex (4,7,8),false,(182317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[575, 57, 21, 606, 575],⟨areaIndex (4,8,9),false,(40709/100000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(40709/100000)⟩, ⟨areaIndex (4,7,8),false,(182317/1000000)⟩, ⟨areaIndex (3,8,9),false,(489963/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(306087/1000000)⟩, ⟨areaIndex (2,8,9),false,(68381/200000)⟩, ⟨areaIndex (2,4,8),false,(206287/500000)⟩,
   ⟨areaIndex (2,3,8),false,(45387/100000)⟩, ⟨areaIndex (1,4,8),false,(99253/250000)⟩, ⟨areaIndex (1,3,8),false,(726197/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(146411/1000000)⟩, ⟨areaIndex (0,5,8),true,(12237/62500)⟩, ⟨areaIndex (5,7,9),false,(48411/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[576, 58, 22, 607, 576],⟨areaIndex (5,8,9),false,(535919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[0, 83, 603, 107, 615, 614, 613],⟨areaIndex (3,4,7),true,(141129/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(141129/1000000)⟩, ⟨areaIndex (5,8,9),false,(535919/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(122731/200000)⟩, ⟨areaIndex (0,1,3),true,(220859/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(473101/1000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(43517/250000)⟩,
   ⟨areaIndex (0,1,7),false,(451757/1000000)⟩, ⟨areaIndex (0,1,8),true,(90017/250000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(4231/31250)⟩, ⟨areaIndex (0,1,9),false,(697411/1000000)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,2,3),false,(753273/1000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(379809/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(134379/500000)⟩,
   ⟨areaIndex (0,2,7),false,(517163/1000000)⟩, ⟨areaIndex (0,2,8),true,(473529/1000000)⟩, ⟨areaIndex (0,2,8),false,(756511/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52497/500000)⟩, ⟨areaIndex (0,2,9),false,(120423/250000)⟩, ⟨areaIndex (0,3,4),true,(326501/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,3,5),true,(369279/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(172743/500000)⟩, ⟨areaIndex (0,3,8),true,(142011/500000)⟩,
   ⟨areaIndex (0,3,8),false,(666023/1000000)⟩, ⟨areaIndex (0,3,9),true,(28247/125000)⟩, ⟨areaIndex (0,3,9),false,(38853/50000)⟩,
   ⟨areaIndex (0,4,5),true,(379809/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(164933/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(151557/500000)⟩,
   ⟨areaIndex (0,4,9),true,(80219/125000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(92993/500000)⟩,
   ⟨areaIndex (0,5,7),false,(229863/500000)⟩, ⟨areaIndex (0,5,8),true,(12237/62500)⟩, ⟨areaIndex (0,5,8),false,(550103/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(372061/1000000)⟩, ⟨areaIndex (0,5,9),false,(427127/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(6549/20000)⟩, ⟨areaIndex (0,7,9),true,(247393/1000000)⟩, ⟨areaIndex (0,7,9),false,(242889/500000)⟩,
   ⟨areaIndex (0,8,9),true,(479067/1000000)⟩, ⟨areaIndex (0,8,9),false,(153511/200000)⟩, ⟨areaIndex (1,2,3),true,(118989/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(122731/200000)⟩, ⟨areaIndex (1,2,4),true,(185797/1000000)⟩, ⟨areaIndex (1,2,4),false,(696857/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(77071/500000)⟩, ⟨areaIndex (1,2,5),false,(143141/200000)⟩, ⟨areaIndex (1,2,7),true,(125221/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(93597/200000)⟩, ⟨areaIndex (1,2,8),true,(146411/1000000)⟩, ⟨areaIndex (1,2,8),false,(28433/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(85079/200000)⟩, ⟨areaIndex (1,3,4),true,(160337/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(80099/500000)⟩, ⟨areaIndex (1,3,7),false,(556589/1000000)⟩, ⟨areaIndex (1,3,8),true,(53683/250000)⟩,
   ⟨areaIndex (1,3,8),false,(726197/1000000)⟩, ⟨areaIndex (1,3,9),true,(128879/1000000)⟩, ⟨areaIndex (1,3,9),false,(6873/10000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(206033/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(382589/1000000)⟩, ⟨areaIndex (1,4,8),true,(93047/500000)⟩, ⟨areaIndex (1,4,8),false,(99253/250000)⟩,
   ⟨areaIndex (1,4,9),true,(255329/1000000)⟩, ⟨areaIndex (1,4,9),false,(370807/500000)⟩, ⟨areaIndex (1,5,7),true,(171463/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(188581/500000)⟩, ⟨areaIndex (1,5,8),true,(93701/250000)⟩, ⟨areaIndex (1,5,8),false,(148751/250000)⟩,
   ⟨areaIndex (1,5,9),true,(134389/500000)⟩, ⟨areaIndex (1,5,9),false,(155809/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(47779/250000)⟩, ⟨areaIndex (1,7,9),true,(6299/40000)⟩, ⟨areaIndex (1,7,9),false,(478229/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(204937/1000000)⟩, ⟨areaIndex (1,8,9),false,(125283/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(14281/50000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(9499/50000)⟩, ⟨areaIndex (2,3,7),false,(96327/250000)⟩, ⟨areaIndex (2,3,8),true,(49089/250000)⟩,
   ⟨areaIndex (2,3,8),false,(45387/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(35719/50000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(273193/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(216259/500000)⟩, ⟨areaIndex (2,4,8),true,(40839/200000)⟩, ⟨areaIndex (2,4,8),false,(206287/500000)⟩,
   ⟨areaIndex (2,4,9),true,(4563/40000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(2083/15625)⟩,
   ⟨areaIndex (2,5,7),false,(155001/500000)⟩, ⟨areaIndex (2,5,8),true,(361001/1000000)⟩, ⟨areaIndex (2,5,8),false,(581117/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(17021/125000)⟩, ⟨areaIndex (2,5,9),false,(450357/1000000)⟩, ⟨areaIndex (2,7,8),true,(115307/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(45499/200000)⟩, ⟨areaIndex (2,7,9),true,(53569/500000)⟩, ⟨areaIndex (2,7,9),false,(55053/200000)⟩,
   ⟨areaIndex (2,8,9),true,(114873/1000000)⟩, ⟨areaIndex (2,8,9),false,(68381/200000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (3,4,7),true,(141129/1000000)⟩, ⟨areaIndex (3,4,7),false,(15629/40000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(306087/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(346349/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(63741/200000)⟩, ⟨areaIndex (3,5,9),true,(36133/100000)⟩,
   ⟨areaIndex (3,5,9),false,(79961/100000)⟩, ⟨areaIndex (3,7,8),true,(49011/500000)⟩, ⟨areaIndex (3,7,8),false,(150381/500000)⟩,
   ⟨areaIndex (3,7,9),true,(176153/1000000)⟩, ⟨areaIndex (3,7,9),false,(227233/500000)⟩, ⟨areaIndex (3,8,9),true,(82837/500000)⟩,
   ⟨areaIndex (3,8,9),false,(489963/1000000)⟩, ⟨areaIndex (4,5,7),true,(149191/500000)⟩, ⟨areaIndex (4,5,7),false,(447437/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(48881/200000)⟩, ⟨areaIndex (4,5,9),true,(36861/50000)⟩,
   ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(182317/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(303709/1000000)⟩, ⟨areaIndex (4,7,9),false,(113191/250000)⟩, ⟨areaIndex (4,8,9),true,(215227/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(40709/100000)⟩, ⟨areaIndex (5,7,8),true,(56191/500000)⟩, ⟨areaIndex (5,7,8),false,(263787/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(48411/200000)⟩, ⟨areaIndex (5,8,9),true,(43007/125000)⟩,
   ⟨areaIndex (5,8,9),false,(535919/1000000)⟩, ⟨areaIndex (7,8,9),true,(69337/500000)⟩, ⟨areaIndex (7,8,9),false,(30537/125000)⟩]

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
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmmStage0
