module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage0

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
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,4,5),false,(72027/125000)⟩,
   ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩,
   ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (362268413/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191609486981/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (20426170927/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (65355256447/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (52973/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (165392087/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 1 2 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 1 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 7 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 3 0 1 4 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 7 0 1 2 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 1 2 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 1 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,4,5)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,4,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,4,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (4,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,1,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,1,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,5,7)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,2,4,7)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (3,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (4,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 7 0 1 2 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((1),[(0,1,2),(1,2,7)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,7)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 7) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (0,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .six 4 9 0 3 5 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,1,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,3,4,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (2,5,8) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 5 0 2 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 8 0 2 4 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 8 0 4 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 9 2 3 4 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 0 3 5 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 8 2 3 4 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 8 0 1 3 4

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 9 0 1 2 4

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 8 9 0 1 2 4

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,2,3,4)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,2,3,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,5,7)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,3,5,7)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,2,5,7)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (2,5,7,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (4,5,8,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 65, 43],⟨areaIndex (0,4,7),false,(649583/1000000)⟩⟩, .regular ⟨.polynomial 1,[15, 56, 28],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 56, 69, 63, 20],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 3,[70, 53, 0, 59, 17],⟨areaIndex (0,1,7),true,(119747/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 54, 65, 60, 18],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[72, 46, 1, 47, 26],⟨areaIndex (1,4,7),true,(118663/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 42, 69, 52, 23],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 7,[70, 1, 63, 0, 30],⟨areaIndex (2,4,7),true,(33673/250000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 44, 62, 1, 26],⟨areaIndex (1,4,9),true,(19801/125000)⟩⟩, .regular ⟨.polynomial 9,[76, 37, 64, 3, 8],⟨areaIndex (1,4,8),true,(116347/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 1, 64, 4, 33],⟨areaIndex (4,7,9),true,(18931/125000)⟩⟩, .regular ⟨.polynomial 11,[74, 39, 66, 3, 10],⟨areaIndex (2,4,8),true,(59321/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(59321/500000)⟩, ⟨areaIndex (4,7,9),true,(18931/125000)⟩, ⟨areaIndex (1,4,8),true,(116347/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(19801/125000)⟩, ⟨areaIndex (2,4,7),true,(33673/250000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (1,4,7),true,(118663/1000000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,7),true,(119747/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(146423/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(649583/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 1, 66, 40, 11],⟨areaIndex (4,8,9),true,(121041/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 49, 67, 59, 21],⟨areaIndex (0,2,9),true,(94877/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 46, 68, 52, 29],⟨areaIndex (2,4,9),true,(18641/200000)⟩⟩, .regular ⟨.polynomial 15,[63, 71, 50, 82, 62, 72, 33],⟨areaIndex (1,5,7),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 13, 57, 70, 6, 66, 14],⟨areaIndex (1,4,7),true,(128187/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 1, 51, 64, 56, 0, 22],⟨areaIndex (1,3,7),true,(106159/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[85, 56, 72, 67, 15, 58, 37],⟨areaIndex (1,4,9),true,(40703/250000)⟩⟩, .regular ⟨.polynomial 19,[87, 49, 12, 72, 86, 54, 37],⟨areaIndex (1,5,7),true,(114061/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 48, 13, 71, 83, 61, 43],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 72, 75, 62, 18, 49, 44],⟨areaIndex (7,8,9),true,(111659/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 44, 31],⟨areaIndex (0,4,5),false,(176683/250000)⟩⟩, .regular ⟨.polynomial 23,[46, 78, 13],⟨areaIndex (0,1,8),false,(156559/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(156559/250000)⟩, ⟨areaIndex (0,4,5),false,(176683/250000)⟩, ⟨areaIndex (7,8,9),true,(111659/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (1,5,7),true,(114061/1000000)⟩, ⟨areaIndex (1,4,9),true,(40703/250000)⟩,
   ⟨areaIndex (1,3,7),true,(106159/1000000)⟩, ⟨areaIndex (1,4,7),true,(128187/1000000)⟩, ⟨areaIndex (1,5,7),true,(22491/200000)⟩,
   ⟨areaIndex (2,4,9),true,(18641/200000)⟩, ⟨areaIndex (0,2,9),true,(94877/1000000)⟩, ⟨areaIndex (4,8,9),true,(121041/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[20, 75, 65],⟨areaIndex (0,1,8),true,(305747/1000000)⟩⟩, .regular ⟨.polynomial 25,[43, 79, 29],⟨areaIndex (0,2,9),false,(493577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 76, 4],⟨areaIndex (0,8,9),true,(297659/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 68, 53],⟨areaIndex (1,5,8),true,(300061/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[62],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[53, 11, 88, 25, 81, 1, 60],⟨areaIndex (5,7,8),true,(11487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[53, 20, 85, 5, 52, 7],⟨areaIndex (0,5,8),false,(11749/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[54, 21, 86, 6, 97, 40],⟨areaIndex (1,5,8),false,(323879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[55, 22, 87, 7, 96, 81, 72],⟨areaIndex (2,3,8),true,(135411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[9, 74, 84, 29, 55, 2],⟨areaIndex (0,5,7),false,(122517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[10, 75, 85, 30, 98, 83, 1],⟨areaIndex (2,3,7),true,(68211/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[11, 76, 86, 31, 98, 28, 23],⟨areaIndex (2,4,7),true,(197207/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(197207/1000000)⟩, ⟨areaIndex (2,3,7),true,(68211/500000)⟩, ⟨areaIndex (0,5,7),false,(122517/250000)⟩,
   ⟨areaIndex (2,3,8),true,(135411/1000000)⟩, ⟨areaIndex (1,5,8),false,(323879/500000)⟩, ⟨areaIndex (0,5,8),false,(11749/20000)⟩,
   ⟨areaIndex (5,7,8),true,(11487/100000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,5,8),true,(300061/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(297659/1000000)⟩, ⟨areaIndex (0,2,9),false,(493577/1000000)⟩, ⟨areaIndex (0,1,8),true,(305747/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[12, 77, 87, 32, 90, 17, 23],⟨areaIndex (4,7,9),true,(53083/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[55, 1, 93, 32, 55],⟨areaIndex (0,4,7),false,(290779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[56, 2, 94, 33, 96, 76, 70],⟨areaIndex (3,7,9),true,(134607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[1, 67, 90, 94, 16, 5],⟨areaIndex (0,5,8),false,(559067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[2, 68, 91, 95, 107, 23],⟨areaIndex (1,4,8),true,(3287/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[3, 69, 92, 96, 105, 81, 6],⟨areaIndex (2,3,8),true,(155261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[4, 70, 93, 97, 105, 6],⟨areaIndex (2,4,8),true,(142517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[5, 71, 94, 98, 97, 6],⟨areaIndex (4,8,9),true,(18117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[58, 7, 94, 100, 112, 37, 90],⟨areaIndex (1,2,7),true,(5913/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[59, 1, 18, 100, 59],⟨areaIndex (0,8,9),false,(642201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[14, 16, 87, 26, 68, 6],⟨areaIndex (0,5,7),false,(471723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 17, 88, 27, 96, 86, 5],⟨areaIndex (2,3,7),true,(75727/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(75727/500000)⟩, ⟨areaIndex (0,5,7),false,(471723/1000000)⟩, ⟨areaIndex (0,8,9),false,(642201/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5913/62500)⟩, ⟨areaIndex (4,8,9),true,(18117/125000)⟩, ⟨areaIndex (2,4,8),true,(142517/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(155261/1000000)⟩, ⟨areaIndex (1,4,8),true,(3287/25000)⟩, ⟨areaIndex (0,5,8),false,(559067/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(134607/1000000)⟩, ⟨areaIndex (0,4,7),false,(290779/500000)⟩, ⟨areaIndex (4,7,9),true,(53083/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[16, 18, 89, 28, 41, 85, 5],⟨areaIndex (2,4,7),true,(198363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[54, 79, 84, 0, 117, 116, 115],⟨areaIndex (0,1,7),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[55, 80, 85, 1, 55],⟨areaIndex (4,5,7),false,(295107/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[53, 80, 82, 84, 110, 107, 104],⟨areaIndex (0,7,8),true,(123019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 22, 80, 81, 29, 5],⟨areaIndex (0,5,8),false,(279171/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 23, 81, 82, 93, 92, 5],⟨areaIndex (2,3,8),true,(171743/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 82],⟨areaIndex (0,2,4),true,(21859/31250)⟩⟩, .regular ⟨.polynomial 30,[83, 33],⟨areaIndex (0,4,9),true,(711509/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[35, 84],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩, .regular ⟨.polynomial 0,[80, 7, 40],⟨areaIndex (0,4,7),false,(110199/200000)⟩⟩,
   .regular ⟨.polynomial 32,[81, 113, 17],⟨areaIndex (0,1,8),false,(611103/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 7, 100],⟨areaIndex (0,1,8),true,(18621/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(18621/50000)⟩, ⟨areaIndex (0,1,8),false,(611103/1000000)⟩, ⟨areaIndex (0,4,7),false,(110199/200000)⟩,
   ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (0,4,9),true,(711509/1000000)⟩, ⟨areaIndex (0,2,4),true,(21859/31250)⟩,
   ⟨areaIndex (2,3,8),true,(171743/1000000)⟩, ⟨areaIndex (0,5,8),false,(279171/500000)⟩, ⟨areaIndex (0,7,8),true,(123019/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(295107/500000)⟩, ⟨areaIndex (0,1,7),true,(156401/1000000)⟩, ⟨areaIndex (2,4,7),true,(198363/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[119, 110, 21],⟨areaIndex (0,3,9),true,(320607/1000000)⟩⟩, .regular ⟨.polynomial 35,[116, 9, 89],⟨areaIndex (0,4,7),true,(309019/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[91, 90, 32],⟨areaIndex (4,5,7),true,(30087/100000)⟩⟩, .regular ⟨.polynomial 2,[131, 7, 130, 49, 81],⟨areaIndex (0,1,9),true,(37437/250000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 114, 50, 2, 78],⟨areaIndex (0,2,7),true,(107223/1000000)⟩⟩, .regular ⟨.polynomial 5,[132, 106, 15, 24, 6],⟨areaIndex (1,4,7),true,(27853/200000)⟩⟩,
   .regular ⟨.polynomial 6,[134, 51, 11, 112, 40],⟨areaIndex (1,2,4),true,(149359/1000000)⟩⟩, .regular ⟨.polynomial 37,[115, 52, 113, 10, 79],⟨areaIndex (2,5,9),true,(19003/200000)⟩⟩,
   .regular ⟨.polynomial 38,[108, 0, 106, 11, 39],⟨areaIndex (2,4,9),true,(105831/1000000)⟩⟩, .regular ⟨.polynomial 8,[136, 0, 13, 2, 87],⟨areaIndex (1,4,9),true,(101929/500000)⟩⟩,
   .regular ⟨.polynomial 9,[137, 98, 125, 4, 12],⟨areaIndex (1,4,8),true,(140643/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 99, 126, 22, 13],⟨areaIndex (2,4,8),true,(18943/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(18943/125000)⟩, ⟨areaIndex (1,4,8),true,(140643/1000000)⟩, ⟨areaIndex (1,4,9),true,(101929/500000)⟩,
   ⟨areaIndex (2,4,9),true,(105831/1000000)⟩, ⟨areaIndex (2,5,9),true,(19003/200000)⟩, ⟨areaIndex (1,2,4),true,(149359/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(27853/200000)⟩, ⟨areaIndex (0,2,7),true,(107223/1000000)⟩, ⟨areaIndex (0,1,9),true,(37437/250000)⟩,
   ⟨areaIndex (4,5,7),true,(30087/100000)⟩, ⟨areaIndex (0,4,7),true,(309019/1000000)⟩, ⟨areaIndex (0,3,9),true,(320607/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[127, 35, 16, 100, 14],⟨areaIndex (4,8,9),true,(155931/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 4, 17, 119, 81],⟨areaIndex (0,2,9),true,(49781/500000)⟩⟩,
   .regular ⟨.polynomial 15,[122, 12, 109, 141, 29, 131, 92],⟨areaIndex (1,5,7),true,(115791/1000000)⟩⟩, .regular ⟨.polynomial 16,[103, 11, 116, 19, 4, 125, 29],⟨areaIndex (1,4,7),true,(145089/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[116, 1, 110, 31, 115, 0, 81],⟨areaIndex (1,3,7),true,(115241/1000000)⟩⟩, .regular ⟨.polynomial 19,[145, 14, 10, 130, 144, 112, 95],⟨areaIndex (1,5,7),true,(120707/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[146, 106, 11, 26, 23, 119, 101],⟨areaIndex (2,7,8),true,(6887/62500)⟩⟩, .regular ⟨.polynomial 21,[9, 27, 23, 120, 15, 107, 102],⟨areaIndex (7,8,9),true,(12587/100000)⟩⟩,
   .regular ⟨.polynomial 39,[103, 30, 4],⟨areaIndex (0,4,7),false,(534093/1000000)⟩⟩, .regular ⟨.polynomial 23,[104, 136, 10],⟨areaIndex (0,1,8),false,(30097/50000)⟩⟩,
   .regular ⟨.polynomial 25,[100, 26, 86],⟨areaIndex (0,2,9),false,(119017/250000)⟩⟩, .regular ⟨.polynomial 27,[5, 124, 53],⟨areaIndex (1,5,8),true,(328577/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(328577/1000000)⟩, ⟨areaIndex (0,2,9),false,(119017/250000)⟩, ⟨areaIndex (0,1,8),false,(30097/50000)⟩,
   ⟨areaIndex (0,4,7),false,(534093/1000000)⟩, ⟨areaIndex (7,8,9),true,(12587/100000)⟩, ⟨areaIndex (2,7,8),true,(6887/62500)⟩,
   ⟨areaIndex (1,5,7),true,(120707/1000000)⟩, ⟨areaIndex (1,3,7),true,(115241/1000000)⟩, ⟨areaIndex (1,4,7),true,(145089/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(115791/1000000)⟩, ⟨areaIndex (0,2,9),true,(49781/500000)⟩, ⟨areaIndex (4,8,9),true,(155931/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[108, 7, 143, 34, 136, 0, 115],⟨areaIndex (5,7,8),true,(58941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[108, 9, 23, 35, 110, 97],⟨areaIndex (1,2,7),false,(467701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[109, 15, 141, 26, 22, 100],⟨areaIndex (0,8,9),false,(61737/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[110, 16, 142, 27, 153, 96],⟨areaIndex (1,5,8),false,(30971/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[6, 129, 36, 38, 110, 35],⟨areaIndex (0,5,7),false,(46407/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[7, 130, 37, 39, 34, 22, 17],⟨areaIndex (2,4,7),true,(234921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[8, 131, 38, 40, 34, 20, 17],⟨areaIndex (4,7,9),true,(125781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[109, 1, 29, 26, 111, 137, 99],⟨areaIndex (1,7,9),false,(500631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[110, 2, 30, 27, 31, 130, 124],⟨areaIndex (3,7,9),true,(38413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[12, 121, 41, 148, 70, 4],⟨areaIndex (0,5,8),false,(541417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[13, 122, 42, 149, 161, 18],⟨areaIndex (1,4,8),true,(36527/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[109, 4, 145, 33, 163, 28, 141],⟨areaIndex (1,2,7),true,(19791/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(19791/200000)⟩, ⟨areaIndex (1,4,8),true,(36527/250000)⟩, ⟨areaIndex (0,5,8),false,(541417/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(38413/250000)⟩, ⟨areaIndex (1,7,9),false,(500631/1000000)⟩, ⟨areaIndex (4,7,9),true,(125781/500000)⟩,
   ⟨areaIndex (2,4,7),true,(234921/1000000)⟩, ⟨areaIndex (0,5,7),false,(46407/100000)⟩, ⟨areaIndex (1,5,8),false,(30971/50000)⟩,
   ⟨areaIndex (0,8,9),false,(61737/100000)⟩, ⟨areaIndex (1,2,7),false,(467701/1000000)⟩, ⟨areaIndex (5,7,8),true,(58941/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[110, 5, 146, 34, 114, 27],⟨areaIndex (2,4,7),false,(441743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[9, 12, 138, 19, 119, 3],⟨areaIndex (0,5,7),false,(113973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[10, 13, 139, 20, 147, 137, 44],⟨areaIndex (2,3,7),true,(19751/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[104, 36, 134, 9, 117, 156],⟨areaIndex (0,4,7),false,(264437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[105, 37, 135, 10, 105],⟨areaIndex (4,5,7),false,(69207/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[103, 130, 132, 134, 160, 39, 154],⟨areaIndex (0,7,8),true,(15983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 17, 130, 131, 142, 141, 3],⟨areaIndex (2,3,8),true,(35273/200000)⟩⟩, .regular ⟨.polynomial 29,[24, 131],⟨areaIndex (0,2,4),true,(355021/500000)⟩⟩,
   .regular ⟨.polynomial 30,[132, 24],⟨areaIndex (0,4,9),true,(18143/25000)⟩⟩, .regular ⟨.polynomial 31,[26, 133],⟨areaIndex (2,4,5),true,(355021/500000)⟩⟩,
   .regular ⟨.polynomial 32,[129, 161, 11],⟨areaIndex (0,1,8),false,(23859/40000)⟩⟩, .regular ⟨.polynomial 33,[57, 5, 148],⟨areaIndex (0,1,8),true,(75453/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(75453/200000)⟩, ⟨areaIndex (0,1,8),false,(23859/40000)⟩, ⟨areaIndex (2,4,5),true,(355021/500000)⟩,
   ⟨areaIndex (0,4,9),true,(18143/25000)⟩, ⟨areaIndex (0,2,4),true,(355021/500000)⟩, ⟨areaIndex (2,3,8),true,(35273/200000)⟩,
   ⟨areaIndex (0,7,8),true,(15983/125000)⟩, ⟨areaIndex (4,5,7),false,(69207/125000)⟩, ⟨areaIndex (0,4,7),false,(264437/500000)⟩,
   ⟨areaIndex (2,3,7),true,(19751/125000)⟩, ⟨areaIndex (0,5,7),false,(113973/250000)⟩, ⟨areaIndex (2,4,7),false,(441743/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[167, 158, 15],⟨areaIndex (0,3,9),true,(84913/250000)⟩⟩, .regular ⟨.polynomial 35,[164, 7, 137],⟨areaIndex (0,4,7),true,(39233/125000)⟩⟩,
   .regular ⟨.polynomial 40,[124, 0, 160],⟨areaIndex (4,7,9),false,(473273/1000000)⟩⟩, .regular ⟨.polynomial 36,[140, 139, 26],⟨areaIndex (4,5,7),true,(151941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[180, 7, 179, 38, 130],⟨areaIndex (0,1,9),true,(30987/200000)⟩⟩, .regular ⟨.polynomial 4,[9, 163, 39, 3, 127],⟨areaIndex (0,2,7),true,(110531/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[182, 158, 180, 47, 137],⟨areaIndex (1,2,5),true,(18773/200000)⟩⟩, .regular ⟨.polynomial 5,[182, 156, 65, 20, 8],⟨areaIndex (1,4,7),true,(36629/250000)⟩⟩,
   .regular ⟨.polynomial 6,[184, 47, 12, 162, 33],⟨areaIndex (1,2,4),true,(7969/50000)⟩⟩, .regular ⟨.polynomial 37,[2, 48, 163, 11, 129],⟨areaIndex (2,5,9),true,(97911/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[158, 0, 156, 12, 89],⟨areaIndex (2,4,9),true,(26917/250000)⟩⟩, .regular ⟨.polynomial 8,[186, 0, 14, 2, 137],⟨areaIndex (1,4,9),true,(215961/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(215961/1000000)⟩, ⟨areaIndex (2,4,9),true,(26917/250000)⟩, ⟨areaIndex (2,5,9),true,(97911/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(7969/50000)⟩, ⟨areaIndex (1,4,7),true,(36629/250000)⟩, ⟨areaIndex (1,2,5),true,(18773/200000)⟩,
   ⟨areaIndex (0,2,7),true,(110531/1000000)⟩, ⟨areaIndex (0,1,9),true,(30987/200000)⟩, ⟨areaIndex (4,5,7),true,(151941/500000)⟩,
   ⟨areaIndex (4,7,9),false,(473273/1000000)⟩, ⟨areaIndex (0,4,7),true,(39233/125000)⟩, ⟨areaIndex (0,3,9),true,(84913/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[177, 25, 175, 164, 143],⟨areaIndex (4,5,8),true,(93503/1000000)⟩⟩, .regular ⟨.polynomial 9,[188, 149, 176, 5, 21],⟨areaIndex (1,4,8),true,(739/5000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 150, 177, 32, 22],⟨areaIndex (2,4,8),true,(166167/1000000)⟩⟩, .regular ⟨.polynomial 12,[178, 32, 18, 151, 23],⟨areaIndex (4,8,9),true,(3437/20000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 5, 19, 170, 132],⟨areaIndex (0,2,9),true,(51089/500000)⟩⟩, .regular ⟨.polynomial 16,[153, 12, 166, 20, 3, 175, 38],⟨areaIndex (1,4,7),true,(6197/40000)⟩⟩,
   .regular ⟨.polynomial 17,[166, 48, 160, 30, 165, 0, 131],⟨areaIndex (1,3,7),true,(24401/200000)⟩⟩, .regular ⟨.polynomial 19,[195, 15, 10, 180, 194, 162, 145],⟨areaIndex (1,5,7),true,(61041/500000)⟩⟩,
   .regular ⟨.polynomial 20,[196, 156, 11, 26, 24, 169, 151],⟨areaIndex (2,7,8),true,(113767/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 27, 24, 170, 16, 157, 152],⟨areaIndex (7,8,9),true,(131063/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[153, 20, 4],⟨areaIndex (0,1,7),false,(183397/500000)⟩⟩, .regular ⟨.polynomial 23,[154, 186, 9],⟨areaIndex (0,1,8),false,(594783/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(594783/1000000)⟩, ⟨areaIndex (0,1,7),false,(183397/500000)⟩, ⟨areaIndex (7,8,9),true,(131063/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(113767/1000000)⟩, ⟨areaIndex (1,5,7),true,(61041/500000)⟩, ⟨areaIndex (1,3,7),true,(24401/200000)⟩,
   ⟨areaIndex (1,4,7),true,(6197/40000)⟩, ⟨areaIndex (0,2,9),true,(51089/500000)⟩, ⟨areaIndex (4,8,9),true,(3437/20000)⟩,
   ⟨areaIndex (2,4,8),true,(166167/1000000)⟩, ⟨areaIndex (1,4,8),true,(739/5000)⟩, ⟨areaIndex (4,5,8),true,(93503/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[1, 182, 40],⟨areaIndex (0,1,9),false,(30977/40000)⟩⟩, .regular ⟨.polynomial 25,[151, 28, 137],⟨areaIndex (0,2,9),false,(461857/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 36, 33],⟨areaIndex (0,4,5),false,(173921/250000)⟩⟩, .regular ⟨.polynomial 45,[49, 9, 38],⟨areaIndex (1,2,4),false,(754519/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 44, 25],⟨areaIndex (1,4,9),false,(818979/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 178, 52],⟨areaIndex (1,5,8),true,(83241/250000)⟩⟩,
   .regular ⟨.polynomial 47,[171, 169, 17],⟨areaIndex (3,4,5),true,(279503/1000000)⟩⟩, .regular ⟨.polynomial 48,[18, 167, 54],⟨areaIndex (4,5,7),true,(60877/200000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,5),false,(720497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[165, 14, 200, 91, 193, 3, 172],⟨areaIndex (5,7,8),true,(59173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[165, 16, 32, 92, 167, 6],⟨areaIndex (1,2,7),false,(90477/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[166, 17, 33, 93, 18, 189, 24],⟨areaIndex (2,7,9),true,(97447/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(97447/1000000)⟩, ⟨areaIndex (1,2,7),false,(90477/200000)⟩, ⟨areaIndex (5,7,8),true,(59173/500000)⟩,
   ⟨areaIndex (2,3,5),false,(720497/1000000)⟩, ⟨areaIndex (4,5,7),true,(60877/200000)⟩, ⟨areaIndex (3,4,5),true,(279503/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(83241/250000)⟩, ⟨areaIndex (1,4,9),false,(818979/1000000)⟩, ⟨areaIndex (1,2,4),false,(754519/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(173921/250000)⟩, ⟨areaIndex (0,2,9),false,(461857/1000000)⟩, ⟨areaIndex (0,1,9),false,(30977/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[167, 22, 199, 36, 31, 158],⟨areaIndex (0,8,9),false,(304627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[168, 23, 200, 37, 211, 154],⟨areaIndex (1,5,8),false,(611073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[169, 24, 201, 38, 203, 190],⟨areaIndex (4,5,8),true,(93691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[15, 188, 45, 97, 169, 53],⟨areaIndex (0,5,7),false,(56497/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[16, 189, 46, 98, 44, 31, 25],⟨areaIndex (2,4,7),true,(49453/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[17, 190, 47, 99, 44, 29, 25],⟨areaIndex (4,7,9),true,(53587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[168, 1, 40, 36, 168],⟨areaIndex (0,4,7),false,(523781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[169, 2, 41, 37, 18, 197, 14],⟨areaIndex (1,7,9),false,(96359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[170, 3, 42, 38, 43, 190, 184],⟨areaIndex (3,7,9),true,(162181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[2, 181, 51, 208, 18, 5],⟨areaIndex (0,5,8),false,(528891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[3, 182, 52, 209, 221, 28],⟨areaIndex (1,4,8),true,(15073/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[169, 5, 205, 45, 223, 38, 201],⟨areaIndex (1,2,7),true,(50007/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(50007/500000)⟩, ⟨areaIndex (1,4,8),true,(15073/100000)⟩, ⟨areaIndex (0,5,8),false,(528891/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(162181/1000000)⟩, ⟨areaIndex (1,7,9),false,(96359/200000)⟩, ⟨areaIndex (0,4,7),false,(523781/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(53587/200000)⟩, ⟨areaIndex (2,4,7),true,(49453/200000)⟩, ⟨areaIndex (0,5,7),false,(56497/125000)⟩,
   ⟨areaIndex (4,5,8),true,(93691/1000000)⟩, ⟨areaIndex (1,5,8),false,(611073/1000000)⟩, ⟨areaIndex (0,8,9),false,(304627/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[170, 6, 206, 46, 174, 37],⟨areaIndex (2,4,7),false,(435653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[11, 15, 198, 29, 179, 3],⟨areaIndex (0,5,7),false,(446513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 16, 199, 30, 207, 197, 55],⟨areaIndex (2,3,7),true,(159997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[164, 19, 194, 10, 177, 216],⟨areaIndex (0,4,7),false,(128807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[165, 20, 195, 11, 165],⟨areaIndex (4,5,7),false,(8458/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[163, 14, 192, 194, 220, 51, 214],⟨areaIndex (0,7,8),true,(64323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 20, 190, 15, 202, 201, 3],⟨areaIndex (2,3,8),true,(178081/1000000)⟩⟩, .regular ⟨.polynomial 29,[34, 191],⟨areaIndex (0,2,4),true,(713617/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[192, 34],⟨areaIndex (0,4,9),true,(730913/1000000)⟩⟩, .regular ⟨.polynomial 31,[36, 193],⟨areaIndex (2,4,5),true,(713617/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[116, 4, 207],⟨areaIndex (0,1,8),true,(378047/1000000)⟩⟩, .regular ⟨.polynomial 34,[226, 217, 14],⟨areaIndex (0,3,9),true,(348181/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(348181/1000000)⟩, ⟨areaIndex (0,1,8),true,(378047/1000000)⟩, ⟨areaIndex (2,4,5),true,(713617/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(730913/1000000)⟩, ⟨areaIndex (0,2,4),true,(713617/1000000)⟩, ⟨areaIndex (2,3,8),true,(178081/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64323/500000)⟩, ⟨areaIndex (4,5,7),false,(8458/15625)⟩, ⟨areaIndex (0,4,7),false,(128807/250000)⟩,
   ⟨areaIndex (2,3,7),true,(159997/1000000)⟩, ⟨areaIndex (0,5,7),false,(446513/1000000)⟩, ⟨areaIndex (2,4,7),false,(435653/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[223, 6, 196],⟨areaIndex (0,4,7),true,(157323/500000)⟩⟩, .regular ⟨.polynomial 40,[183, 0, 219],⟨areaIndex (4,7,9),false,(472491/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[203, 201, 23],⟨areaIndex (3,4,5),true,(279691/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 199, 29],⟨areaIndex (4,5,7),true,(305037/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[240, 7, 239, 47, 190],⟨areaIndex (0,1,9),true,(157543/1000000)⟩⟩, .regular ⟨.polynomial 41,[241, 217, 239, 56, 196],⟨areaIndex (1,2,5),true,(4749/50000)⟩⟩,
   .regular ⟨.polynomial 6,[242, 55, 10, 220, 40],⟨areaIndex (1,2,4),true,(82687/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 56, 221, 9, 39],⟨areaIndex (2,5,9),true,(101511/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[216, 0, 214, 10, 35],⟨areaIndex (2,4,9),true,(27199/250000)⟩⟩, .regular ⟨.polynomial 8,[244, 0, 12, 2, 195],⟨areaIndex (1,4,9),true,(111379/500000)⟩⟩,
   .regular ⟨.polynomial 42,[235, 23, 233, 222, 201],⟨areaIndex (4,5,8),true,(47009/500000)⟩⟩, .regular ⟨.polynomial 9,[246, 207, 234, 53, 19],⟨areaIndex (1,4,8),true,(153233/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(153233/1000000)⟩, ⟨areaIndex (4,5,8),true,(47009/500000)⟩, ⟨areaIndex (1,4,9),true,(111379/500000)⟩,
   ⟨areaIndex (2,4,9),true,(27199/250000)⟩, ⟨areaIndex (2,5,9),true,(101511/1000000)⟩, ⟨areaIndex (1,2,4),true,(82687/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4749/50000)⟩, ⟨areaIndex (0,1,9),true,(157543/1000000)⟩, ⟨areaIndex (4,5,7),true,(305037/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(279691/1000000)⟩, ⟨areaIndex (4,7,9),false,(472491/1000000)⟩, ⟨areaIndex (0,4,7),true,(157323/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[16, 208, 235, 31, 20],⟨areaIndex (2,4,8),true,(173441/1000000)⟩⟩, .regular ⟨.polynomial 12,[236, 31, 16, 209, 21],⟨areaIndex (4,8,9),true,(90147/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 38, 232, 33, 12],⟨areaIndex (0,2,7),true,(113561/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 6, 18, 229, 46],⟨areaIndex (0,2,9),true,(12991/125000)⟩⟩,
   .regular ⟨.polynomial 16,[212, 11, 225, 19, 4, 234, 39],⟨areaIndex (1,4,7),true,(159009/1000000)⟩⟩, .regular ⟨.polynomial 17,[225, 57, 14, 29, 224, 0, 190],⟨areaIndex (1,3,7),true,(124567/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[254, 36, 232, 17, 2, 1, 29],⟨areaIndex (0,1,9),true,(162297/1000000)⟩⟩, .regular ⟨.polynomial 19,[255, 15, 12, 240, 254, 222, 205],⟨areaIndex (1,5,7),true,(30709/250000)⟩⟩,
   .regular ⟨.polynomial 20,[256, 216, 13, 26, 24, 229, 211],⟨areaIndex (2,7,8),true,(115237/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 27, 24, 230, 2, 217, 212],⟨areaIndex (7,8,9),true,(133709/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[213, 21, 5],⟨areaIndex (0,1,7),false,(45241/125000)⟩⟩, .regular ⟨.polynomial 23,[214, 246, 11],⟨areaIndex (0,1,8),false,(11787/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(11787/20000)⟩, ⟨areaIndex (0,1,7),false,(45241/125000)⟩, ⟨areaIndex (7,8,9),true,(133709/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(115237/1000000)⟩, ⟨areaIndex (1,5,7),true,(30709/250000)⟩, ⟨areaIndex (0,1,9),true,(162297/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(124567/1000000)⟩, ⟨areaIndex (1,4,7),true,(159009/1000000)⟩, ⟨areaIndex (0,2,9),true,(12991/125000)⟩,
   ⟨areaIndex (0,2,7),true,(113561/1000000)⟩, ⟨areaIndex (4,8,9),true,(90147/500000)⟩, ⟨areaIndex (2,4,8),true,(173441/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[1, 242, 40],⟨areaIndex (0,1,9),false,(750723/1000000)⟩⟩, .regular ⟨.polynomial 25,[211, 28, 197],⟨areaIndex (0,2,9),false,(57083/125000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 36, 33],⟨areaIndex (0,4,5),false,(673179/1000000)⟩⟩, .regular ⟨.polynomial 45,[52, 10, 38],⟨areaIndex (1,2,4),false,(729029/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 44, 26],⟨areaIndex (1,4,9),false,(795277/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 238, 55],⟨areaIndex (1,5,8),true,(167091/500000)⟩⟩,
   .regular ⟨.polynomial 47,[231, 229, 19],⟨areaIndex (3,4,5),true,(140009/500000)⟩⟩, .regular ⟨.polynomial 48,[20, 227, 57],⟨areaIndex (4,5,7),true,(76341/250000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [9, 57] ⟨areaIndex (0,1,2),false,(324433/500000)⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,5),false,(359991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[226, 16, 261, 152, 254, 4, 233],⟨areaIndex (5,7,8),true,(59237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[226, 18, 34, 153, 2, 7],⟨areaIndex (1,2,7),false,(439253/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(439253/1000000)⟩, ⟨areaIndex (5,7,8),true,(59237/500000)⟩, ⟨areaIndex (2,3,5),false,(359991/500000)⟩,
   ⟨areaIndex (0,1,2),false,(324433/500000)⟩, ⟨areaIndex (4,5,7),true,(76341/250000)⟩, ⟨areaIndex (3,4,5),true,(140009/500000)⟩,
   ⟨areaIndex (1,5,8),true,(167091/500000)⟩, ⟨areaIndex (1,4,9),false,(795277/1000000)⟩, ⟨areaIndex (1,2,4),false,(729029/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(673179/1000000)⟩, ⟨areaIndex (0,2,9),false,(57083/125000)⟩, ⟨areaIndex (0,1,9),false,(750723/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[227, 19, 35, 154, 20, 250, 27],⟨areaIndex (2,7,9),true,(24509/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[228, 25, 260, 38, 18, 219],⟨areaIndex (0,8,9),false,(75339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[229, 26, 261, 39, 272, 215],⟨areaIndex (1,5,8),false,(9449/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[230, 27, 262, 40, 264, 251],⟨areaIndex (4,5,8),true,(11787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[16, 249, 46, 158, 230, 54],⟨areaIndex (0,5,7),false,(443307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[17, 250, 47, 159, 45, 34, 28],⟨areaIndex (2,4,7),true,(63507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[18, 251, 48, 160, 45, 32, 28],⟨areaIndex (4,7,9),true,(276451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[229, 1, 42, 28, 229],⟨areaIndex (0,4,7),false,(128497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[230, 2, 43, 29, 19, 258, 15],⟨areaIndex (1,7,9),false,(232701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[231, 3, 44, 30, 45, 251, 245],⟨areaIndex (3,7,9),true,(16653/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[2, 242, 52, 269, 19, 5],⟨areaIndex (0,5,8),false,(509783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[3, 243, 53, 270, 282, 30],⟨areaIndex (1,4,8),true,(154341/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(154341/1000000)⟩, ⟨areaIndex (0,5,8),false,(509783/1000000)⟩, ⟨areaIndex (3,7,9),true,(16653/100000)⟩,
   ⟨areaIndex (1,7,9),false,(232701/500000)⟩, ⟨areaIndex (0,4,7),false,(128497/250000)⟩, ⟨areaIndex (4,7,9),true,(276451/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(63507/250000)⟩, ⟨areaIndex (0,5,7),false,(443307/1000000)⟩, ⟨areaIndex (4,5,8),true,(11787/125000)⟩,
   ⟨areaIndex (1,5,8),false,(9449/15625)⟩, ⟨areaIndex (0,8,9),false,(75339/125000)⟩, ⟨areaIndex (2,7,9),true,(24509/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[230, 5, 266, 47, 284, 41, 262],⟨areaIndex (1,2,7),true,(100647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[231, 6, 267, 48, 235, 40],⟨areaIndex (2,4,7),false,(43437/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[11, 15, 259, 30, 240, 3],⟨areaIndex (0,5,7),false,(437413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 16, 260, 31, 268, 258, 56],⟨areaIndex (2,3,7),true,(161151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[225, 20, 255, 10, 238, 277],⟨areaIndex (0,4,7),false,(507751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[226, 21, 256, 11, 226],⟨areaIndex (4,5,7),false,(534549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[224, 14, 253, 255, 281, 53, 275],⟨areaIndex (0,7,8),true,(128773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 20, 251, 15, 263, 262, 3],⟨areaIndex (2,3,8),true,(89543/500000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 252],⟨areaIndex (0,2,4),true,(715087/1000000)⟩⟩, .regular ⟨.polynomial 30,[253, 35],⟨areaIndex (0,4,9),true,(733559/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 254],⟨areaIndex (2,4,5),true,(715087/1000000)⟩⟩, .regular ⟨.polynomial 33,[177, 4, 268],⟨areaIndex (0,1,8),true,(189087/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(189087/500000)⟩, ⟨areaIndex (2,4,5),true,(715087/1000000)⟩, ⟨areaIndex (0,4,9),true,(733559/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(715087/1000000)⟩, ⟨areaIndex (2,3,8),true,(89543/500000)⟩, ⟨areaIndex (0,7,8),true,(128773/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(534549/1000000)⟩, ⟨areaIndex (0,4,7),false,(507751/1000000)⟩, ⟨areaIndex (2,3,7),true,(161151/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(437413/1000000)⟩, ⟨areaIndex (2,4,7),false,(43437/100000)⟩, ⟨areaIndex (1,2,7),true,(100647/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[45, 287, 8],⟨areaIndex (0,2,3),true,(11491/31250)⟩⟩, .regular ⟨.polynomial 34,[288, 279, 15],⟨areaIndex (0,3,9),true,(35253/100000)⟩⟩,
   .regular ⟨.polynomial 35,[285, 7, 258],⟨areaIndex (0,4,7),true,(314773/1000000)⟩⟩, .regular ⟨.polynomial 40,[245, 0, 281],⟨areaIndex (4,7,9),false,(118091/250000)⟩⟩,
   .regular ⟨.polynomial 49,[265, 263, 24],⟨areaIndex (3,4,5),true,(35037/125000)⟩⟩, .regular ⟨.polynomial 36,[25, 261, 30],⟨areaIndex (4,5,7),true,(30577/100000)⟩⟩,
   .regular ⟨.polynomial 41,[302, 278, 300, 59, 257],⟨areaIndex (1,2,5),true,(95647/1000000)⟩⟩, .regular ⟨.polynomial 54,[303, 273, 6, 281, 41],⟨areaIndex (1,2,3),true,(1466/15625)⟩⟩,
   .regular ⟨.polynomial 6,[304, 59, 11, 282, 42],⟨areaIndex (1,2,4),true,(20973/125000)⟩⟩, .regular ⟨.polynomial 37,[2, 60, 283, 10, 41],⟨areaIndex (2,5,9),true,(21099/200000)⟩⟩,
   .regular ⟨.polynomial 38,[278, 0, 276, 11, 36],⟨areaIndex (2,4,9),true,(109719/1000000)⟩⟩, .regular ⟨.polynomial 8,[306, 0, 13, 2, 257],⟨areaIndex (1,4,9),true,(112993/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(112993/500000)⟩, ⟨areaIndex (2,4,9),true,(109719/1000000)⟩, ⟨areaIndex (2,5,9),true,(21099/200000)⟩,
   ⟨areaIndex (1,2,4),true,(20973/125000)⟩, ⟨areaIndex (1,2,3),true,(1466/15625)⟩, ⟨areaIndex (1,2,5),true,(95647/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30577/100000)⟩, ⟨areaIndex (3,4,5),true,(35037/125000)⟩, ⟨areaIndex (4,7,9),false,(118091/250000)⟩,
   ⟨areaIndex (0,4,7),true,(314773/1000000)⟩, ⟨areaIndex (0,3,9),true,(35253/100000)⟩, ⟨areaIndex (0,2,3),true,(11491/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[297, 24, 295, 284, 263],⟨areaIndex (4,5,8),true,(94419/1000000)⟩⟩, .regular ⟨.polynomial 9,[308, 269, 296, 56, 20],⟨areaIndex (1,4,8),true,(156237/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 270, 297, 32, 21],⟨areaIndex (2,4,8),true,(177503/1000000)⟩⟩, .regular ⟨.polynomial 12,[298, 32, 17, 271, 22],⟨areaIndex (4,8,9),true,(92497/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 39, 294, 34, 12],⟨areaIndex (0,2,7),true,(57671/500000)⟩⟩, .regular ⟨.polynomial 13,[58, 6, 19, 291, 48],⟨areaIndex (0,2,9),true,(108173/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[274, 59, 287, 20, 4, 296, 40],⟨areaIndex (1,4,7),true,(8117/50000)⟩⟩, .regular ⟨.polynomial 17,[287, 59, 14, 30, 286, 0, 252],⟨areaIndex (1,3,7),true,(126539/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[316, 37, 294, 17, 2, 1, 30],⟨areaIndex (0,1,9),true,(167011/1000000)⟩⟩, .regular ⟨.polynomial 19,[317, 15, 12, 302, 316, 284, 267],⟨areaIndex (1,5,7),true,(3849/31250)⟩⟩,
   .regular ⟨.polynomial 20,[318, 278, 13, 27, 25, 291, 273],⟨areaIndex (2,7,8),true,(115797/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 28, 25, 292, 2, 279, 274],⟨areaIndex (7,8,9),true,(6753/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(6753/50000)⟩, ⟨areaIndex (2,7,8),true,(115797/1000000)⟩, ⟨areaIndex (1,5,7),true,(3849/31250)⟩,
   ⟨areaIndex (0,1,9),true,(167011/1000000)⟩, ⟨areaIndex (1,3,7),true,(126539/1000000)⟩, ⟨areaIndex (1,4,7),true,(8117/50000)⟩,
   ⟨areaIndex (0,2,9),true,(108173/1000000)⟩, ⟨areaIndex (0,2,7),true,(57671/500000)⟩, ⟨areaIndex (4,8,9),true,(92497/500000)⟩,
   ⟨areaIndex (2,4,8),true,(177503/1000000)⟩, ⟨areaIndex (1,4,8),true,(156237/1000000)⟩, ⟨areaIndex (4,5,8),true,(94419/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[275, 21, 5],⟨areaIndex (0,1,7),false,(35847/100000)⟩⟩, .regular ⟨.polynomial 23,[276, 308, 11],⟨areaIndex (0,1,8),false,(293173/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 304, 41],⟨areaIndex (0,1,9),false,(91359/125000)⟩⟩, .regular ⟨.polynomial 25,[273, 29, 259],⟨areaIndex (0,2,9),false,(227009/500000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 33, 5],⟨areaIndex (0,2,8),true,(44989/125000)⟩⟩, .regular ⟨.polynomial 44,[26, 38, 35],⟨areaIndex (0,4,5),false,(657189/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[54, 11, 40],⟨areaIndex (1,2,4),false,(711283/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 46, 27],⟨areaIndex (1,4,9),false,(387713/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 301, 57],⟨areaIndex (1,5,8),true,(167321/500000)⟩⟩, .regular ⟨.polynomial 47,[294, 292, 20],⟨areaIndex (3,4,5),true,(280419/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 290, 59],⟨areaIndex (4,5,7),true,(305893/1000000)⟩⟩, .support 52 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [10, 59] ⟨areaIndex (0,1,2),false,(628209/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(628209/1000000)⟩, ⟨areaIndex (4,5,7),true,(305893/1000000)⟩, ⟨areaIndex (3,4,5),true,(280419/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(167321/500000)⟩, ⟨areaIndex (1,4,9),false,(387713/500000)⟩, ⟨areaIndex (1,2,4),false,(711283/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(657189/1000000)⟩, ⟨areaIndex (0,2,8),true,(44989/125000)⟩, ⟨areaIndex (0,2,9),false,(227009/500000)⟩,
   ⟨areaIndex (0,1,9),false,(91359/125000)⟩, ⟨areaIndex (0,1,8),false,(293173/500000)⟩, ⟨areaIndex (0,1,7),false,(35847/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,5),false,(719581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[289, 17, 324, 215, 317, 4, 296],⟨areaIndex (5,7,8),true,(118523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[289, 19, 35, 216, 2, 7],⟨areaIndex (1,2,7),false,(106799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[290, 20, 36, 217, 21, 313, 28],⟨areaIndex (2,7,9),true,(99077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[291, 26, 323, 40, 334, 277],⟨areaIndex (1,5,8),false,(37577/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[292, 27, 324, 41, 326, 313],⟨areaIndex (4,5,8),true,(9463/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[16, 311, 47, 220, 292, 55],⟨areaIndex (0,5,7),false,(434313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[17, 312, 48, 221, 46, 34, 28],⟨areaIndex (2,4,7),true,(257183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[18, 313, 49, 222, 46, 32, 28],⟨areaIndex (4,7,9),true,(70251/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[291, 1, 42, 28, 18, 319, 13],⟨areaIndex (1,7,9),false,(452351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[292, 2, 43, 29, 44, 312, 306],⟨areaIndex (3,7,9),true,(21089/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[293, 32, 330, 18, 29, 289],⟨areaIndex (0,8,9),false,(119733/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(119733/200000)⟩, ⟨areaIndex (3,7,9),true,(21089/125000)⟩, ⟨areaIndex (1,7,9),false,(452351/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(70251/250000)⟩, ⟨areaIndex (2,4,7),true,(257183/1000000)⟩, ⟨areaIndex (0,5,7),false,(434313/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(9463/100000)⟩, ⟨areaIndex (1,5,8),false,(37577/62500)⟩, ⟨areaIndex (2,7,9),true,(99077/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(106799/250000)⟩, ⟨areaIndex (5,7,8),true,(118523/1000000)⟩, ⟨areaIndex (2,3,5),false,(719581/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[55, 304, 53, 331, 18, 5],⟨areaIndex (0,5,8),false,(123999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[56, 305, 54, 332, 344, 30],⟨areaIndex (1,4,8),true,(156847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[292, 5, 328, 47, 346, 41, 324],⟨areaIndex (1,2,7),true,(50451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[293, 6, 329, 48, 297, 40],⟨areaIndex (2,4,7),false,(433897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[11, 14, 321, 30, 302, 3],⟨areaIndex (0,5,7),false,(434107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 15, 322, 31, 45, 320, 57],⟨areaIndex (2,3,7),true,(162329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[287, 19, 317, 10, 300, 339],⟨areaIndex (0,4,7),false,(63033/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[288, 20, 318, 11, 288],⟨areaIndex (4,5,7),false,(265697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[286, 14, 315, 317, 343, 53, 337],⟨areaIndex (0,7,8),true,(128793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 19, 313, 15, 325, 324, 3],⟨areaIndex (2,3,8),true,(179683/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 314],⟨areaIndex (0,2,4),true,(715647/1000000)⟩⟩, .regular ⟨.polynomial 30,[315, 35],⟨areaIndex (0,4,9),true,(73491/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(73491/100000)⟩, ⟨areaIndex (0,2,4),true,(715647/1000000)⟩, ⟨areaIndex (2,3,8),true,(179683/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128793/1000000)⟩, ⟨areaIndex (4,5,7),false,(265697/500000)⟩, ⟨areaIndex (0,4,7),false,(63033/125000)⟩,
   ⟨areaIndex (2,3,7),true,(162329/1000000)⟩, ⟨areaIndex (0,5,7),false,(434107/1000000)⟩, ⟨areaIndex (2,4,7),false,(433897/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50451/500000)⟩, ⟨areaIndex (1,4,8),true,(156847/1000000)⟩, ⟨areaIndex (0,5,8),false,(123999/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[37, 316],⟨areaIndex (2,4,5),true,(715647/1000000)⟩⟩, .regular ⟨.polynomial 33,[239, 4, 330],⟨areaIndex (0,1,8),true,(189097/500000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 349, 8],⟨areaIndex (0,2,3),true,(370671/1000000)⟩⟩, .regular ⟨.polynomial 34,[350, 341, 16],⟨areaIndex (0,3,9),true,(44339/125000)⟩⟩,
   .regular ⟨.polynomial 35,[347, 7, 320],⟨areaIndex (0,4,7),true,(314793/1000000)⟩⟩, .regular ⟨.polynomial 40,[307, 0, 343],⟨areaIndex (4,7,9),false,(59043/125000)⟩⟩,
   .regular ⟨.polynomial 49,[327, 325, 24],⟨areaIndex (3,4,5),true,(28063/100000)⟩⟩, .regular ⟨.polynomial 36,[25, 323, 29],⟨areaIndex (4,5,7),true,(306153/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[364, 340, 362, 59, 319],⟨areaIndex (1,2,5),true,(23979/250000)⟩⟩, .regular ⟨.polynomial 54,[365, 335, 6, 343, 41],⟨areaIndex (1,2,3),true,(94977/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[366, 59, 11, 344, 42],⟨areaIndex (1,2,4),true,(84533/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 60, 345, 10, 40],⟨areaIndex (2,5,9),true,(54183/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(54183/500000)⟩, ⟨areaIndex (1,2,4),true,(84533/500000)⟩, ⟨areaIndex (1,2,3),true,(94977/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(23979/250000)⟩, ⟨areaIndex (4,5,7),true,(306153/1000000)⟩, ⟨areaIndex (3,4,5),true,(28063/100000)⟩,
   ⟨areaIndex (4,7,9),false,(59043/125000)⟩, ⟨areaIndex (0,4,7),true,(314793/1000000)⟩, ⟨areaIndex (0,3,9),true,(44339/125000)⟩,
   ⟨areaIndex (0,2,3),true,(370671/1000000)⟩, ⟨areaIndex (0,1,8),true,(189097/500000)⟩, ⟨areaIndex (2,4,5),true,(715647/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[340, 0, 338, 11, 35],⟨areaIndex (2,4,9),true,(4413/40000)⟩⟩, .regular ⟨.polynomial 8,[368, 0, 13, 2, 319],⟨areaIndex (1,4,9),true,(227789/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[359, 24, 357, 346, 325],⟨areaIndex (4,5,8),true,(47349/500000)⟩⟩, .regular ⟨.polynomial 9,[370, 331, 358, 56, 20],⟨areaIndex (1,4,8),true,(39483/250000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 332, 359, 32, 21],⟨areaIndex (2,4,8),true,(22427/125000)⟩⟩, .regular ⟨.polynomial 12,[360, 32, 17, 333, 22],⟨areaIndex (4,8,9),true,(93681/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 38, 356, 34, 12],⟨areaIndex (0,2,7),true,(58333/500000)⟩⟩, .regular ⟨.polynomial 13,[58, 6, 19, 353, 47],⟨areaIndex (0,2,9),true,(55951/500000)⟩⟩,
   .regular ⟨.polynomial 16,[336, 59, 349, 20, 4, 358, 32],⟨areaIndex (1,4,7),true,(164643/1000000)⟩⟩, .regular ⟨.polynomial 17,[349, 59, 14, 30, 348, 0, 314],⟨areaIndex (1,3,7),true,(12781/100000)⟩⟩,
   .regular ⟨.polynomial 51,[378, 37, 356, 17, 2, 1, 30],⟨areaIndex (0,1,9),true,(85081/500000)⟩⟩, .regular ⟨.polynomial 19,[379, 15, 12, 364, 378, 346, 329],⟨areaIndex (1,5,7),true,(7709/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(7709/62500)⟩, ⟨areaIndex (0,1,9),true,(85081/500000)⟩, ⟨areaIndex (1,3,7),true,(12781/100000)⟩,
   ⟨areaIndex (1,4,7),true,(164643/1000000)⟩, ⟨areaIndex (0,2,9),true,(55951/500000)⟩, ⟨areaIndex (0,2,7),true,(58333/500000)⟩,
   ⟨areaIndex (4,8,9),true,(93681/500000)⟩, ⟨areaIndex (2,4,8),true,(22427/125000)⟩, ⟨areaIndex (1,4,8),true,(39483/250000)⟩,
   ⟨areaIndex (4,5,8),true,(47349/500000)⟩, ⟨areaIndex (1,4,9),true,(227789/1000000)⟩, ⟨areaIndex (2,4,9),true,(4413/40000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[380, 340, 13, 27, 25, 353, 335],⟨areaIndex (2,7,8),true,(116061/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 28, 25, 354, 2, 341, 336],⟨areaIndex (7,8,9),true,(33961/250000)⟩⟩,
   .regular ⟨.polynomial 39,[337, 21, 5],⟨areaIndex (0,1,7),false,(356147/1000000)⟩⟩, .regular ⟨.polynomial 23,[338, 370, 11],⟨areaIndex (0,1,8),false,(584651/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 366, 42],⟨areaIndex (0,1,9),false,(357749/500000)⟩⟩, .regular ⟨.polynomial 25,[335, 29, 321],⟨areaIndex (0,2,9),false,(452667/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 33, 5],⟨areaIndex (0,2,8),true,(4519/12500)⟩⟩, .regular ⟨.polynomial 44,[26, 38, 35],⟨areaIndex (0,4,5),false,(162677/250000)⟩⟩,
   .regular ⟨.polynomial 45,[53, 11, 40],⟨areaIndex (1,2,4),false,(13929/20000)⟩⟩, .regular ⟨.polynomial 46,[12, 47, 27],⟨areaIndex (1,4,9),false,(190013/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 363, 56],⟨areaIndex (1,5,8),true,(334867/1000000)⟩⟩, .regular ⟨.polynomial 47,[356, 354, 20],⟨areaIndex (3,4,5),true,(140349/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(140349/500000)⟩, ⟨areaIndex (1,5,8),true,(334867/1000000)⟩, ⟨areaIndex (1,4,9),false,(190013/250000)⟩,
   ⟨areaIndex (1,2,4),false,(13929/20000)⟩, ⟨areaIndex (0,4,5),false,(162677/250000)⟩, ⟨areaIndex (0,2,8),true,(4519/12500)⟩,
   ⟨areaIndex (0,2,9),false,(452667/1000000)⟩, ⟨areaIndex (0,1,9),false,(357749/500000)⟩, ⟨areaIndex (0,1,8),false,(584651/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(356147/1000000)⟩, ⟨areaIndex (7,8,9),true,(33961/250000)⟩, ⟨areaIndex (2,7,8),true,(116061/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 48,[21, 352, 58],⟨areaIndex (4,5,7),true,(306221/1000000)⟩⟩, .support 52 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [10, 58] ⟨areaIndex (0,1,2),false,(152877/250000)⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,5),false,(359651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[351, 17, 386, 277, 379, 4, 358],⟨areaIndex (5,7,8),true,(118547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[351, 19, 35, 278, 2, 7],⟨areaIndex (1,2,7),false,(417337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[352, 20, 36, 279, 21, 375, 28],⟨areaIndex (2,7,9),true,(99967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[353, 26, 385, 40, 396, 339],⟨areaIndex (1,5,8),false,(119851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[354, 27, 386, 41, 388, 375],⟨areaIndex (4,5,8),true,(94819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[16, 373, 47, 282, 354, 55],⟨areaIndex (0,5,7),false,(430379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[17, 374, 48, 283, 46, 34, 28],⟨areaIndex (2,4,7),true,(129389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[18, 375, 49, 284, 46, 32, 28],⟨areaIndex (4,7,9),true,(56673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[353, 1, 42, 28, 18, 381, 13],⟨areaIndex (1,7,9),false,(442367/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(442367/1000000)⟩, ⟨areaIndex (4,7,9),true,(56673/200000)⟩, ⟨areaIndex (2,4,7),true,(129389/500000)⟩,
   ⟨areaIndex (0,5,7),false,(430379/1000000)⟩, ⟨areaIndex (4,5,8),true,(94819/1000000)⟩, ⟨areaIndex (1,5,8),false,(119851/200000)⟩,
   ⟨areaIndex (2,7,9),true,(99967/1000000)⟩, ⟨areaIndex (1,2,7),false,(417337/1000000)⟩, ⟨areaIndex (5,7,8),true,(118547/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(359651/500000)⟩, ⟨areaIndex (0,1,2),false,(152877/250000)⟩, ⟨areaIndex (4,5,7),true,(306221/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[354, 2, 43, 29, 44, 374, 368],⟨areaIndex (3,7,9),true,(84911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[355, 32, 392, 18, 29, 351],⟨areaIndex (0,8,9),false,(298181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[55, 366, 53, 393, 18, 5],⟨areaIndex (0,5,8),false,(245033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[56, 367, 54, 394, 406, 30],⟨areaIndex (1,4,8),true,(158357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[354, 5, 390, 47, 408, 41, 386],⟨areaIndex (1,2,7),true,(101037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[355, 6, 391, 48, 359, 40],⟨areaIndex (2,4,7),false,(216829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 14, 383, 30, 44, 381, 56],⟨areaIndex (2,3,7),true,(2043/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[348, 18, 378, 9, 361, 400],⟨areaIndex (0,4,7),false,(201/400)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[349, 19, 379, 10, 349],⟨areaIndex (4,5,7),false,(529799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[347, 13, 376, 378, 404, 52, 398],⟨areaIndex (0,7,8),true,(32199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 18, 374, 14, 386, 385, 3],⟨areaIndex (2,3,8),true,(90041/500000)⟩⟩, .regular ⟨.polynomial 29,[34, 375],⟨areaIndex (0,2,4),true,(715911/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(715911/1000000)⟩, ⟨areaIndex (2,3,8),true,(90041/500000)⟩, ⟨areaIndex (0,7,8),true,(32199/250000)⟩,
   ⟨areaIndex (4,5,7),false,(529799/1000000)⟩, ⟨areaIndex (0,4,7),false,(201/400)⟩, ⟨areaIndex (2,3,7),true,(2043/12500)⟩,
   ⟨areaIndex (2,4,7),false,(216829/500000)⟩, ⟨areaIndex (1,2,7),true,(101037/1000000)⟩, ⟨areaIndex (1,4,8),true,(158357/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(245033/500000)⟩, ⟨areaIndex (0,8,9),false,(298181/500000)⟩, ⟨areaIndex (3,7,9),true,(84911/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[376, 34],⟨areaIndex (0,4,9),true,(367847/500000)⟩⟩, .regular ⟨.polynomial 31,[36, 377],⟨areaIndex (2,4,5),true,(715911/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[300, 4, 391],⟨areaIndex (0,1,8),true,(378197/1000000)⟩⟩, .regular ⟨.polynomial 53,[44, 410, 8],⟨areaIndex (0,2,3),true,(186553/500000)⟩⟩,
   .regular ⟨.polynomial 34,[411, 402, 15],⟨areaIndex (0,3,9),true,(177911/500000)⟩⟩, .regular ⟨.polynomial 35,[408, 7, 381],⟨areaIndex (0,4,7),true,(78699/250000)⟩⟩,
   .regular ⟨.polynomial 40,[368, 0, 404],⟨areaIndex (4,7,9),false,(472341/1000000)⟩⟩, .regular ⟨.polynomial 49,[388, 386, 23],⟨areaIndex (3,4,5),true,(280819/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 384, 28],⟨areaIndex (4,5,7),true,(153183/500000)⟩⟩, .regular ⟨.polynomial 41,[425, 401, 423, 58, 380],⟨areaIndex (1,2,5),true,(48029/500000)⟩⟩,
   .regular ⟨.polynomial 54,[426, 396, 6, 404, 40],⟨areaIndex (1,2,3),true,(95761/1000000)⟩⟩, .regular ⟨.polynomial 6,[427, 58, 11, 405, 41],⟨areaIndex (1,2,4),true,(169749/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(169749/1000000)⟩, ⟨areaIndex (1,2,3),true,(95761/1000000)⟩, ⟨areaIndex (1,2,5),true,(48029/500000)⟩,
   ⟨areaIndex (4,5,7),true,(153183/500000)⟩, ⟨areaIndex (3,4,5),true,(280819/1000000)⟩, ⟨areaIndex (4,7,9),false,(472341/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(78699/250000)⟩, ⟨areaIndex (0,3,9),true,(177911/500000)⟩, ⟨areaIndex (0,2,3),true,(186553/500000)⟩,
   ⟨areaIndex (0,1,8),true,(378197/1000000)⟩, ⟨areaIndex (2,4,5),true,(715911/1000000)⟩, ⟨areaIndex (0,4,9),true,(367847/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 37,[2, 59, 406, 10, 39],⟨areaIndex (2,5,9),true,(22163/200000)⟩⟩, .regular ⟨.polynomial 38,[401, 0, 399, 11, 34],⟨areaIndex (2,4,9),true,(22161/200000)⟩⟩,
   .regular ⟨.polynomial 8,[429, 0, 13, 2, 380],⟨areaIndex (1,4,9),true,(228887/1000000)⟩⟩, .regular ⟨.polynomial 42,[420, 23, 418, 407, 386],⟨areaIndex (4,5,8),true,(47433/500000)⟩⟩,
   .regular ⟨.polynomial 9,[431, 392, 419, 55, 20],⟨areaIndex (1,4,8),true,(158913/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 393, 420, 31, 21],⟨areaIndex (2,4,8),true,(18039/100000)⟩⟩,
   .regular ⟨.polynomial 12,[421, 31, 17, 394, 22],⟨areaIndex (4,8,9),true,(188601/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 37, 417, 33, 12],⟨areaIndex (0,2,7),true,(4703/40000)⟩⟩,
   .regular ⟨.polynomial 13,[57, 6, 19, 414, 46],⟨areaIndex (0,2,9),true,(57413/500000)⟩⟩, .regular ⟨.polynomial 16,[397, 58, 410, 20, 4, 419, 31],⟨areaIndex (1,4,7),true,(33209/200000)⟩⟩,
   .regular ⟨.polynomial 17,[410, 58, 14, 29, 409, 0, 375],⟨areaIndex (1,3,7),true,(128573/1000000)⟩⟩, .regular ⟨.polynomial 51,[439, 36, 417, 17, 2, 1, 29],⟨areaIndex (0,1,9),true,(43061/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(43061/250000)⟩, ⟨areaIndex (1,3,7),true,(128573/1000000)⟩, ⟨areaIndex (1,4,7),true,(33209/200000)⟩,
   ⟨areaIndex (0,2,9),true,(57413/500000)⟩, ⟨areaIndex (0,2,7),true,(4703/40000)⟩, ⟨areaIndex (4,8,9),true,(188601/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(18039/100000)⟩, ⟨areaIndex (1,4,8),true,(158913/1000000)⟩, ⟨areaIndex (4,5,8),true,(47433/500000)⟩,
   ⟨areaIndex (1,4,9),true,(228887/1000000)⟩, ⟨areaIndex (2,4,9),true,(22161/200000)⟩, ⟨areaIndex (2,5,9),true,(22163/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 19,[440, 15, 12, 425, 439, 407, 390],⟨areaIndex (1,5,7),true,(61719/500000)⟩⟩, .regular ⟨.polynomial 20,[441, 401, 13, 27, 25, 414, 396],⟨areaIndex (2,7,8),true,(29049/250000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 28, 25, 415, 2, 402, 397],⟨areaIndex (7,8,9),true,(136333/1000000)⟩⟩, .regular ⟨.polynomial 39,[398, 21, 5],⟨areaIndex (0,1,7),false,(177371/500000)⟩⟩,
   .regular ⟨.polynomial 23,[399, 431, 11],⟨areaIndex (0,1,8),false,(58367/100000)⟩⟩, .regular ⟨.polynomial 43,[1, 427, 41],⟨areaIndex (0,1,9),false,(704109/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[396, 29, 382],⟨areaIndex (0,2,9),false,(451883/1000000)⟩⟩, .regular ⟨.polynomial 55,[11, 33, 5],⟨areaIndex (0,2,8),true,(362567/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 47, 35],⟨areaIndex (0,4,5),false,(322691/500000)⟩⟩, .regular ⟨.polynomial 45,[52, 11, 39],⟨areaIndex (1,2,4),false,(13699/20000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 46, 27],⟨areaIndex (1,4,9),false,(748663/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 424, 55],⟨areaIndex (1,5,8),true,(66997/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(66997/200000)⟩, ⟨areaIndex (1,4,9),false,(748663/1000000)⟩, ⟨areaIndex (1,2,4),false,(13699/20000)⟩,
   ⟨areaIndex (0,4,5),false,(322691/500000)⟩, ⟨areaIndex (0,2,8),true,(362567/1000000)⟩, ⟨areaIndex (0,2,9),false,(451883/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(704109/1000000)⟩, ⟨areaIndex (0,1,8),false,(58367/100000)⟩, ⟨areaIndex (0,1,7),false,(177371/500000)⟩,
   ⟨areaIndex (7,8,9),true,(136333/1000000)⟩, ⟨areaIndex (2,7,8),true,(29049/250000)⟩, ⟨areaIndex (1,5,7),true,(61719/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 47,[417, 415, 20],⟨areaIndex (3,4,5),true,(140433/500000)⟩⟩, .regular ⟨.polynomial 48,[21, 413, 57],⟨areaIndex (4,5,7),true,(306413/1000000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [10, 57] ⟨areaIndex (0,1,2),false,(29959/50000)⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,5),false,(359567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[412, 17, 447, 338, 440, 4, 419],⟨areaIndex (5,7,8),true,(118559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[412, 19, 35, 339, 2, 7],⟨areaIndex (1,2,7),false,(20493/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[413, 20, 36, 340, 21, 436, 28],⟨areaIndex (2,7,9),true,(100669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[414, 26, 446, 40, 415, 402],⟨areaIndex (1,3,8),false,(675897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[415, 27, 447, 41, 458, 401],⟨areaIndex (1,5,8),false,(598111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[416, 28, 448, 42, 450, 437],⟨areaIndex (4,5,8),true,(5933/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[17, 435, 48, 344, 416, 55],⟨areaIndex (0,5,7),false,(2679/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[18, 436, 49, 345, 47, 35, 29],⟨areaIndex (2,4,7),true,(259623/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(259623/1000000)⟩, ⟨areaIndex (0,5,7),false,(2679/6250)⟩, ⟨areaIndex (4,5,8),true,(5933/62500)⟩,
   ⟨areaIndex (1,5,8),false,(598111/1000000)⟩, ⟨areaIndex (1,3,8),false,(675897/1000000)⟩, ⟨areaIndex (2,7,9),true,(100669/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(20493/50000)⟩, ⟨areaIndex (5,7,8),true,(118559/1000000)⟩, ⟨areaIndex (2,3,5),false,(359567/500000)⟩,
   ⟨areaIndex (0,1,2),false,(29959/50000)⟩, ⟨areaIndex (4,5,7),true,(306413/1000000)⟩, ⟨areaIndex (3,4,5),true,(140433/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[19, 437, 50, 346, 47, 33, 29],⟨areaIndex (4,7,9),true,(142331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[415, 1, 43, 29, 19, 443, 14],⟨areaIndex (1,7,9),false,(434999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[416, 2, 44, 30, 45, 436, 430],⟨areaIndex (3,7,9),true,(213/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[417, 33, 454, 19, 30, 413],⟨areaIndex (0,8,9),false,(595081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[56, 428, 54, 455, 19, 5],⟨areaIndex (0,5,8),false,(19433/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[57, 429, 55, 456, 468, 31],⟨areaIndex (1,4,8),true,(39793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[416, 5, 452, 48, 470, 42, 448],⟨areaIndex (1,2,7),true,(101109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[417, 6, 453, 49, 421, 41],⟨areaIndex (2,4,7),false,(433483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, false⟩,[418, 7, 454, 50, 419, 405],⟨areaIndex (3,7,9),false,(112371/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 16, 446, 32, 46, 444, 58],⟨areaIndex (2,3,7),true,(164167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[411, 20, 441, 10, 424, 463],⟨areaIndex (0,4,7),false,(250783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[412, 21, 442, 11, 412],⟨areaIndex (4,5,7),false,(264477/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(264477/500000)⟩, ⟨areaIndex (0,4,7),false,(250783/500000)⟩, ⟨areaIndex (2,3,7),true,(164167/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(112371/250000)⟩, ⟨areaIndex (2,4,7),false,(433483/1000000)⟩, ⟨areaIndex (1,2,7),true,(101109/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39793/250000)⟩, ⟨areaIndex (0,5,8),false,(19433/40000)⟩, ⟨areaIndex (0,8,9),false,(595081/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(213/1250)⟩, ⟨areaIndex (1,7,9),false,(434999/1000000)⟩, ⟨areaIndex (4,7,9),true,(142331/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[410, 14, 439, 441, 467, 54, 461],⟨areaIndex (0,7,8),true,(128797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 20, 437, 15, 449, 448, 3],⟨areaIndex (2,3,8),true,(1127/6250)⟩⟩,
   .regular ⟨.polynomial 29,[36, 438],⟨areaIndex (0,2,4),true,(358023/500000)⟩⟩, .regular ⟨.polynomial 30,[439, 36],⟨areaIndex (0,4,9),true,(736183/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[38, 440],⟨areaIndex (2,4,5),true,(358023/500000)⟩⟩, .regular ⟨.polynomial 33,[363, 4, 454],⟨areaIndex (0,1,8),true,(189099/500000)⟩⟩,
   .regular ⟨.polynomial 53,[46, 473, 8],⟨areaIndex (0,2,3),true,(187371/500000)⟩⟩, .regular ⟨.polynomial 34,[474, 465, 16],⟨areaIndex (0,3,9),true,(891/2500)⟩⟩,
   .regular ⟨.polynomial 35,[471, 7, 444],⟨areaIndex (0,4,7),true,(314797/1000000)⟩⟩, .regular ⟨.polynomial 40,[431, 0, 467],⟨areaIndex (4,7,9),false,(23617/50000)⟩⟩,
   .regular ⟨.polynomial 49,[451, 449, 24],⟨areaIndex (3,4,5),true,(8779/31250)⟩⟩, .regular ⟨.polynomial 36,[25, 447, 30],⟨areaIndex (4,5,7),true,(306487/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(306487/1000000)⟩, ⟨areaIndex (3,4,5),true,(8779/31250)⟩, ⟨areaIndex (4,7,9),false,(23617/50000)⟩,
   ⟨areaIndex (0,4,7),true,(314797/1000000)⟩, ⟨areaIndex (0,3,9),true,(891/2500)⟩, ⟨areaIndex (0,2,3),true,(187371/500000)⟩,
   ⟨areaIndex (0,1,8),true,(189099/500000)⟩, ⟨areaIndex (2,4,5),true,(358023/500000)⟩, ⟨areaIndex (0,4,9),true,(736183/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(358023/500000)⟩, ⟨areaIndex (2,3,8),true,(1127/6250)⟩, ⟨areaIndex (0,7,8),true,(128797/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 41,[488, 464, 486, 60, 443],⟨areaIndex (1,2,5),true,(48067/500000)⟩⟩, .regular ⟨.polynomial 54,[489, 459, 6, 467, 42],⟨areaIndex (1,2,3),true,(96263/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[490, 60, 11, 468, 43],⟨areaIndex (1,2,4),true,(17017/100000)⟩⟩, .regular ⟨.polynomial 37,[2, 61, 469, 10, 41],⟨areaIndex (2,5,9),true,(112773/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[464, 0, 462, 11, 36],⟨areaIndex (2,4,9),true,(111171/1000000)⟩⟩, .regular ⟨.polynomial 8,[492, 0, 13, 2, 443],⟨areaIndex (1,4,9),true,(229621/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[483, 24, 481, 470, 449],⟨areaIndex (4,5,8),true,(94957/1000000)⟩⟩, .regular ⟨.polynomial 9,[494, 455, 482, 57, 20],⟨areaIndex (1,4,8),true,(39867/250000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 456, 483, 32, 21],⟨areaIndex (2,4,8),true,(180907/1000000)⟩⟩, .regular ⟨.polynomial 12,[484, 32, 17, 457, 22],⟨areaIndex (4,8,9),true,(47321/250000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 39, 480, 34, 12],⟨areaIndex (0,2,7),true,(118209/1000000)⟩⟩, .regular ⟨.polynomial 13,[59, 6, 19, 477, 48],⟨areaIndex (0,2,9),true,(58513/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(58513/500000)⟩, ⟨areaIndex (0,2,7),true,(118209/1000000)⟩, ⟨areaIndex (4,8,9),true,(47321/250000)⟩,
   ⟨areaIndex (2,4,8),true,(180907/1000000)⟩, ⟨areaIndex (1,4,8),true,(39867/250000)⟩, ⟨areaIndex (4,5,8),true,(94957/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(229621/1000000)⟩, ⟨areaIndex (2,4,9),true,(111171/1000000)⟩, ⟨areaIndex (2,5,9),true,(112773/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(17017/100000)⟩, ⟨areaIndex (1,2,3),true,(96263/1000000)⟩, ⟨areaIndex (1,2,5),true,(48067/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 16,[460, 60, 473, 20, 4, 482, 32],⟨areaIndex (1,4,7),true,(166891/1000000)⟩⟩, .regular ⟨.polynomial 17,[473, 60, 14, 30, 472, 0, 438],⟨areaIndex (1,3,7),true,(129027/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[502, 37, 480, 17, 2, 1, 30],⟨areaIndex (0,1,9),true,(173663/1000000)⟩⟩, .regular ⟨.polynomial 19,[503, 15, 12, 488, 502, 470, 453],⟨areaIndex (1,5,7),true,(24699/200000)⟩⟩,
   .regular ⟨.polynomial 20,[504, 464, 13, 27, 25, 477, 459],⟨areaIndex (2,7,8),true,(29069/250000)⟩⟩, .regular ⟨.polynomial 21,[11, 28, 25, 478, 2, 465, 460],⟨areaIndex (7,8,9),true,(136659/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[461, 21, 5],⟨areaIndex (0,1,7),false,(70779/200000)⟩⟩, .regular ⟨.polynomial 23,[462, 494, 11],⟨areaIndex (0,1,8),false,(116623/200000)⟩⟩,
   .regular ⟨.polynomial 23,[463, 26, 495],⟨areaIndex (1,4,8),false,(72877/200000)⟩⟩, .regular ⟨.polynomial 43,[2, 491, 43],⟨areaIndex (0,1,9),false,(347947/500000)⟩⟩,
   .regular ⟨.polynomial 25,[460, 30, 446],⟨areaIndex (0,2,9),false,(225697/500000)⟩⟩, .regular ⟨.polynomial 55,[12, 34, 6],⟨areaIndex (0,2,8),true,(181641/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(181641/500000)⟩, ⟨areaIndex (0,2,9),false,(225697/500000)⟩, ⟨areaIndex (0,1,9),false,(347947/500000)⟩,
   ⟨areaIndex (1,4,8),false,(72877/200000)⟩, ⟨areaIndex (0,1,8),false,(116623/200000)⟩, ⟨areaIndex (0,1,7),false,(70779/200000)⟩,
   ⟨areaIndex (7,8,9),true,(136659/1000000)⟩, ⟨areaIndex (2,7,8),true,(29069/250000)⟩, ⟨areaIndex (1,5,7),true,(24699/200000)⟩,
   ⟨areaIndex (0,1,9),true,(173663/1000000)⟩, ⟨areaIndex (1,3,7),true,(129027/1000000)⟩, ⟨areaIndex (1,4,7),true,(166891/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[27, 49, 36],⟨areaIndex (0,4,5),false,(642797/1000000)⟩⟩, .regular ⟨.polynomial 45,[55, 12, 41],⟨areaIndex (1,2,4),false,(169113/250000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 48, 28],⟨areaIndex (1,4,9),false,(23139/31250)⟩⟩, .regular ⟨.polynomial 27,[11, 488, 58],⟨areaIndex (1,5,8),true,(167527/500000)⟩⟩,
   .regular ⟨.polynomial 47,[481, 479, 21],⟨areaIndex (3,4,5),true,(280957/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 477, 60],⟨areaIndex (4,5,7),true,(76629/250000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [11, 60] ⟨areaIndex (0,1,2),false,(29523/50000)⟩, .regular ⟨.polynomial 56,[29],⟨areaIndex (1,2,5),true,(96263/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,5),false,(719043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[477, 19, 512, 403, 505, 5, 484],⟨areaIndex (5,7,8),true,(59283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[477, 21, 37, 404, 3, 8],⟨areaIndex (1,2,7),false,(404431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[478, 22, 38, 405, 23, 501, 30],⟨areaIndex (2,7,9),true,(101199/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(101199/1000000)⟩, ⟨areaIndex (1,2,7),false,(404431/1000000)⟩, ⟨areaIndex (5,7,8),true,(59283/500000)⟩,
   ⟨areaIndex (2,3,5),false,(719043/1000000)⟩, ⟨areaIndex (1,2,5),true,(96263/1000000)⟩, ⟨areaIndex (0,1,2),false,(29523/50000)⟩,
   ⟨areaIndex (4,5,7),true,(76629/250000)⟩, ⟨areaIndex (3,4,5),true,(280957/1000000)⟩, ⟨areaIndex (1,5,8),true,(167527/500000)⟩,
   ⟨areaIndex (1,4,9),false,(23139/31250)⟩, ⟨areaIndex (1,2,4),false,(169113/250000)⟩, ⟨areaIndex (0,4,5),false,(642797/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[479, 28, 511, 42, 522, 465],⟨areaIndex (1,5,8),false,(74683/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[480, 29, 512, 43, 514, 501],⟨areaIndex (4,5,8),true,(9499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[18, 499, 49, 408, 480, 57],⟨areaIndex (0,5,7),false,(427417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[19, 500, 50, 409, 48, 36, 30],⟨areaIndex (2,4,7),true,(26011/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[20, 501, 51, 410, 48, 34, 30],⟨areaIndex (4,7,9),true,(285417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[479, 1, 44, 30, 19, 507, 14],⟨areaIndex (1,7,9),false,(107423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[480, 2, 45, 31, 46, 500, 494],⟨areaIndex (3,7,9),true,(42679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[481, 34, 518, 19, 31, 477],⟨areaIndex (0,8,9),false,(594333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[57, 492, 55, 519, 19, 5],⟨areaIndex (0,5,8),false,(19347/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[58, 493, 56, 520, 532, 32],⟨areaIndex (1,4,8),true,(1277/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[480, 5, 516, 49, 534, 43, 512],⟨areaIndex (1,2,7),true,(50577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[481, 6, 517, 50, 485, 42],⟨areaIndex (2,4,7),false,(433351/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(433351/1000000)⟩, ⟨areaIndex (1,2,7),true,(50577/500000)⟩, ⟨areaIndex (1,4,8),true,(1277/8000)⟩,
   ⟨areaIndex (0,5,8),false,(19347/40000)⟩, ⟨areaIndex (0,8,9),false,(594333/1000000)⟩, ⟨areaIndex (3,7,9),true,(42679/250000)⟩,
   ⟨areaIndex (1,7,9),false,(107423/250000)⟩, ⟨areaIndex (4,7,9),true,(285417/1000000)⟩, ⟨areaIndex (2,4,7),true,(26011/100000)⟩,
   ⟨areaIndex (0,5,7),false,(427417/1000000)⟩, ⟨areaIndex (4,5,8),true,(9499/100000)⟩, ⟨areaIndex (1,5,8),false,(74683/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 14, 509, 32, 46, 507, 58],⟨areaIndex (2,3,7),true,(82309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[474, 19, 504, 9, 487, 526],⟨areaIndex (0,4,7),false,(125257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[475, 20, 505, 10, 475],⟨areaIndex (4,5,7),false,(528467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 17, 499, 13, 511, 510, 2],⟨areaIndex (2,3,8),true,(11279/62500)⟩⟩,
   .regular ⟨.polynomial 29,[35, 500],⟨areaIndex (0,2,4),true,(358063/500000)⟩⟩, .regular ⟨.polynomial 30,[501, 35],⟨areaIndex (0,4,9),true,(736509/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 502],⟨areaIndex (2,4,5),true,(358063/500000)⟩⟩, .regular ⟨.polynomial 53,[44, 534, 6],⟨areaIndex (0,2,3),true,(375827/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[535, 526, 13],⟨areaIndex (0,3,9),true,(89179/250000)⟩⟩, .regular ⟨.polynomial 49,[510, 508, 19],⟨areaIndex (3,4,5),true,(28099/100000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 506, 24],⟨areaIndex (4,5,7),true,(76639/250000)⟩⟩, .regular ⟨.polynomial 54,[547, 517, 3, 525, 36],⟨areaIndex (1,2,3),true,(96591/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(96591/1000000)⟩, ⟨areaIndex (4,5,7),true,(76639/250000)⟩, ⟨areaIndex (3,4,5),true,(28099/100000)⟩,
   ⟨areaIndex (0,3,9),true,(89179/250000)⟩, ⟨areaIndex (0,2,3),true,(375827/1000000)⟩, ⟨areaIndex (2,4,5),true,(358063/500000)⟩,
   ⟨areaIndex (0,4,9),true,(736509/1000000)⟩, ⟨areaIndex (0,2,4),true,(358063/500000)⟩, ⟨areaIndex (2,3,8),true,(11279/62500)⟩,
   ⟨areaIndex (4,5,7),false,(528467/1000000)⟩, ⟨areaIndex (0,4,7),false,(125257/250000)⟩, ⟨areaIndex (2,3,7),true,(82309/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 6,[548, 55, 7, 526, 37],⟨areaIndex (1,2,4),true,(85223/500000)⟩⟩, .regular ⟨.polynomial 37,[29, 56, 527, 6, 35],⟨areaIndex (2,5,9),true,(57137/500000)⟩⟩,
   .regular ⟨.polynomial 38,[522, 0, 520, 7, 29],⟨areaIndex (2,4,9),true,(111443/1000000)⟩⟩, .regular ⟨.polynomial 8,[550, 0, 9, 2, 501],⟨areaIndex (1,4,9),true,(230129/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[541, 18, 539, 528, 507],⟨areaIndex (4,5,8),true,(2969/31250)⟩⟩, .regular ⟨.polynomial 9,[552, 513, 540, 52, 15],⟨areaIndex (1,4,8),true,(159797/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 514, 541, 26, 16],⟨areaIndex (2,4,8),true,(181207/1000000)⟩⟩, .regular ⟨.polynomial 12,[542, 26, 13, 515, 17],⟨areaIndex (4,8,9),true,(23711/125000)⟩⟩,
   .regular ⟨.polynomial 50,[71, 32, 538, 28, 70],⟨areaIndex (0,2,7),true,(59329/500000)⟩⟩, .regular ⟨.polynomial 13,[54, 6, 15, 535, 42],⟨areaIndex (0,2,9),true,(59321/500000)⟩⟩,
   .regular ⟨.polynomial 16,[518, 55, 531, 16, 4, 540, 26],⟨areaIndex (1,4,7),true,(83713/500000)⟩⟩, .regular ⟨.polynomial 17,[531, 55, 13, 24, 530, 0, 496],⟨areaIndex (1,3,7),true,(64657/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(64657/500000)⟩, ⟨areaIndex (1,4,7),true,(83713/500000)⟩, ⟨areaIndex (0,2,9),true,(59321/500000)⟩,
   ⟨areaIndex (0,2,7),true,(59329/500000)⟩, ⟨areaIndex (4,8,9),true,(23711/125000)⟩, ⟨areaIndex (2,4,8),true,(181207/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(159797/1000000)⟩, ⟨areaIndex (4,5,8),true,(2969/31250)⟩, ⟨areaIndex (1,4,9),true,(230129/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(111443/1000000)⟩, ⟨areaIndex (2,5,9),true,(57137/500000)⟩, ⟨areaIndex (1,2,4),true,(85223/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 51,[560, 31, 538, 75, 2, 1, 24],⟨areaIndex (0,1,9),true,(174647/1000000)⟩⟩, .regular ⟨.polynomial 57,[553, 5, 524, 19, 545, 525, 493],⟨areaIndex (0,3,8),true,(22457/200000)⟩⟩,
   .regular ⟨.polynomial 19,[562, 15, 13, 547, 561, 529, 512],⟨areaIndex (1,5,7),true,(30883/250000)⟩⟩, .regular ⟨.polynomial 20,[563, 523, 14, 86, 22, 536, 518],⟨areaIndex (2,7,8),true,(116327/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 87, 22, 537, 3, 524, 519],⟨areaIndex (7,8,9),true,(136883/1000000)⟩⟩, .regular ⟨.polynomial 58,[447, 556, 5],⟨areaIndex (0,1,3),true,(75743/200000)⟩⟩,
   .regular ⟨.polynomial 39,[521, 81, 7],⟨areaIndex (0,1,7),false,(4417/12500)⟩⟩, .regular ⟨.polynomial 23,[522, 554, 13],⟨areaIndex (0,1,8),false,(291393/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 550, 38],⟨areaIndex (0,1,9),false,(172513/250000)⟩⟩, .regular ⟨.polynomial 25,[519, 27, 505],⟨areaIndex (0,2,9),false,(112767/250000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 93, 6],⟨areaIndex (0,2,8),true,(181891/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 558, 536],⟨areaIndex (0,3,4),true,(59657/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(59657/200000)⟩, ⟨areaIndex (0,2,8),true,(181891/500000)⟩, ⟨areaIndex (0,2,9),false,(112767/250000)⟩,
   ⟨areaIndex (0,1,9),false,(172513/250000)⟩, ⟨areaIndex (0,1,8),false,(291393/500000)⟩, ⟨areaIndex (0,1,7),false,(4417/12500)⟩,
   ⟨areaIndex (0,1,3),true,(75743/200000)⟩, ⟨areaIndex (7,8,9),true,(136883/1000000)⟩, ⟨areaIndex (2,7,8),true,(116327/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(30883/250000)⟩, ⟨areaIndex (0,3,8),true,(22457/200000)⟩, ⟨areaIndex (0,1,9),true,(174647/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 44,[87, 45, 33],⟨areaIndex (0,4,5),false,(641087/1000000)⟩⟩, .regular ⟨.polynomial 26,[96, 555, 8],⟨areaIndex (0,8,9),true,(8967/25000)⟩⟩,
   .regular ⟨.polynomial 45,[51, 15, 38],⟨areaIndex (1,2,4),false,(167589/250000)⟩⟩, .regular ⟨.polynomial 46,[16, 45, 89],⟨areaIndex (1,4,9),false,(367303/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 549, 54],⟨areaIndex (1,5,8),true,(167549/500000)⟩⟩, .regular ⟨.polynomial 47,[542, 540, 24],⟨areaIndex (3,4,5),true,(17563/62500)⟩⟩,
   .regular ⟨.polynomial 48,[25, 538, 56],⟨areaIndex (4,5,7),true,(153287/500000)⟩⟩, .support 52 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [12, 56] ⟨areaIndex (0,1,2),false,(584393/1000000)⟩,
   .regular ⟨.polynomial 56,[32],⟨areaIndex (1,2,5),true,(96591/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,5),false,(44937/62500)⟩⟩,
   .regular ⟨.polynomial 60,[39],⟨areaIndex (2,3,4),false,(141937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[539, 23, 574, 465, 567, 6, 546],⟨areaIndex (5,7,8),true,(118571/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(118571/1000000)⟩, ⟨areaIndex (2,3,4),false,(141937/500000)⟩, ⟨areaIndex (2,3,5),false,(44937/62500)⟩,
   ⟨areaIndex (1,2,5),true,(96591/1000000)⟩, ⟨areaIndex (0,1,2),false,(584393/1000000)⟩, ⟨areaIndex (4,5,7),true,(153287/500000)⟩,
   ⟨areaIndex (3,4,5),true,(17563/62500)⟩, ⟨areaIndex (1,5,8),true,(167549/500000)⟩, ⟨areaIndex (1,4,9),false,(367303/500000)⟩,
   ⟨areaIndex (1,2,4),false,(167589/250000)⟩, ⟨areaIndex (0,8,9),true,(8967/25000)⟩, ⟨areaIndex (0,4,5),false,(641087/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[539, 25, 99, 466, 4, 9],⟨areaIndex (1,2,7),false,(400583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,5, false⟩,[540, 26, 100, 467, 583, 526],⟨areaIndex (1,5,7),false,(5534/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[541, 27, 101, 468, 28, 564, 35],⟨areaIndex (2,7,9),true,(101589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[542, 33, 574, 105, 585, 528],⟨areaIndex (1,5,8),false,(14927/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[543, 34, 575, 106, 577, 564],⟨areaIndex (4,5,8),true,(95027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[21, 562, 112, 471, 543, 56],⟨areaIndex (0,5,7),false,(106697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[22, 563, 113, 472, 49, 41, 35],⟨areaIndex (2,4,7),true,(65103/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[23, 564, 114, 473, 49, 39, 35],⟨areaIndex (4,7,9),true,(142943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[542, 1, 107, 35, 542],⟨areaIndex (0,2,7),false,(4787/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[543, 2, 108, 36, 24, 571, 17],⟨areaIndex (1,7,9),false,(425921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[544, 3, 109, 37, 49, 564, 558],⟨areaIndex (3,7,9),true,(170899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[545, 40, 582, 24, 37, 541],⟨areaIndex (0,8,9),false,(593863/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(593863/1000000)⟩, ⟨areaIndex (3,7,9),true,(170899/1000000)⟩, ⟨areaIndex (1,7,9),false,(425921/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(4787/15625)⟩, ⟨areaIndex (4,7,9),true,(142943/500000)⟩, ⟨areaIndex (2,4,7),true,(65103/250000)⟩,
   ⟨areaIndex (0,5,7),false,(106697/250000)⟩, ⟨areaIndex (4,5,8),true,(95027/1000000)⟩, ⟨areaIndex (1,5,8),false,(14927/25000)⟩,
   ⟨areaIndex (2,7,9),true,(101589/1000000)⟩, ⟨areaIndex (1,5,7),false,(5534/15625)⟩, ⟨areaIndex (1,2,7),false,(400583/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[58, 556, 119, 583, 23, 6],⟨areaIndex (0,5,8),false,(60289/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[59, 557, 120, 584, 596, 38],⟨areaIndex (1,4,8),true,(19987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[60, 558, 121, 585, 40, 47, 11],⟨areaIndex (2,8,9),true,(107287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[545, 7, 581, 114, 599, 50, 577],⟨areaIndex (1,2,7),true,(101183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[546, 8, 582, 115, 550, 49],⟨areaIndex (2,4,7),false,(216627/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 17, 574, 38, 53, 572, 61],⟨areaIndex (2,3,7),true,(82453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[539, 23, 569, 11, 552, 591],⟨areaIndex (0,4,7),false,(250347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[540, 24, 570, 12, 21, 25],⟨areaIndex (3,5,7),false,(200557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[541, 25, 571, 13, 541],⟨areaIndex (4,5,7),false,(105633/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 21, 565, 16, 577, 576, 3],⟨areaIndex (2,3,8),true,(90277/500000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 566],⟨areaIndex (0,2,4),true,(716177/1000000)⟩⟩, .regular ⟨.polynomial 30,[567, 42],⟨areaIndex (0,4,9),true,(736733/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(736733/1000000)⟩, ⟨areaIndex (0,2,4),true,(716177/1000000)⟩, ⟨areaIndex (2,3,8),true,(90277/500000)⟩,
   ⟨areaIndex (4,5,7),false,(105633/200000)⟩, ⟨areaIndex (3,5,7),false,(200557/500000)⟩, ⟨areaIndex (0,4,7),false,(250347/500000)⟩,
   ⟨areaIndex (2,3,7),true,(82453/500000)⟩, ⟨areaIndex (2,4,7),false,(216627/500000)⟩, ⟨areaIndex (1,2,7),true,(101183/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(107287/1000000)⟩, ⟨areaIndex (1,4,8),true,(19987/125000)⟩, ⟨areaIndex (0,5,8),false,(60289/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 31,[44, 568],⟨areaIndex (2,4,5),true,(716177/1000000)⟩⟩, .regular ⟨.polynomial 32,[564, 596, 11],⟨areaIndex (0,1,8),false,(582687/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[53, 601, 8],⟨areaIndex (0,2,3),true,(94141/250000)⟩⟩, .regular ⟨.polynomial 34,[602, 593, 16],⟨areaIndex (0,3,9),true,(356899/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 135, 572],⟨areaIndex (0,4,8),false,(278897/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 600, 573],⟨areaIndex (0,7,8),false,(157347/500000)⟩⟩,
   .regular ⟨.polynomial 61,[581, 50, 30],⟨areaIndex (2,5,8),true,(163949/500000)⟩⟩, .regular ⟨.polynomial 49,[580, 578, 26],⟨areaIndex (3,4,5),true,(281027/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 576, 32],⟨areaIndex (4,5,7),true,(153299/500000)⟩⟩, .regular ⟨.polynomial 62,[615, 9, 56, 606, 572],⟨areaIndex (0,5,9),true,(25359/250000)⟩⟩,
   .regular ⟨.polynomial 54,[618, 588, 7, 596, 48],⟨areaIndex (1,2,3),true,(96813/1000000)⟩⟩, .regular ⟨.polynomial 6,[619, 68, 12, 597, 49],⟨areaIndex (1,2,4),true,(42659/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(42659/250000)⟩, ⟨areaIndex (1,2,3),true,(96813/1000000)⟩, ⟨areaIndex (0,5,9),true,(25359/250000)⟩,
   ⟨areaIndex (4,5,7),true,(153299/500000)⟩, ⟨areaIndex (3,4,5),true,(281027/1000000)⟩, ⟨areaIndex (2,5,8),true,(163949/500000)⟩,
   ⟨areaIndex (0,7,8),false,(157347/500000)⟩, ⟨areaIndex (0,4,8),false,(278897/1000000)⟩, ⟨areaIndex (0,3,9),true,(356899/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(94141/250000)⟩, ⟨areaIndex (0,1,8),false,(582687/1000000)⟩, ⟨areaIndex (2,4,5),true,(716177/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 6,[50, 45, 620, 69, 13],⟨areaIndex (1,2,9),false,(203869/500000)⟩⟩, .regular ⟨.polynomial 63,[46, 39, 40, 593, 12],⟨areaIndex (1,2,3),false,(32851/50000)⟩⟩,
   .regular ⟨.polynomial 37,[41, 71, 600, 13, 47],⟨areaIndex (2,5,9),true,(57707/500000)⟩⟩, .regular ⟨.polynomial 38,[595, 0, 593, 14, 41],⟨areaIndex (2,4,9),true,(22329/200000)⟩⟩,
   .regular ⟨.polynomial 64,[595, 588, 594, 8, 41],⟨areaIndex (3,5,9),true,(230903/1000000)⟩⟩, .regular ⟨.polynomial 8,[624, 1, 17, 5, 575],⟨areaIndex (1,4,9),true,(23049/100000)⟩⟩,
   .regular ⟨.polynomial 42,[615, 28, 613, 602, 581],⟨areaIndex (4,5,8),true,(47519/500000)⟩⟩, .regular ⟨.polynomial 9,[626, 587, 614, 68, 24],⟨areaIndex (1,4,8),true,(160003/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 588, 615, 37, 25],⟨areaIndex (2,4,8),true,(181393/1000000)⟩⟩, .regular ⟨.polynomial 12,[616, 37, 21, 589, 26],⟨areaIndex (4,8,9),true,(189943/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[606, 594, 4, 14, 562],⟨areaIndex (1,3,4),true,(153191/1000000)⟩⟩, .regular ⟨.polynomial 66,[49, 563, 8, 15, 22],⟨areaIndex (3,5,9),false,(12534/15625)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(12534/15625)⟩, ⟨areaIndex (1,3,4),true,(153191/1000000)⟩, ⟨areaIndex (4,8,9),true,(189943/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(181393/1000000)⟩, ⟨areaIndex (1,4,8),true,(160003/1000000)⟩, ⟨areaIndex (4,5,8),true,(47519/500000)⟩,
   ⟨areaIndex (1,4,9),true,(23049/100000)⟩, ⟨areaIndex (3,5,9),true,(230903/1000000)⟩, ⟨areaIndex (2,4,9),true,(22329/200000)⟩,
   ⟨areaIndex (2,5,9),true,(57707/500000)⟩, ⟨areaIndex (1,2,3),false,(32851/50000)⟩, ⟨areaIndex (1,2,9),false,(203869/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 50,[147, 45, 614, 41, 146],⟨areaIndex (0,2,7),true,(59489/500000)⟩⟩, .regular ⟨.polynomial 67,[72, 603, 21, 611, 63],⟨areaIndex (1,3,9),true,(13699/125000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 10, 26, 612, 58],⟨areaIndex (0,2,9),true,(29953/250000)⟩⟩, .regular ⟨.polynomial 16,[595, 74, 608, 27, 7, 617, 39],⟨areaIndex (1,4,7),true,(8389/50000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 634, 28, 55, 1, 612, 586],⟨areaIndex (1,5,9),true,(186817/1000000)⟩⟩, .regular ⟨.polynomial 17,[609, 74, 21, 37, 608, 1, 574],⟨areaIndex (1,3,7),true,(64751/500000)⟩⟩,
   .regular ⟨.polynomial 69,[37, 28, 31, 611, 5, 10, 153],⟨areaIndex (1,2,8),false,(264949/500000)⟩⟩, .regular ⟨.polynomial 70,[153, 29, 621, 11, 31, 612, 154],⟨areaIndex (1,8,9),false,(609377/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[58, 64, 612, 3, 24, 618, 31],⟨areaIndex (1,3,9),false,(67011/100000)⟩⟩, .regular ⟨.polynomial 72,[633, 50, 626, 613, 632, 32, 591],⟨areaIndex (3,5,7),true,(23103/200000)⟩⟩,
   .regular ⟨.polynomial 51,[642, 50, 620, 157, 7, 6, 41],⟨areaIndex (0,1,9),true,(175337/1000000)⟩⟩, .regular ⟨.polynomial 57,[635, 13, 606, 35, 627, 607, 575],⟨areaIndex (0,3,8),true,(56169/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(56169/500000)⟩, ⟨areaIndex (0,1,9),true,(175337/1000000)⟩, ⟨areaIndex (3,5,7),true,(23103/200000)⟩,
   ⟨areaIndex (1,3,9),false,(67011/100000)⟩, ⟨areaIndex (1,8,9),false,(609377/1000000)⟩, ⟨areaIndex (1,2,8),false,(264949/500000)⟩,
   ⟨areaIndex (1,3,7),true,(64751/500000)⟩, ⟨areaIndex (1,5,9),true,(186817/1000000)⟩, ⟨areaIndex (1,4,7),true,(8389/50000)⟩,
   ⟨areaIndex (0,2,9),true,(29953/250000)⟩, ⟨areaIndex (1,3,9),true,(13699/125000)⟩, ⟨areaIndex (0,2,7),true,(59489/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 19,[644, 27, 24, 629, 643, 611, 594],⟨areaIndex (1,5,7),true,(30889/250000)⟩⟩, .regular ⟨.polynomial 73,[609, 30, 21, 608, 615, 18, 62],⟨areaIndex (5,8,9),true,(87567/500000)⟩⟩,
   .regular ⟨.polynomial 20,[646, 606, 26, 169, 39, 619, 601],⟨areaIndex (2,7,8),true,(58181/500000)⟩⟩, .regular ⟨.polynomial 74,[81, 607, 16, 170, 75, 620, 602],⟨areaIndex (3,7,8),true,(49481/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 171, 40, 621, 5, 608, 603],⟨areaIndex (7,8,9),true,(1713/12500)⟩⟩, .regular ⟨.polynomial 75,[649, 57, 29, 631, 648, 62, 599],⟨areaIndex (1,7,9),true,(128133/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[650, 20, 30, 76, 649, 51, 600],⟨areaIndex (1,8,9),true,(173921/1000000)⟩⟩, .regular ⟨.polynomial 58,[533, 642, 13],⟨areaIndex (0,1,3),true,(378903/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[607, 167, 16],⟨areaIndex (0,1,7),false,(176503/500000)⟩⟩, .regular ⟨.polynomial 23,[608, 640, 25],⟨areaIndex (0,1,8),false,(29129/50000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 636, 60],⟨areaIndex (0,1,9),false,(685927/1000000)⟩⟩, .regular ⟨.polynomial 77,[605, 83, 72],⟨areaIndex (0,2,3),false,(433583/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(433583/500000)⟩, ⟨areaIndex (0,1,9),false,(685927/1000000)⟩, ⟨areaIndex (0,1,8),false,(29129/50000)⟩,
   ⟨areaIndex (0,1,7),false,(176503/500000)⟩, ⟨areaIndex (0,1,3),true,(378903/1000000)⟩, ⟨areaIndex (1,8,9),true,(173921/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(128133/1000000)⟩, ⟨areaIndex (7,8,9),true,(1713/12500)⟩, ⟨areaIndex (3,7,8),true,(49481/500000)⟩,
   ⟨areaIndex (2,7,8),true,(58181/500000)⟩, ⟨areaIndex (5,8,9),true,(87567/500000)⟩, ⟨areaIndex (1,5,7),true,(30889/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 78,[23, 647, 54],⟨areaIndex (0,2,3),true,(94221/250000)⟩⟩, .regular ⟨.polynomial 25,[607, 49, 593],⟨areaIndex (0,2,9),false,(112711/250000)⟩⟩,
   .regular ⟨.polynomial 79,[65, 68, 625],⟨areaIndex (0,2,5),false,(160039/250000)⟩⟩, .regular ⟨.polynomial 55,[26, 182, 12],⟨areaIndex (0,2,8),true,(364137/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 647, 625],⟨areaIndex (0,3,4),true,(149169/500000)⟩⟩, .regular ⟨.polynomial 80,[652, 71, 57],⟨areaIndex (0,3,5),false,(367451/500000)⟩⟩,
   .regular ⟨.polynomial 44,[177, 72, 57],⟨areaIndex (0,4,5),false,(160039/250000)⟩⟩, .regular ⟨.polynomial 26,[186, 645, 14],⟨areaIndex (0,8,9),true,(358837/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[79, 28, 63],⟨areaIndex (1,2,4),false,(666057/1000000)⟩⟩, .regular ⟨.polynomial 81,[80, 79, 632],⟨areaIndex (1,2,5),false,(661759/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 72, 180],⟨areaIndex (1,4,9),false,(730481/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 640, 83],⟨areaIndex (1,5,8),true,(335127/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(335127/1000000)⟩, ⟨areaIndex (1,4,9),false,(730481/1000000)⟩, ⟨areaIndex (1,2,5),false,(661759/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(666057/1000000)⟩, ⟨areaIndex (0,8,9),true,(358837/1000000)⟩, ⟨areaIndex (0,4,5),false,(160039/250000)⟩,
   ⟨areaIndex (0,3,5),false,(367451/500000)⟩, ⟨areaIndex (0,3,4),true,(149169/500000)⟩, ⟨areaIndex (0,2,8),true,(364137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(160039/250000)⟩, ⟨areaIndex (0,2,9),false,(112711/250000)⟩, ⟨areaIndex (0,2,3),true,(94221/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 82,[635, 21, 84],⟨areaIndex (2,5,8),true,(327933/1000000)⟩⟩, .regular ⟨.polynomial 47,[634, 632, 42],⟨areaIndex (3,4,5),true,(140519/500000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 630, 86],⟨areaIndex (4,5,7),true,(306609/1000000)⟩⟩, .regular ⟨.polynomial 83,[44, 41, 25],⟨areaIndex (4,5,9),true,(92023/200000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [19, 87] ⟨areaIndex (0,1,2),false,(580199/1000000)⟩, .regular ⟨.polynomial 56,[54],⟨areaIndex (1,2,5),true,(96813/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,5),false,(359481/500000)⟩⟩, .regular ⟨.polynomial 60,[66],⟨areaIndex (2,3,4),false,(283823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[632, 38, 667, 558, 660, 8, 639],⟨areaIndex (5,7,8),true,(59287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[632, 41, 192, 559, 4, 12],⟨areaIndex (1,2,7),false,(6217/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,5, false⟩,[633, 42, 193, 560, 676, 619],⟨areaIndex (1,5,7),false,(88441/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[634, 43, 194, 561, 44, 657, 55],⟨areaIndex (2,7,9),true,(101873/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(101873/1000000)⟩, ⟨areaIndex (1,5,7),false,(88441/250000)⟩, ⟨areaIndex (1,2,7),false,(6217/15625)⟩,
   ⟨areaIndex (5,7,8),true,(59287/500000)⟩, ⟨areaIndex (2,3,4),false,(283823/1000000)⟩, ⟨areaIndex (2,3,5),false,(359481/500000)⟩,
   ⟨areaIndex (1,2,5),true,(96813/1000000)⟩, ⟨areaIndex (0,1,2),false,(580199/1000000)⟩, ⟨areaIndex (4,5,9),true,(92023/200000)⟩,
   ⟨areaIndex (4,5,7),true,(306609/1000000)⟩, ⟨areaIndex (3,4,5),true,(140519/500000)⟩, ⟨areaIndex (2,5,8),true,(327933/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[635, 52, 667, 198, 680, 630],⟨areaIndex (0,2,8),false,(604297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[636, 53, 668, 199, 679, 622],⟨areaIndex (1,5,8),false,(14921/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[637, 54, 669, 200, 676, 8, 619],⟨areaIndex (2,5,8),false,(117213/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[638, 55, 670, 201, 672, 659],⟨areaIndex (4,5,8),true,(1901/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[639, 56, 671, 202, 66, 47, 616],⟨areaIndex (5,8,9),false,(274167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[31, 658, 208, 567, 639, 88],⟨areaIndex (0,5,7),false,(426389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[32, 659, 209, 568, 79, 66, 57],⟨areaIndex (2,4,7),true,(260611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[33, 660, 210, 569, 674, 178],⟨areaIndex (4,7,8),false,(193547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[34, 661, 211, 570, 80, 62, 58],⟨areaIndex (4,7,9),true,(286193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[639, 2, 204, 56, 639],⟨areaIndex (0,2,7),false,(306169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[640, 3, 205, 57, 55, 636],⟨areaIndex (0,7,9),false,(131443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,3, true⟩,[641, 4, 206, 58, 647, 72, 634],⟨areaIndex (1,3,7),false,(249861/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(249861/500000)⟩, ⟨areaIndex (0,7,9),false,(131443/500000)⟩, ⟨areaIndex (0,2,7),false,(306169/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(286193/1000000)⟩, ⟨areaIndex (4,7,8),false,(193547/1000000)⟩, ⟨areaIndex (2,4,7),true,(260611/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(426389/1000000)⟩, ⟨areaIndex (5,8,9),false,(274167/500000)⟩, ⟨areaIndex (4,5,8),true,(1901/20000)⟩,
   ⟨areaIndex (2,5,8),false,(117213/200000)⟩, ⟨areaIndex (1,5,8),false,(14921/25000)⟩, ⟨areaIndex (0,2,8),false,(604297/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,1,4, true⟩,[642, 5, 207, 59, 647, 72],⟨areaIndex (1,4,7),false,(90877/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[643, 6, 208, 60, 38, 671, 26],⟨areaIndex (1,7,9),false,(423259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[644, 7, 209, 61, 688, 631],⟨areaIndex (2,5,7),false,(278677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[645, 8, 210, 62, 37, 631],⟨areaIndex (2,7,9),false,(270307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[646, 9, 211, 63, 84, 666, 660],⟨areaIndex (3,7,9),true,(171013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[647, 68, 684, 37, 62, 643],⟨areaIndex (0,8,9),false,(593553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[648, 69, 685, 38, 40, 634],⟨areaIndex (2,8,9),false,(10733/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, true⟩,[96, 659, 222, 686, 647, 690],⟨areaIndex (0,3,8),false,(403339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[97, 660, 223, 687, 37, 14],⟨areaIndex (0,5,8),false,(481547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[98, 661, 224, 688, 700, 65],⟨areaIndex (1,4,8),true,(40017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[99, 662, 225, 689, 584, 9],⟨areaIndex (1,7,8),false,(199421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[100, 663, 226, 690, 96, 16],⟨areaIndex (2,4,8),true,(18143/100000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(18143/100000)⟩, ⟨areaIndex (1,7,8),false,(199421/1000000)⟩, ⟨areaIndex (1,4,8),true,(40017/250000)⟩,
   ⟨areaIndex (0,5,8),false,(481547/1000000)⟩, ⟨areaIndex (0,3,8),false,(403339/1000000)⟩, ⟨areaIndex (2,8,9),false,(10733/31250)⟩,
   ⟨areaIndex (0,8,9),false,(593553/1000000)⟩, ⟨areaIndex (3,7,9),true,(171013/1000000)⟩, ⟨areaIndex (2,7,9),false,(270307/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(278677/1000000)⟩, ⟨areaIndex (1,7,9),false,(423259/1000000)⟩, ⟨areaIndex (1,4,7),false,(90877/250000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,7, false⟩,[101, 664, 227, 691, 71, 103],⟨areaIndex (2,7,8),false,(7819/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[102, 665, 228, 692, 70, 81, 25],⟨areaIndex (2,8,9),true,(53859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,5, false⟩,[103, 666, 229, 693, 698, 640, 64],⟨areaIndex (3,5,8),false,(323431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[104, 667, 230, 694, 95, 671, 10],⟨areaIndex (3,8,9),true,(156507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[105, 668, 231, 695, 100, 19],⟨areaIndex (4,8,9),true,(19/100)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,7, true⟩,[106, 669, 232, 696, 694, 104],⟨areaIndex (5,7,8),false,(157343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,7,9, true⟩,[107, 670, 233, 697, 692, 224],⟨areaIndex (7,8,9),false,(699/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[657, 22, 693, 226, 50, 658],⟨areaIndex (0,3,7),false,(52061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[658, 23, 694, 227, 712, 92, 690],⟨areaIndex (1,2,7),true,(101203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[659, 24, 695, 228, 663, 89],⟨areaIndex (2,4,7),false,(433181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[660, 5, 50, 701, 714, 94, 692],⟨areaIndex (1,2,8),true,(31163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[661, 6, 51, 702, 665, 91],⟨areaIndex (2,4,8),false,(104301/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(104301/250000)⟩, ⟨areaIndex (1,2,8),true,(31163/250000)⟩, ⟨areaIndex (2,4,7),false,(433181/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(101203/1000000)⟩, ⟨areaIndex (0,3,7),false,(52061/125000)⟩, ⟨areaIndex (7,8,9),false,(699/2500)⟩,
   ⟨areaIndex (5,7,8),false,(157343/500000)⟩, ⟨areaIndex (4,8,9),true,(19/100)⟩, ⟨areaIndex (3,8,9),true,(156507/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(323431/1000000)⟩, ⟨areaIndex (2,8,9),true,(53859/500000)⟩, ⟨areaIndex (2,7,8),false,(7819/31250)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,3,9, false⟩,[662, 7, 52, 703, 663, 649],⟨areaIndex (3,8,9),false,(487427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[663, 8, 53, 704, 663],⟨areaIndex (4,8,9),false,(4283/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[20, 69, 700, 241, 57, 683, 682],⟨areaIndex (3,4,7),true,(17551/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[37, 42, 692, 74, 100, 690, 113],⟨areaIndex (2,3,7),true,(165097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[657, 49, 687, 33, 670, 709],⟨areaIndex (0,4,7),false,(250237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[658, 50, 688, 34, 45, 46],⟨areaIndex (2,3,7),false,(211503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[659, 51, 689, 35, 46, 656],⟨areaIndex (3,4,7),false,(413737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[660, 52, 690, 36, 48, 53],⟨areaIndex (3,5,7),false,(400931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[661, 53, 691, 37, 661],⟨areaIndex (4,5,7),false,(263983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[662, 41, 56, 21, 49, 50],⟨areaIndex (2,3,8),false,(23979/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[663, 42, 57, 22, 50, 660],⟨areaIndex (3,4,8),false,(82587/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 50, 687, 43, 96, 704, 89],⟨areaIndex (1,3,8),true,(186659/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(186659/1000000)⟩, ⟨areaIndex (3,4,8),false,(82587/250000)⟩, ⟨areaIndex (2,3,8),false,(23979/50000)⟩,
   ⟨areaIndex (4,5,7),false,(263983/500000)⟩, ⟨areaIndex (3,5,7),false,(400931/1000000)⟩, ⟨areaIndex (3,4,7),false,(413737/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(211503/500000)⟩, ⟨areaIndex (0,4,7),false,(250237/500000)⟩, ⟨areaIndex (2,3,7),true,(165097/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(17551/125000)⟩, ⟨areaIndex (4,8,9),false,(4283/10000)⟩, ⟨areaIndex (3,8,9),false,(487427/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 51, 688, 44, 700, 699, 8],⟨areaIndex (2,3,8),true,(90307/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, false⟩,[4, 52, 689, 45, 6, 5],⟨areaIndex (3,7,8),false,(84249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[5, 53, 690, 46, 5],⟨areaIndex (4,5,8),false,(39549/125000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(39549/125000)⟩, ⟨areaIndex (3,7,8),false,(84249/250000)⟩, ⟨areaIndex (2,3,8),true,(90307/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(580199/1000000)⟩, ⟨areaIndex (0,1,3),true,(378903/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(156401/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(176503/500000)⟩, ⟨areaIndex (0,1,8),true,(189099/500000)⟩, ⟨areaIndex (0,1,8),false,(29129/50000)⟩,
   ⟨areaIndex (0,1,9),true,(175337/1000000)⟩, ⟨areaIndex (0,1,9),false,(685927/1000000)⟩, ⟨areaIndex (0,2,3),true,(94221/250000)⟩,
   ⟨areaIndex (0,2,3),false,(433583/500000)⟩, ⟨areaIndex (0,2,4),true,(716177/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(160039/250000)⟩, ⟨areaIndex (0,2,7),true,(59489/500000)⟩,
   ⟨areaIndex (0,2,7),false,(306169/1000000)⟩, ⟨areaIndex (0,2,8),true,(364137/1000000)⟩, ⟨areaIndex (0,2,8),false,(604297/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(29953/250000)⟩, ⟨areaIndex (0,2,9),false,(112711/250000)⟩, ⟨areaIndex (0,3,4),true,(149169/500000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(367451/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(52061/125000)⟩, ⟨areaIndex (0,3,8),true,(56169/500000)⟩,
   ⟨areaIndex (0,3,8),false,(403339/1000000)⟩, ⟨areaIndex (0,3,9),true,(356899/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(160039/250000)⟩, ⟨areaIndex (0,4,7),true,(314797/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(250237/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(278897/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(736733/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),false,(426389/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(481547/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(25359/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(128797/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(157347/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(131443/500000)⟩,
   ⟨areaIndex (0,8,9),true,(358837/1000000)⟩, ⟨areaIndex (0,8,9),false,(593553/1000000)⟩, ⟨areaIndex (1,2,3),true,(96813/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(32851/50000)⟩, ⟨areaIndex (1,2,4),true,(42659/250000)⟩, ⟨areaIndex (1,2,4),false,(666057/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(96813/1000000)⟩, ⟨areaIndex (1,2,5),false,(661759/1000000)⟩, ⟨areaIndex (1,2,7),true,(101203/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(6217/15625)⟩, ⟨areaIndex (1,2,8),true,(31163/250000)⟩, ⟨areaIndex (1,2,8),false,(264949/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(203869/500000)⟩, ⟨areaIndex (1,3,4),true,(153191/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(64751/500000)⟩, ⟨areaIndex (1,3,7),false,(249861/500000)⟩, ⟨areaIndex (1,3,8),true,(186659/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(675897/1000000)⟩, ⟨areaIndex (1,3,9),true,(13699/125000)⟩, ⟨areaIndex (1,3,9),false,(67011/100000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(8389/50000)⟩,
   ⟨areaIndex (1,4,7),false,(90877/250000)⟩, ⟨areaIndex (1,4,8),true,(40017/250000)⟩, ⟨areaIndex (1,4,8),false,(72877/200000)⟩,
   ⟨areaIndex (1,4,9),true,(23049/100000)⟩, ⟨areaIndex (1,4,9),false,(730481/1000000)⟩, ⟨areaIndex (1,5,7),true,(30889/250000)⟩,
   ⟨areaIndex (1,5,7),false,(88441/250000)⟩, ⟨areaIndex (1,5,8),true,(335127/1000000)⟩, ⟨areaIndex (1,5,8),false,(14921/25000)⟩,
   ⟨areaIndex (1,5,9),true,(186817/1000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(199421/1000000)⟩, ⟨areaIndex (1,7,9),true,(128133/1000000)⟩, ⟨areaIndex (1,7,9),false,(423259/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(173921/1000000)⟩, ⟨areaIndex (1,8,9),false,(609377/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(283823/1000000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,5),false,(359481/500000)⟩,
   ⟨areaIndex (2,3,7),true,(165097/1000000)⟩, ⟨areaIndex (2,3,7),false,(211503/500000)⟩, ⟨areaIndex (2,3,8),true,(90307/500000)⟩,
   ⟨areaIndex (2,3,8),false,(23979/50000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(716177/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(260611/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(433181/1000000)⟩, ⟨areaIndex (2,4,8),true,(18143/100000)⟩, ⟨areaIndex (2,4,8),false,(104301/250000)⟩,
   ⟨areaIndex (2,4,9),true,(22329/200000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(278677/1000000)⟩, ⟨areaIndex (2,5,8),true,(327933/1000000)⟩, ⟨areaIndex (2,5,8),false,(117213/200000)⟩,
   ⟨areaIndex (2,5,9),true,(57707/500000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(58181/500000)⟩,
   ⟨areaIndex (2,7,8),false,(7819/31250)⟩, ⟨areaIndex (2,7,9),true,(101873/1000000)⟩, ⟨areaIndex (2,7,9),false,(270307/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(53859/500000)⟩, ⟨areaIndex (2,8,9),false,(10733/31250)⟩, ⟨areaIndex (3,4,5),true,(140519/500000)⟩,
   ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (3,4,7),true,(17551/125000)⟩, ⟨areaIndex (3,4,7),false,(413737/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(82587/250000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(23103/200000)⟩, ⟨areaIndex (3,5,7),false,(400931/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(323431/1000000)⟩, ⟨areaIndex (3,5,9),true,(230903/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(12534/15625)⟩, ⟨areaIndex (3,7,8),true,(49481/500000)⟩, ⟨areaIndex (3,7,8),false,(84249/250000)⟩,
   ⟨areaIndex (3,7,9),true,(171013/1000000)⟩, ⟨areaIndex (3,7,9),false,(112371/250000)⟩, ⟨areaIndex (3,8,9),true,(156507/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(487427/1000000)⟩, ⟨areaIndex (4,5,7),true,(306609/1000000)⟩, ⟨areaIndex (4,5,7),false,(263983/500000)⟩,
   ⟨areaIndex (4,5,8),true,(1901/20000)⟩, ⟨areaIndex (4,5,8),false,(39549/125000)⟩, ⟨areaIndex (4,5,9),true,(92023/200000)⟩,
   ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(193547/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(286193/1000000)⟩, ⟨areaIndex (4,7,9),false,(23617/50000)⟩, ⟨areaIndex (4,8,9),true,(19/100)⟩,
   ⟨areaIndex (4,8,9),false,(4283/10000)⟩, ⟨areaIndex (5,7,8),true,(59287/500000)⟩, ⟨areaIndex (5,7,8),false,(157343/500000)⟩,
   ⟨areaIndex (5,8,9),true,(87567/500000)⟩, ⟨areaIndex (5,8,9),false,(274167/500000)⟩, ⟨areaIndex (7,8,9),true,(1713/12500)⟩,
   ⟨areaIndex (7,8,9),false,(699/2500)⟩]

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
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage0
