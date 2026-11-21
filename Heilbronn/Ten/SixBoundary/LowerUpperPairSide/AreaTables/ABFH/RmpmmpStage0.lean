module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (16124768847/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (233959070339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 2 1 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 1 2 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 7 2 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 2 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 0 2 3 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 0 2 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 3 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 7 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 8 0 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 3 1 4 5 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 7 0 1 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 7 0 1 2 4

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 1 2 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,4,5)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (4,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 4 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 4 0 3 5 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 4 2 3 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 7 0 2 3 4

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 7 0 2 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 8 2 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 8 2 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,1,4,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (4,5,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (0,2,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,5) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 7 0 2 3 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 1 7 0 2 8 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 3 1 4 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 4 0 3 5 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 5 7 2 3 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,2,4,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,4,5,7)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (2,3,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (3,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (4,5,7,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,4,5) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (4,5,9) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 5 1 4 7 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,2,4,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,4,5,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,2,4,7)

def clause81 : Clause := [(relation81.index facts false).getD []]

def terms82 : SignedPoly := [((1),[(0,1,2),(1,2,7)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,7)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 7) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation83 : Relation := .fan (0,1,9) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (2,3,5,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 2 5 0 3 4 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 7 9 2 3 4 5

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,1,3,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (0,1,7,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (0,2,5,7)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (0,2,7,8)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,3,5,7)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (0,4,7,8)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,5,7,9)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (1,2,5,7)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (1,3,5,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (2,5,7,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def terms101 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-1023/1000),[(1,2,3)]), ((1023/1000),[(2,3,7)])]

def clause101 : Clause := [(terms101.index facts).getD []]

theorem clause101_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause101).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms101 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 4) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms101,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   clause101_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 65, 40],⟨areaIndex (0,4,7),false,(649583/1000000)⟩⟩, .regular ⟨.polynomial 1,[15, 54, 34],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 56, 69, 63, 16],⟨areaIndex (0,1,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[70, 41, 0, 42, 20],⟨areaIndex (1,4,7),true,(116169/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 36, 67, 47, 17],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 5,[68, 40, 64, 42, 20],⟨areaIndex (2,4,9),true,(108503/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 33, 64, 41, 10],⟨areaIndex (0,3,9),true,(92663/500000)⟩⟩, .regular ⟨.polynomial 7,[43, 34, 42, 36, 11],⟨areaIndex (3,5,9),true,(213591/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 4, 62, 3, 27],⟨areaIndex (2,4,7),true,(6631/50000)⟩⟩, .regular ⟨.polynomial 9,[76, 32, 62, 5, 8],⟨areaIndex (1,4,8),true,(11599/100000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 33, 63, 1, 9],⟨areaIndex (2,4,8),true,(59173/500000)⟩⟩, .regular ⟨.polynomial 11,[36, 79, 42, 78, 2, 77, 14],⟨areaIndex (0,1,7),true,(58317/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(58317/500000)⟩, ⟨areaIndex (2,4,8),true,(59173/500000)⟩, ⟨areaIndex (1,4,8),true,(11599/100000)⟩,
   ⟨areaIndex (2,4,7),true,(6631/50000)⟩, ⟨areaIndex (3,5,9),true,(213591/1000000)⟩, ⟨areaIndex (0,3,9),true,(92663/500000)⟩,
   ⟨areaIndex (2,4,9),true,(108503/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (1,4,7),true,(116169/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(649583/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 80, 50, 75, 2, 73, 10],⟨areaIndex (1,4,7),true,(120731/1000000)⟩⟩, .regular ⟨.polynomial 13,[59, 67, 44, 80, 58, 68, 27],⟨areaIndex (1,5,7),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 62, 41, 75, 49, 68, 16],⟨areaIndex (0,3,7),true,(2981/20000)⟩⟩, .regular ⟨.polynomial 15,[42, 75, 9, 71, 50, 68, 19],⟨areaIndex (0,8,9),true,(29207/200000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 83, 9, 11, 75, 58, 31],⟨areaIndex (1,4,9),true,(139221/1000000)⟩⟩, .regular ⟨.polynomial 17,[79, 4, 48, 84, 69, 12, 24],⟨areaIndex (0,2,7),true,(19473/200000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 8, 44, 85, 69, 60, 25],⟨areaIndex (0,3,8),true,(50401/500000)⟩⟩, .regular ⟨.polynomial 19,[71, 2, 67, 60, 69, 6, 38],⟨areaIndex (5,7,9),true,(53087/500000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 6, 49, 65, 56, 7, 23],⟨areaIndex (1,3,7),true,(4103/40000)⟩⟩, .regular ⟨.polynomial 21,[84, 59, 75, 65, 3, 11, 38],⟨areaIndex (2,4,7),true,(79797/500000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 69, 8, 59, 9, 58, 29],⟨areaIndex (2,3,7),true,(4103/40000)⟩⟩, .regular ⟨.polynomial 23,[90, 54, 78, 68, 89, 1, 30],⟨areaIndex (0,2,7),true,(49929/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(49929/500000)⟩, ⟨areaIndex (2,3,7),true,(4103/40000)⟩, ⟨areaIndex (2,4,7),true,(79797/500000)⟩,
   ⟨areaIndex (1,3,7),true,(4103/40000)⟩, ⟨areaIndex (5,7,9),true,(53087/500000)⟩, ⟨areaIndex (0,3,8),true,(50401/500000)⟩,
   ⟨areaIndex (0,2,7),true,(19473/200000)⟩, ⟨areaIndex (1,4,9),true,(139221/1000000)⟩, ⟨areaIndex (0,8,9),true,(29207/200000)⟩,
   ⟨areaIndex (0,3,7),true,(2981/20000)⟩, ⟨areaIndex (1,5,7),true,(22491/200000)⟩, ⟨areaIndex (1,4,7),true,(120731/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[92, 49, 19, 76, 91, 55, 38],⟨areaIndex (1,5,7),true,(114061/1000000)⟩⟩, .regular ⟨.polynomial 25,[93, 48, 20, 74, 88, 63, 44],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 26,[93, 44, 33],⟨areaIndex (0,4,5),false,(176683/250000)⟩⟩, .regular ⟨.polynomial 27,[46, 80, 17],⟨areaIndex (0,1,8),false,(626593/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 77, 66],⟨areaIndex (0,1,8),true,(151317/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 14, 6],⟨areaIndex (0,2,3),true,(351483/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 78, 60],⟨areaIndex (0,2,9),true,(142929/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 84, 59],⟨areaIndex (0,3,4),true,(143401/500000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 16, 54],⟨areaIndex (0,4,9),true,(66407/200000)⟩⟩, .regular ⟨.polynomial 33,[8, 71, 54],⟨areaIndex (1,5,8),true,(300061/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[65, 64, 14],⟨areaIndex (2,5,9),true,(146087/500000)⟩⟩, .regular ⟨.polynomial 35,[64],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(146087/500000)⟩, ⟨areaIndex (1,5,8),true,(300061/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(66407/200000)⟩, ⟨areaIndex (0,3,4),true,(143401/500000)⟩, ⟨areaIndex (0,2,9),true,(142929/500000)⟩,
   ⟨areaIndex (0,2,3),true,(351483/1000000)⟩, ⟨areaIndex (0,1,8),true,(151317/500000)⟩, ⟨areaIndex (0,1,8),false,(626593/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(176683/250000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (1,5,7),true,(114061/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[56, 15, 21, 24, 87, 2, 62],⟨areaIndex (5,7,8),true,(128051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[56, 27, 90, 8, 55, 10],⟨areaIndex (0,5,8),false,(587751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[57, 28, 91, 9, 104, 45],⟨areaIndex (1,5,8),false,(324087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[58, 29, 92, 10, 9, 86, 76],⟨areaIndex (2,3,8),true,(17261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[59, 30, 93, 11, 9, 83, 34],⟨areaIndex (2,8,9),true,(62693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[13, 79, 90, 29, 59, 3],⟨areaIndex (0,5,7),false,(98067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[14, 80, 91, 30, 109, 32],⟨areaIndex (1,4,7),true,(24919/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[15, 81, 92, 31, 13, 90, 3],⟨areaIndex (2,3,7),true,(139757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[16, 82, 93, 32, 107, 39, 33],⟨areaIndex (2,4,7),true,(197049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[17, 83, 94, 33, 14, 88, 4],⟨areaIndex (2,7,9),true,(31913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[60, 1, 100, 22, 60],⟨areaIndex (0,4,7),false,(58467/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[0, 70, 96, 100, 20, 5],⟨areaIndex (0,5,8),false,(69987/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(69987/125000)⟩, ⟨areaIndex (0,4,7),false,(58467/100000)⟩, ⟨areaIndex (2,7,9),true,(31913/250000)⟩,
   ⟨areaIndex (2,4,7),true,(197049/1000000)⟩, ⟨areaIndex (2,3,7),true,(139757/1000000)⟩, ⟨areaIndex (1,4,7),true,(24919/200000)⟩,
   ⟨areaIndex (0,5,7),false,(98067/200000)⟩, ⟨areaIndex (2,8,9),true,(62693/500000)⟩, ⟨areaIndex (2,3,8),true,(17261/125000)⟩,
   ⟨areaIndex (1,5,8),false,(324087/500000)⟩, ⟨areaIndex (0,5,8),false,(587751/1000000)⟩, ⟨areaIndex (5,7,8),true,(128051/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[1, 71, 97, 101, 115, 5],⟨areaIndex (1,4,8),true,(130209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[2, 72, 98, 102, 19, 86, 5],⟨areaIndex (2,3,8),true,(158887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[3, 73, 99, 103, 113, 5],⟨areaIndex (2,4,8),true,(141733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[4, 74, 100, 104, 20, 45, 5],⟨areaIndex (2,8,9),true,(139759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[13, 15, 90, 27, 70, 4],⟨areaIndex (0,5,7),false,(235757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[14, 16, 91, 28, 100, 89, 3],⟨areaIndex (2,3,7),true,(30411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[15, 17, 92, 29, 49, 88, 3],⟨areaIndex (2,4,7),true,(198167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[16, 18, 93, 30, 98, 20, 3],⟨areaIndex (2,7,9),true,(25961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[59, 81, 87, 1, 124, 123, 122],⟨areaIndex (0,1,7),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[60, 82, 88, 2, 60],⟨areaIndex (4,5,7),false,(59041/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[59, 82, 84, 86, 43, 112, 110],⟨areaIndex (0,7,8),true,(66033/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[60, 83, 85, 87, 52, 26, 109],⟨areaIndex (0,8,9),true,(1831/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(1831/12500)⟩, ⟨areaIndex (0,7,8),true,(66033/500000)⟩, ⟨areaIndex (4,5,7),false,(59041/100000)⟩,
   ⟨areaIndex (0,1,7),true,(156401/1000000)⟩, ⟨areaIndex (2,7,9),true,(25961/200000)⟩, ⟨areaIndex (2,4,7),true,(198167/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(30411/200000)⟩, ⟨areaIndex (0,5,7),false,(235757/500000)⟩, ⟨areaIndex (2,8,9),true,(139759/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(141733/1000000)⟩, ⟨areaIndex (2,3,8),true,(158887/1000000)⟩, ⟨areaIndex (1,4,8),true,(130209/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[2, 23, 83, 84, 33, 7],⟨areaIndex (0,5,8),false,(558359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 24, 84, 85, 98, 97, 7],⟨areaIndex (2,3,8),true,(8591/50000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 85],⟨areaIndex (0,2,4),true,(21859/31250)⟩⟩, .regular ⟨.polynomial 37,[37, 86],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 0,[83, 7, 21],⟨areaIndex (0,4,7),false,(554587/1000000)⟩⟩, .regular ⟨.polynomial 38,[84, 118, 16],⟨areaIndex (0,1,8),false,(306187/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 7, 104],⟨areaIndex (0,1,8),true,(381467/1000000)⟩⟩, .regular ⟨.polynomial 40,[43, 52, 13],⟨areaIndex (0,2,3),true,(400963/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[44, 116, 12],⟨areaIndex (0,2,9),true,(322663/1000000)⟩⟩, .regular ⟨.polynomial 42,[122, 10, 92],⟨areaIndex (0,4,7),true,(159033/500000)⟩⟩,
   .regular ⟨.polynomial 43,[123, 10, 92],⟨areaIndex (0,4,9),true,(1039/3125)⟩⟩, .regular ⟨.polynomial 44,[102, 45, 34],⟨areaIndex (2,5,8),true,(320689/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(320689/1000000)⟩, ⟨areaIndex (0,4,9),true,(1039/3125)⟩, ⟨areaIndex (0,4,7),true,(159033/500000)⟩,
   ⟨areaIndex (0,2,9),true,(322663/1000000)⟩, ⟨areaIndex (0,2,3),true,(400963/1000000)⟩, ⟨areaIndex (0,1,8),true,(381467/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(306187/500000)⟩, ⟨areaIndex (0,4,7),false,(554587/1000000)⟩, ⟨areaIndex (2,4,5),true,(21859/31250)⟩,
   ⟨areaIndex (0,2,4),true,(21859/31250)⟩, ⟨areaIndex (2,3,8),true,(8591/50000)⟩, ⟨areaIndex (0,5,8),false,(558359/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[103, 16, 52],⟨areaIndex (2,5,9),true,(328979/1000000)⟩⟩, .regular ⟨.polynomial 46,[97, 96, 36],⟨areaIndex (4,5,7),true,(314051/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[141, 112, 17, 25, 8],⟨areaIndex (1,4,7),true,(138651/1000000)⟩⟩, .regular ⟨.polynomial 4,[143, 69, 12, 118, 88],⟨areaIndex (1,2,4),true,(11111/100000)⟩⟩,
   .regular ⟨.polynomial 47,[113, 3, 111, 12, 40],⟨areaIndex (2,4,9),true,(144259/1000000)⟩⟩, .regular ⟨.polynomial 48,[144, 0, 6, 1, 91],⟨areaIndex (1,4,9),true,(38867/250000)⟩⟩,
   .regular ⟨.polynomial 9,[145, 101, 131, 3, 13],⟨areaIndex (1,4,8),true,(139629/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 102, 132, 24, 14],⟨areaIndex (2,4,8),true,(150529/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 107, 3, 109, 80],⟨areaIndex (2,3,4),true,(62371/500000)⟩⟩, .regular ⟨.polynomial 50,[73, 18, 8, 49, 116, 136, 45],⟨areaIndex (0,4,9),true,(87519/250000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 130, 109, 58, 117, 12, 84],⟨areaIndex (0,3,7),true,(164927/1000000)⟩⟩, .regular ⟨.polynomial 51,[140, 8, 135, 125, 0, 124, 102],⟨areaIndex (3,5,7),true,(168613/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(168613/1000000)⟩, ⟨areaIndex (0,3,7),true,(164927/1000000)⟩, ⟨areaIndex (0,4,9),true,(87519/250000)⟩,
   ⟨areaIndex (2,3,4),true,(62371/500000)⟩, ⟨areaIndex (2,4,8),true,(150529/1000000)⟩, ⟨areaIndex (1,4,8),true,(139629/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(38867/250000)⟩, ⟨areaIndex (2,4,9),true,(144259/1000000)⟩, ⟨areaIndex (1,2,4),true,(11111/100000)⟩,
   ⟨areaIndex (1,4,7),true,(138651/1000000)⟩, ⟨areaIndex (4,5,7),true,(314051/1000000)⟩, ⟨areaIndex (2,5,9),true,(328979/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[141, 5, 110, 151, 135, 126, 91],⟨areaIndex (0,3,8),true,(1614/15625)⟩⟩, .regular ⟨.polynomial 19,[137, 7, 133, 126, 135, 10, 104],⟨areaIndex (5,7,9),true,(109977/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[78, 10, 13, 128, 121, 127, 50],⟨areaIndex (1,4,9),true,(37769/200000)⟩⟩, .regular ⟨.polynomial 53,[19, 12, 6, 30, 55, 132, 101],⟨areaIndex (1,3,7),true,(115447/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 31, 6, 133, 19, 13, 102],⟨areaIndex (1,7,9),true,(11327/100000)⟩⟩, .regular ⟨.polynomial 23,[156, 120, 144, 134, 155, 34, 96],⟨areaIndex (0,2,7),true,(103927/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[82, 10, 17, 118, 125, 114, 54],⟨areaIndex (4,8,9),true,(99023/1000000)⟩⟩, .regular ⟨.polynomial 24,[159, 17, 15, 143, 158, 122, 105],⟨areaIndex (1,5,7),true,(118063/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[119, 20, 15, 118, 127, 116, 96],⟨areaIndex (5,8,9),true,(42393/250000)⟩⟩, .regular ⟨.polynomial 25,[161, 116, 17, 34, 30, 131, 112],⟨areaIndex (2,7,8),true,(26441/250000)⟩⟩,
   .regular ⟨.polynomial 57,[113, 37, 19],⟨areaIndex (0,4,7),false,(540531/1000000)⟩⟩, .regular ⟨.polynomial 27,[114, 148, 16],⟨areaIndex (0,1,8),false,(301477/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(301477/500000)⟩, ⟨areaIndex (0,4,7),false,(540531/1000000)⟩, ⟨areaIndex (2,7,8),true,(26441/250000)⟩,
   ⟨areaIndex (5,8,9),true,(42393/250000)⟩, ⟨areaIndex (1,5,7),true,(118063/1000000)⟩, ⟨areaIndex (4,8,9),true,(99023/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103927/1000000)⟩, ⟨areaIndex (1,7,9),true,(11327/100000)⟩, ⟨areaIndex (1,3,7),true,(115447/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(37769/200000)⟩, ⟨areaIndex (5,7,9),true,(109977/1000000)⟩, ⟨areaIndex (0,3,8),true,(1614/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[6, 13, 42],⟨areaIndex (0,2,3),true,(420909/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 145, 41],⟨areaIndex (0,2,9),true,(81683/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 136, 61],⟨areaIndex (1,5,8),true,(169557/500000)⟩⟩, .regular ⟨.polynomial 58,[7, 10, 13],⟨areaIndex (1,5,9),true,(34131/100000)⟩⟩,
   .regular ⟨.polynomial 59,[124, 9, 7],⟨areaIndex (4,5,9),true,(72319/200000)⟩⟩, .regular ⟨.polynomial 60,[20],⟨areaIndex (2,4,5),false,(437629/500000)⟩⟩,
   .regular ⟨.polynomial 60,[38],⟨areaIndex (2,3,4),false,(9391/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[123, 15, 20, 46, 154, 4, 129],⟨areaIndex (5,7,8),true,(1391/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[123, 25, 157, 37, 172, 118],⟨areaIndex (0,2,8),false,(625793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[124, 26, 158, 38, 171, 112],⟨areaIndex (1,5,8),false,(620603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[125, 27, 159, 39, 8, 149, 29],⟨areaIndex (2,8,9),true,(77729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[11, 145, 48, 50, 125, 46],⟨areaIndex (0,5,7),false,(463651/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(463651/1000000)⟩, ⟨areaIndex (2,8,9),true,(77729/500000)⟩, ⟨areaIndex (1,5,8),false,(620603/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(625793/1000000)⟩, ⟨areaIndex (5,7,8),true,(1391/10000)⟩, ⟨areaIndex (2,3,4),false,(9391/31250)⟩,
   ⟨areaIndex (2,4,5),false,(437629/500000)⟩, ⟨areaIndex (4,5,9),true,(72319/200000)⟩, ⟨areaIndex (1,5,9),true,(34131/100000)⟩,
   ⟨areaIndex (1,5,8),true,(169557/500000)⟩, ⟨areaIndex (0,2,9),true,(81683/250000)⟩, ⟨areaIndex (0,2,3),true,(420909/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[12, 146, 49, 51, 175, 29],⟨areaIndex (1,4,7),true,(143261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[13, 147, 50, 52, 12, 156, 47],⟨areaIndex (2,3,7),true,(82011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[14, 148, 51, 53, 47, 34, 30],⟨areaIndex (2,4,7),true,(106043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[15, 149, 52, 54, 13, 154, 4],⟨areaIndex (2,7,9),true,(36313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[17, 135, 53, 165, 85, 4],⟨areaIndex (0,5,8),false,(271657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[18, 136, 54, 166, 180, 4],⟨areaIndex (1,4,8),true,(144053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[19, 137, 55, 167, 17, 33, 4],⟨areaIndex (2,3,8),true,(22807/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[20, 138, 56, 168, 17, 38, 3],⟨areaIndex (2,8,9),true,(10989/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[10, 12, 154, 24, 134, 3],⟨areaIndex (0,5,7),false,(228241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 43, 148, 6, 185, 184, 183],⟨areaIndex (0,1,7),true,(78429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 44, 149, 7, 16],⟨areaIndex (4,5,7),false,(142543/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[120, 143, 145, 147, 36, 49, 171],⟨areaIndex (0,7,8),true,(70467/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(70467/500000)⟩, ⟨areaIndex (4,5,7),false,(142543/250000)⟩, ⟨areaIndex (0,1,7),true,(78429/500000)⟩,
   ⟨areaIndex (0,5,7),false,(228241/500000)⟩, ⟨areaIndex (2,8,9),true,(10989/62500)⟩, ⟨areaIndex (2,3,8),true,(22807/125000)⟩,
   ⟨areaIndex (1,4,8),true,(144053/1000000)⟩, ⟨areaIndex (0,5,8),false,(271657/500000)⟩, ⟨areaIndex (2,7,9),true,(36313/250000)⟩,
   ⟨areaIndex (2,4,7),true,(106043/500000)⟩, ⟨areaIndex (2,3,7),true,(82011/500000)⟩, ⟨areaIndex (1,4,7),true,(143261/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[26, 143],⟨areaIndex (0,2,4),true,(352807/500000)⟩⟩, .regular ⟨.polynomial 37,[27, 144],⟨areaIndex (2,4,5),true,(352807/500000)⟩⟩,
   .regular ⟨.polynomial 0,[141, 4, 13],⟨areaIndex (0,4,7),false,(66933/125000)⟩⟩, .regular ⟨.polynomial 38,[142, 176, 9],⟨areaIndex (0,1,8),false,(59853/100000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 4, 162],⟨areaIndex (0,1,8),true,(48849/125000)⟩⟩, .regular ⟨.polynomial 40,[35, 42, 15],⟨areaIndex (0,2,3),true,(108219/250000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 6, 32],⟨areaIndex (0,2,8),true,(561/1600)⟩⟩, .regular ⟨.polynomial 41,[37, 175, 15],⟨areaIndex (0,2,9),true,(342179/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[181, 8, 151],⟨areaIndex (0,4,7),true,(163467/500000)⟩⟩, .regular ⟨.polynomial 62,[19, 160, 45],⟨areaIndex (2,3,5),true,(85127/200000)⟩⟩,
   .regular ⟨.polynomial 44,[161, 36, 26],⟨areaIndex (2,5,8),true,(42233/125000)⟩⟩, .regular ⟨.polynomial 45,[162, 19, 45],⟨areaIndex (2,5,9),true,(348229/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(348229/1000000)⟩, ⟨areaIndex (2,5,8),true,(42233/125000)⟩, ⟨areaIndex (2,3,5),true,(85127/200000)⟩,
   ⟨areaIndex (0,4,7),true,(163467/500000)⟩, ⟨areaIndex (0,2,9),true,(342179/1000000)⟩, ⟨areaIndex (0,2,8),true,(561/1600)⟩,
   ⟨areaIndex (0,2,3),true,(108219/250000)⟩, ⟨areaIndex (0,1,8),true,(48849/125000)⟩, ⟨areaIndex (0,1,8),false,(59853/100000)⟩,
   ⟨areaIndex (0,4,7),false,(66933/125000)⟩, ⟨areaIndex (2,4,5),true,(352807/500000)⟩, ⟨areaIndex (0,2,4),true,(352807/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[156, 155, 28],⟨areaIndex (4,5,7),true,(3251/10000)⟩⟩, .regular ⟨.polynomial 3,[200, 171, 15, 19, 9],⟨areaIndex (1,4,7),true,(72793/500000)⟩⟩,
   .regular ⟨.polynomial 4,[202, 57, 13, 177, 147],⟨areaIndex (1,2,4),true,(11687/100000)⟩⟩, .regular ⟨.polynomial 47,[54, 3, 170, 13, 99],⟨areaIndex (2,4,9),true,(151263/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 163, 171, 165, 33],⟨areaIndex (3,5,9),true,(13629/62500)⟩⟩, .regular ⟨.polynomial 63,[192, 23, 190, 178, 156],⟨areaIndex (4,5,8),true,(46637/500000)⟩⟩,
   .regular ⟨.polynomial 9,[205, 161, 191, 4, 15],⟨areaIndex (1,4,8),true,(7291/50000)⟩⟩, .regular ⟨.polynomial 10,[18, 162, 192, 28, 16],⟨areaIndex (2,4,8),true,(159387/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 167, 4, 169, 140],⟨areaIndex (2,3,4),true,(31933/250000)⟩⟩, .regular ⟨.polynomial 14,[0, 189, 168, 51, 176, 12, 143],⟨areaIndex (0,3,7),true,(21221/125000)⟩⟩,
   .regular ⟨.polynomial 15,[169, 15, 6, 57, 177, 195, 39],⟨areaIndex (0,8,9),true,(189283/1000000)⟩⟩, .regular ⟨.polynomial 18,[200, 4, 169, 210, 194, 185, 150],⟨areaIndex (0,3,8),true,(103949/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(103949/1000000)⟩, ⟨areaIndex (0,8,9),true,(189283/1000000)⟩, ⟨areaIndex (0,3,7),true,(21221/125000)⟩,
   ⟨areaIndex (2,3,4),true,(31933/250000)⟩, ⟨areaIndex (2,4,8),true,(159387/1000000)⟩, ⟨areaIndex (1,4,8),true,(7291/50000)⟩,
   ⟨areaIndex (4,5,8),true,(46637/500000)⟩, ⟨areaIndex (3,5,9),true,(13629/62500)⟩, ⟨areaIndex (2,4,9),true,(151263/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(11687/100000)⟩, ⟨areaIndex (1,4,7),true,(72793/500000)⟩, ⟨areaIndex (4,5,7),true,(3251/10000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[196, 57, 192, 185, 194, 10, 163],⟨areaIndex (5,7,9),true,(114463/1000000)⟩⟩, .regular ⟨.polynomial 64,[19, 183, 30, 27, 1, 190, 40],⟨areaIndex (1,3,7),true,(125511/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 28, 3, 191, 18, 184, 41],⟨areaIndex (1,7,9),true,(30763/250000)⟩⟩, .regular ⟨.polynomial 66,[188, 182, 46, 194, 47, 6, 111],⟨areaIndex (1,4,9),true,(12289/62500)⟩⟩,
   .regular ⟨.polynomial 67,[205, 8, 174, 27, 199, 7, 46],⟨areaIndex (0,3,8),true,(52741/500000)⟩⟩, .regular ⟨.polynomial 23,[216, 180, 204, 194, 215, 38, 156],⟨areaIndex (0,2,7),true,(26349/250000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 10, 18, 178, 185, 12, 114],⟨areaIndex (4,8,9),true,(52577/500000)⟩⟩, .regular ⟨.polynomial 24,[219, 18, 16, 203, 218, 182, 165],⟨areaIndex (1,5,7),true,(29959/250000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 7, 179, 183, 187, 19, 154],⟨areaIndex (3,5,7),true,(174849/1000000)⟩⟩, .regular ⟨.polynomial 56,[180, 22, 17, 179, 188, 15, 50],⟨areaIndex (5,8,9),true,(45059/250000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 177, 19, 34, 33, 192, 173],⟨areaIndex (2,7,8),true,(108597/1000000)⟩⟩, .regular ⟨.polynomial 57,[174, 37, 21],⟨areaIndex (0,4,7),false,(533139/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(533139/1000000)⟩, ⟨areaIndex (2,7,8),true,(108597/1000000)⟩, ⟨areaIndex (5,8,9),true,(45059/250000)⟩,
   ⟨areaIndex (3,5,7),true,(174849/1000000)⟩, ⟨areaIndex (1,5,7),true,(29959/250000)⟩, ⟨areaIndex (4,8,9),true,(52577/500000)⟩,
   ⟨areaIndex (0,2,7),true,(26349/250000)⟩, ⟨areaIndex (0,3,8),true,(52741/500000)⟩, ⟨areaIndex (1,4,9),true,(12289/62500)⟩,
   ⟨areaIndex (1,7,9),true,(30763/250000)⟩, ⟨areaIndex (1,3,7),true,(125511/1000000)⟩, ⟨areaIndex (5,7,9),true,(114463/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[175, 209, 17],⟨areaIndex (0,1,8),false,(596763/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 15, 47],⟨areaIndex (0,2,3),true,(219593/500000)⟩⟩,
   .regular ⟨.polynomial 69,[172, 30, 160],⟨areaIndex (0,4,9),false,(422699/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 207, 47],⟨areaIndex (0,2,9),true,(10739/31250)⟩⟩,
   .regular ⟨.polynomial 31,[11, 213, 188],⟨areaIndex (0,3,4),true,(145741/500000)⟩⟩, .regular ⟨.polynomial 70,[32, 44, 42],⟨areaIndex (0,4,5),false,(17493/25000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 200, 58],⟨areaIndex (1,5,8),true,(5499/15625)⟩⟩, .regular ⟨.polynomial 58,[11, 16, 18],⟨areaIndex (1,5,9),true,(357351/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[54, 195, 11],⟨areaIndex (2,3,5),true,(431871/1000000)⟩⟩, .regular ⟨.polynomial 72,[193, 191, 27],⟨areaIndex (3,4,5),true,(139637/500000)⟩⟩,
   .regular ⟨.polynomial 73,[28, 189, 62],⟨areaIndex (4,5,7),true,(162687/500000)⟩⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,3,5),false,(360363/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(360363/500000)⟩, ⟨areaIndex (4,5,7),true,(162687/500000)⟩, ⟨areaIndex (3,4,5),true,(139637/500000)⟩,
   ⟨areaIndex (2,3,5),true,(431871/1000000)⟩, ⟨areaIndex (1,5,9),true,(357351/1000000)⟩, ⟨areaIndex (1,5,8),true,(5499/15625)⟩,
   ⟨areaIndex (0,4,5),false,(17493/25000)⟩, ⟨areaIndex (0,3,4),true,(145741/500000)⟩, ⟨areaIndex (0,2,9),true,(10739/31250)⟩,
   ⟨areaIndex (0,4,9),false,(422699/500000)⟩, ⟨areaIndex (0,2,3),true,(219593/500000)⟩, ⟨areaIndex (0,1,8),false,(596763/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[3],⟨areaIndex (3,4,5),false,(568129/1000000)⟩⟩, .regular ⟨.polynomial 60,[28],⟨areaIndex (2,4,5),false,(218067/250000)⟩⟩,
   .regular ⟨.polynomial 60,[48],⟨areaIndex (2,3,4),false,(147193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[191, 25, 29, 53, 222, 8, 197],⟨areaIndex (5,7,8),true,(71463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[191, 33, 225, 47, 240, 186],⟨areaIndex (0,2,8),false,(619261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[192, 34, 226, 48, 239, 180],⟨areaIndex (1,5,8),false,(306691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[193, 35, 227, 49, 236, 220, 4],⟨areaIndex (2,5,8),false,(596383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[194, 36, 228, 50, 230, 216],⟨areaIndex (4,5,8),true,(93471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[19, 214, 56, 58, 194, 63],⟨areaIndex (0,5,7),false,(452939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[20, 215, 57, 59, 244, 38],⟨areaIndex (1,4,7),true,(146481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 216, 58, 60, 20, 225, 63],⟨areaIndex (2,3,7),true,(170463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[22, 217, 59, 61, 58, 44, 39],⟨areaIndex (2,4,7),true,(43959/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(43959/200000)⟩, ⟨areaIndex (2,3,7),true,(170463/1000000)⟩, ⟨areaIndex (1,4,7),true,(146481/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(452939/1000000)⟩, ⟨areaIndex (4,5,8),true,(93471/1000000)⟩, ⟨areaIndex (2,5,8),false,(596383/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(306691/500000)⟩, ⟨areaIndex (0,2,8),false,(619261/1000000)⟩, ⟨areaIndex (5,7,8),true,(71463/500000)⟩,
   ⟨areaIndex (2,3,4),false,(147193/500000)⟩, ⟨areaIndex (2,4,5),false,(218067/250000)⟩, ⟨areaIndex (3,4,5),false,(568129/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[23, 218, 60, 62, 20, 223, 64],⟨areaIndex (2,7,9),true,(153831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[25, 204, 61, 234, 19, 4],⟨areaIndex (0,5,8),false,(267307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[26, 205, 62, 235, 249, 4],⟨areaIndex (1,4,8),true,(36653/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[27, 206, 63, 236, 25, 42, 4],⟨areaIndex (2,3,8),true,(37903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[28, 207, 64, 237, 24, 48, 3],⟨areaIndex (2,8,9),true,(18527/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[11, 13, 223, 33, 203, 3],⟨areaIndex (0,5,7),false,(89991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[16, 19, 217, 6, 254, 253, 252],⟨areaIndex (0,1,7),true,(157077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[17, 20, 218, 7, 17],⟨areaIndex (4,5,7),false,(559473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[19, 12, 214, 216, 46, 59, 240],⟨areaIndex (0,7,8),true,(35981/250000)⟩⟩, .regular ⟨.polynomial 36,[34, 212],⟨areaIndex (0,2,4),true,(708447/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 213],⟨areaIndex (2,4,5),true,(708447/1000000)⟩⟩, .regular ⟨.polynomial 0,[210, 4, 13],⟨areaIndex (0,4,7),false,(21281/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(21281/40000)⟩, ⟨areaIndex (2,4,5),true,(708447/1000000)⟩, ⟨areaIndex (0,2,4),true,(708447/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(35981/250000)⟩, ⟨areaIndex (4,5,7),false,(559473/1000000)⟩, ⟨areaIndex (0,1,7),true,(157077/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(89991/200000)⟩, ⟨areaIndex (2,8,9),true,(18527/100000)⟩, ⟨areaIndex (2,3,8),true,(37903/200000)⟩,
   ⟨areaIndex (1,4,8),true,(36653/250000)⟩, ⟨areaIndex (0,5,8),false,(267307/500000)⟩, ⟨areaIndex (2,7,9),true,(153831/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[211, 245, 9],⟨areaIndex (0,1,8),false,(595971/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 4, 231],⟨areaIndex (0,1,8),true,(394001/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 52, 15],⟨areaIndex (0,2,3),true,(445627/1000000)⟩⟩, .regular ⟨.polynomial 61,[45, 6, 40],⟨areaIndex (0,2,8),true,(357917/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[46, 244, 15],⟨areaIndex (0,2,9),true,(352227/1000000)⟩⟩, .regular ⟨.polynomial 42,[250, 8, 220],⟨areaIndex (0,4,7),true,(82481/250000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 229, 45],⟨areaIndex (2,3,5),true,(54789/125000)⟩⟩, .regular ⟨.polynomial 44,[230, 44, 27],⟨areaIndex (2,5,8),true,(344523/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[231, 19, 55],⟨areaIndex (2,5,9),true,(180647/500000)⟩⟩, .regular ⟨.polynomial 74,[229, 227, 25],⟨areaIndex (3,4,5),true,(279471/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 225, 30],⟨areaIndex (4,5,7),true,(329397/1000000)⟩⟩, .regular ⟨.polynomial 75,[27, 52, 49],⟨areaIndex (4,5,9),true,(378861/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(378861/1000000)⟩, ⟨areaIndex (4,5,7),true,(329397/1000000)⟩, ⟨areaIndex (3,4,5),true,(279471/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(180647/500000)⟩, ⟨areaIndex (2,5,8),true,(344523/1000000)⟩, ⟨areaIndex (2,3,5),true,(54789/125000)⟩,
   ⟨areaIndex (0,4,7),true,(82481/250000)⟩, ⟨areaIndex (0,2,9),true,(352227/1000000)⟩, ⟨areaIndex (0,2,8),true,(357917/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(445627/1000000)⟩, ⟨areaIndex (0,1,8),true,(394001/1000000)⟩, ⟨areaIndex (0,1,8),false,(595971/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 3,[271, 242, 17, 21, 11],⟨areaIndex (1,4,7),true,(73469/500000)⟩⟩, .regular ⟨.polynomial 4,[273, 69, 15, 248, 218],⟨areaIndex (1,2,4),true,(59111/500000)⟩⟩,
   .regular ⟨.polynomial 47,[65, 5, 241, 15, 38],⟨areaIndex (2,4,9),true,(77723/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 234, 242, 5, 36],⟨areaIndex (3,5,9),true,(56689/250000)⟩⟩,
   .regular ⟨.polynomial 63,[263, 25, 261, 249, 227],⟨areaIndex (4,5,8),true,(93559/1000000)⟩⟩, .regular ⟨.polynomial 9,[276, 232, 262, 4, 17],⟨areaIndex (1,4,8),true,(146999/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[20, 237, 49, 3, 51],⟨areaIndex (2,3,4),true,(13153/100000)⟩⟩, .regular ⟨.polynomial 10,[21, 234, 264, 31, 19],⟨areaIndex (2,4,8),true,(8113/50000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 260, 239, 62, 247, 14, 214],⟨areaIndex (0,3,7),true,(172277/1000000)⟩⟩, .regular ⟨.polynomial 15,[240, 17, 6, 64, 248, 266, 42],⟨areaIndex (0,8,9),true,(49537/250000)⟩⟩,
   .regular ⟨.polynomial 19,[266, 66, 262, 255, 264, 9, 233],⟨areaIndex (5,7,9),true,(2887/25000)⟩⟩, .regular ⟨.polynomial 64,[20, 253, 31, 28, 66, 260, 42],⟨areaIndex (1,3,7),true,(26167/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(26167/200000)⟩, ⟨areaIndex (5,7,9),true,(2887/25000)⟩, ⟨areaIndex (0,8,9),true,(49537/250000)⟩,
   ⟨areaIndex (0,3,7),true,(172277/1000000)⟩, ⟨areaIndex (2,4,8),true,(8113/50000)⟩, ⟨areaIndex (2,3,4),true,(13153/100000)⟩,
   ⟨areaIndex (1,4,8),true,(146999/1000000)⟩, ⟨areaIndex (4,5,8),true,(93559/1000000)⟩, ⟨areaIndex (3,5,9),true,(56689/250000)⟩,
   ⟨areaIndex (2,4,9),true,(77723/500000)⟩, ⟨areaIndex (1,2,4),true,(59111/500000)⟩, ⟨areaIndex (1,4,7),true,(73469/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 65,[31, 29, 2, 261, 19, 254, 43],⟨areaIndex (1,7,9),true,(8103/62500)⟩⟩, .regular ⟨.polynomial 66,[258, 252, 13, 264, 53, 6, 49],⟨areaIndex (1,4,9),true,(203653/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[275, 6, 244, 28, 269, 7, 48],⟨areaIndex (0,3,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 77,[242, 265, 257, 28, 9, 250, 44],⟨areaIndex (1,4,7),true,(1479/10000)⟩⟩,
   .regular ⟨.polynomial 23,[287, 251, 275, 265, 286, 40, 227],⟨areaIndex (0,2,7),true,(106209/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 9, 20, 249, 256, 12, 53],⟨areaIndex (4,8,9),true,(109743/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[290, 19, 16, 274, 289, 253, 236],⟨areaIndex (1,5,7),true,(7527/62500)⟩⟩, .regular ⟨.polynomial 68,[12, 8, 250, 254, 258, 20, 225],⟨areaIndex (3,5,7),true,(178013/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[251, 24, 17, 250, 259, 15, 53],⟨areaIndex (5,8,9),true,(93751/500000)⟩⟩, .regular ⟨.polynomial 25,[293, 248, 19, 36, 35, 263, 244],⟨areaIndex (2,7,8),true,(109563/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[245, 39, 6],⟨areaIndex (0,4,7),false,(265303/500000)⟩⟩, .regular ⟨.polynomial 27,[246, 280, 17],⟨areaIndex (0,1,8),false,(9306/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(9306/15625)⟩, ⟨areaIndex (0,4,7),false,(265303/500000)⟩, ⟨areaIndex (2,7,8),true,(109563/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93751/500000)⟩, ⟨areaIndex (3,5,7),true,(178013/1000000)⟩, ⟨areaIndex (1,5,7),true,(7527/62500)⟩,
   ⟨areaIndex (4,8,9),true,(109743/1000000)⟩, ⟨areaIndex (0,2,7),true,(106209/1000000)⟩, ⟨areaIndex (1,4,7),true,(1479/10000)⟩,
   ⟨areaIndex (0,3,8),true,(106857/1000000)⟩, ⟨areaIndex (1,4,9),true,(203653/1000000)⟩, ⟨areaIndex (1,7,9),true,(8103/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[7, 15, 49],⟨areaIndex (0,2,3),true,(448949/1000000)⟩⟩, .regular ⟨.polynomial 78,[243, 8, 31],⟨areaIndex (2,4,7),false,(111361/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 278, 49],⟨areaIndex (0,2,9),true,(4413/12500)⟩⟩, .regular ⟨.polynomial 70,[33, 45, 43],⟨areaIndex (0,4,5),false,(42469/62500)⟩⟩,
   .regular ⟨.polynomial 33,[9, 270, 60],⟨areaIndex (1,5,8),true,(178179/500000)⟩⟩, .regular ⟨.polynomial 58,[10, 16, 18],⟨areaIndex (1,5,9),true,(9139/25000)⟩⟩,
   .regular ⟨.polynomial 79,[64, 236, 33],⟨areaIndex (4,5,9),false,(408487/500000)⟩⟩, .regular ⟨.polynomial 34,[266, 54, 20],⟨areaIndex (2,5,9),true,(362311/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[264, 262, 27],⟨areaIndex (3,4,5),true,(279559/1000000)⟩⟩, .regular ⟨.polynomial 73,[28, 260, 65],⟨areaIndex (4,5,7),true,(65897/200000)⟩⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (2,3,5),false,(720441/1000000)⟩⟩, .regular ⟨.polynomial 60,[28],⟨areaIndex (2,4,5),false,(86847/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(86847/100000)⟩, ⟨areaIndex (2,3,5),false,(720441/1000000)⟩, ⟨areaIndex (4,5,7),true,(65897/200000)⟩,
   ⟨areaIndex (3,4,5),true,(279559/1000000)⟩, ⟨areaIndex (2,5,9),true,(362311/1000000)⟩, ⟨areaIndex (4,5,9),false,(408487/500000)⟩,
   ⟨areaIndex (1,5,9),true,(9139/25000)⟩, ⟨areaIndex (1,5,8),true,(178179/500000)⟩, ⟨areaIndex (0,4,5),false,(42469/62500)⟩,
   ⟨areaIndex (0,2,9),true,(4413/12500)⟩, ⟨areaIndex (2,4,7),false,(111361/250000)⟩, ⟨areaIndex (0,2,3),true,(448949/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 60,[49],⟨areaIndex (2,3,4),false,(291553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[261, 25, 28, 54, 292, 8, 267],⟨areaIndex (5,7,8),true,(144529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[261, 32, 295, 48, 310, 256],⟨areaIndex (0,2,8),false,(618017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[262, 33, 296, 49, 309, 250],⟨areaIndex (1,5,8),false,(612007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[263, 34, 297, 50, 306, 290, 4],⟨areaIndex (2,5,8),false,(296157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[264, 35, 298, 51, 300, 286],⟨areaIndex (4,5,8),true,(46801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[18, 284, 57, 59, 264, 64],⟨areaIndex (0,5,7),false,(447399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[19, 285, 58, 60, 18, 294, 63],⟨areaIndex (2,3,7),true,(34807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[20, 286, 59, 61, 58, 42, 36],⟨areaIndex (2,4,7),true,(221999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[21, 287, 60, 62, 18, 292, 64],⟨areaIndex (2,7,9),true,(157939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[23, 273, 61, 303, 18, 3],⟨areaIndex (0,5,8),false,(259863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[24, 274, 62, 304, 318, 31],⟨areaIndex (1,4,8),true,(3689/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(3689/25000)⟩, ⟨areaIndex (0,5,8),false,(259863/500000)⟩, ⟨areaIndex (2,7,9),true,(157939/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(221999/1000000)⟩, ⟨areaIndex (2,3,7),true,(34807/200000)⟩, ⟨areaIndex (0,5,7),false,(447399/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(46801/500000)⟩, ⟨areaIndex (2,5,8),false,(296157/500000)⟩, ⟨areaIndex (1,5,8),false,(612007/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(618017/1000000)⟩, ⟨areaIndex (5,7,8),true,(144529/1000000)⟩, ⟨areaIndex (2,3,4),false,(291553/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[25, 275, 63, 305, 23, 41, 4],⟨areaIndex (2,3,8),true,(97307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[9, 11, 291, 30, 271, 2],⟨areaIndex (0,5,7),false,(88123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 16, 285, 5, 322, 321, 320],⟨areaIndex (0,1,7),true,(78679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 17, 286, 6, 15],⟨areaIndex (4,5,7),false,(553471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[0, 14, 279, 10, 49, 20, 6],⟨areaIndex (2,8,9),true,(190627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 32, 35, 11, 59, 309, 305],⟨areaIndex (0,7,8),true,(1179/8000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 281],⟨areaIndex (0,2,4),true,(709413/1000000)⟩⟩, .regular ⟨.polynomial 37,[33, 282],⟨areaIndex (2,4,5),true,(709413/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[279, 5, 40],⟨areaIndex (0,4,7),false,(21213/40000)⟩⟩, .regular ⟨.polynomial 38,[280, 314, 9],⟨areaIndex (0,1,8),false,(595023/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 4, 300],⟨areaIndex (0,1,8),true,(397733/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 5, 301],⟨areaIndex (0,1,7),false,(44331/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(44331/125000)⟩, ⟨areaIndex (0,1,8),true,(397733/1000000)⟩, ⟨areaIndex (0,1,8),false,(595023/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(21213/40000)⟩, ⟨areaIndex (2,4,5),true,(709413/1000000)⟩, ⟨areaIndex (0,2,4),true,(709413/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1179/8000)⟩, ⟨areaIndex (2,8,9),true,(190627/1000000)⟩, ⟨areaIndex (4,5,7),false,(553471/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(78679/500000)⟩, ⟨areaIndex (0,5,7),false,(88123/200000)⟩, ⟨areaIndex (2,3,8),true,(97307/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[43, 51, 16],⟨areaIndex (0,2,3),true,(452521/1000000)⟩⟩, .regular ⟨.polynomial 61,[44, 7, 39],⟨areaIndex (0,2,8),true,(363147/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 314, 16],⟨areaIndex (0,2,9),true,(89287/250000)⟩⟩, .regular ⟨.polynomial 42,[320, 9, 290],⟨areaIndex (0,4,7),true,(2667/8000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 299, 44],⟨areaIndex (2,3,5),true,(55631/125000)⟩⟩, .regular ⟨.polynomial 44,[300, 43, 27],⟨areaIndex (2,5,8),true,(86773/250000)⟩⟩,
   .regular ⟨.polynomial 45,[301, 20, 55],⟨areaIndex (2,5,9),true,(366419/1000000)⟩⟩, .regular ⟨.polynomial 74,[299, 297, 25],⟨areaIndex (3,4,5),true,(139801/500000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 295, 30],⟨areaIndex (4,5,7),true,(331131/1000000)⟩⟩, .regular ⟨.polynomial 75,[27, 51, 48],⟨areaIndex (4,5,9),true,(390847/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[342, 67, 15, 317, 287],⟨areaIndex (1,2,4),true,(11893/100000)⟩⟩, .regular ⟨.polynomial 47,[64, 4, 310, 15, 36],⟨areaIndex (2,4,9),true,(158473/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(158473/1000000)⟩, ⟨areaIndex (1,2,4),true,(11893/100000)⟩, ⟨areaIndex (4,5,9),true,(390847/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(331131/1000000)⟩, ⟨areaIndex (3,4,5),true,(139801/500000)⟩, ⟨areaIndex (2,5,9),true,(366419/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(86773/250000)⟩, ⟨areaIndex (2,3,5),true,(55631/125000)⟩, ⟨areaIndex (0,4,7),true,(2667/8000)⟩,
   ⟨areaIndex (0,2,9),true,(89287/250000)⟩, ⟨areaIndex (0,2,8),true,(363147/1000000)⟩, ⟨areaIndex (0,2,3),true,(452521/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 7,[7, 303, 311, 4, 35],⟨areaIndex (3,5,9),true,(231149/1000000)⟩⟩, .regular ⟨.polynomial 63,[332, 25, 330, 318, 296],⟨areaIndex (4,5,8),true,(18733/200000)⟩⟩,
   .regular ⟨.polynomial 9,[345, 301, 331, 58, 17],⟨areaIndex (1,4,8),true,(147639/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 302, 332, 30, 18],⟨areaIndex (2,4,8),true,(20417/125000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 307, 4, 8, 45],⟨areaIndex (2,3,4),true,(134991/1000000)⟩⟩, .regular ⟨.polynomial 80,[17, 51, 60, 61, 13],⟨areaIndex (1,2,7),false,(1707/4000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 330, 309, 61, 317, 14, 284],⟨areaIndex (0,3,7),true,(1397/8000)⟩⟩, .regular ⟨.polynomial 15,[310, 17, 7, 64, 318, 336, 42],⟨areaIndex (0,8,9),true,(3181/15625)⟩⟩,
   .regular ⟨.polynomial 19,[336, 66, 332, 325, 334, 64, 303],⟨areaIndex (5,7,9),true,(116369/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 323, 32, 30, 66, 330, 42],⟨areaIndex (1,3,7),true,(4179/31250)⟩⟩,
   .regular ⟨.polynomial 65,[29, 31, 2, 331, 19, 324, 43],⟨areaIndex (1,7,9),true,(33229/250000)⟩⟩, .regular ⟨.polynomial 66,[328, 322, 13, 334, 53, 6, 48],⟨areaIndex (1,4,9),true,(26067/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(26067/125000)⟩, ⟨areaIndex (1,7,9),true,(33229/250000)⟩, ⟨areaIndex (1,3,7),true,(4179/31250)⟩,
   ⟨areaIndex (5,7,9),true,(116369/1000000)⟩, ⟨areaIndex (0,8,9),true,(3181/15625)⟩, ⟨areaIndex (0,3,7),true,(1397/8000)⟩,
   ⟨areaIndex (1,2,7),false,(1707/4000)⟩, ⟨areaIndex (2,3,4),true,(134991/1000000)⟩, ⟨areaIndex (2,4,8),true,(20417/125000)⟩,
   ⟨areaIndex (1,4,8),true,(147639/1000000)⟩, ⟨areaIndex (4,5,8),true,(18733/200000)⟩, ⟨areaIndex (3,5,9),true,(231149/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 67,[345, 8, 314, 29, 339, 7, 48],⟨areaIndex (0,3,8),true,(107913/1000000)⟩⟩, .regular ⟨.polynomial 77,[312, 335, 327, 29, 10, 320, 44],⟨areaIndex (1,4,7),true,(9323/62500)⟩⟩,
   .regular ⟨.polynomial 23,[357, 321, 345, 335, 356, 41, 297],⟨areaIndex (0,2,7),true,(53221/500000)⟩⟩, .regular ⟨.polynomial 55,[14, 11, 20, 319, 326, 13, 52],⟨areaIndex (4,8,9),true,(27949/250000)⟩⟩,
   .regular ⟨.polynomial 24,[360, 19, 17, 344, 359, 323, 306],⟨areaIndex (1,5,7),true,(12069/100000)⟩⟩, .regular ⟨.polynomial 68,[12, 8, 320, 324, 328, 20, 295],⟨areaIndex (3,5,7),true,(90119/500000)⟩⟩,
   .regular ⟨.polynomial 56,[321, 24, 18, 320, 329, 16, 53],⟨areaIndex (5,8,9),true,(191143/1000000)⟩⟩, .regular ⟨.polynomial 25,[363, 318, 20, 37, 36, 333, 314],⟨areaIndex (2,7,8),true,(27571/250000)⟩⟩,
   .regular ⟨.polynomial 57,[315, 41, 6],⟨areaIndex (0,4,7),false,(529057/1000000)⟩⟩, .regular ⟨.polynomial 57,[316, 29, 7],⟨areaIndex (0,1,7),false,(4413/12500)⟩⟩,
   .regular ⟨.polynomial 27,[317, 351, 19],⟨areaIndex (0,1,8),false,(9296/15625)⟩⟩, .regular ⟨.polynomial 29,[8, 16, 51],⟨areaIndex (0,2,3),true,(227551/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(227551/500000)⟩, ⟨areaIndex (0,1,8),false,(9296/15625)⟩, ⟨areaIndex (0,1,7),false,(4413/12500)⟩,
   ⟨areaIndex (0,4,7),false,(529057/1000000)⟩, ⟨areaIndex (2,7,8),true,(27571/250000)⟩, ⟨areaIndex (5,8,9),true,(191143/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(90119/500000)⟩, ⟨areaIndex (1,5,7),true,(12069/100000)⟩, ⟨areaIndex (4,8,9),true,(27949/250000)⟩,
   ⟨areaIndex (0,2,7),true,(53221/500000)⟩, ⟨areaIndex (1,4,7),true,(9323/62500)⟩, ⟨areaIndex (0,3,8),true,(107913/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 78,[314, 9, 32],⟨areaIndex (2,4,7),false,(2761/6250)⟩⟩, .regular ⟨.polynomial 30,[10, 349, 51],⟨areaIndex (0,2,9),true,(357381/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[34, 48, 46],⟨areaIndex (0,4,5),false,(660711/1000000)⟩⟩, .regular ⟨.polynomial 81,[21, 13, 2],⟨areaIndex (1,2,4),false,(359671/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 342, 62],⟨areaIndex (1,5,8),true,(358219/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 18, 20],⟨areaIndex (1,5,9),true,(14799/40000)⟩⟩,
   .regular ⟨.polynomial 79,[66, 308, 35],⟨areaIndex (4,5,9),false,(808051/1000000)⟩⟩, .regular ⟨.polynomial 34,[338, 57, 22],⟨areaIndex (2,5,9),true,(91827/250000)⟩⟩,
   .regular ⟨.polynomial 72,[336, 334, 30],⟨areaIndex (3,4,5),true,(55933/200000)⟩⟩, .regular ⟨.polynomial 73,[31, 332, 67],⟨areaIndex (4,5,7),true,(165597/500000)⟩⟩,
   .support 82 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [12, 28] ⟨areaIndex (0,1,2),false,(605719/1000000)⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,5),false,(144067/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(144067/200000)⟩, ⟨areaIndex (0,1,2),false,(605719/1000000)⟩, ⟨areaIndex (4,5,7),true,(165597/500000)⟩,
   ⟨areaIndex (3,4,5),true,(55933/200000)⟩, ⟨areaIndex (2,5,9),true,(91827/250000)⟩, ⟨areaIndex (4,5,9),false,(808051/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(14799/40000)⟩, ⟨areaIndex (1,5,8),true,(358219/1000000)⟩, ⟨areaIndex (1,2,4),false,(359671/500000)⟩,
   ⟨areaIndex (0,4,5),false,(660711/1000000)⟩, ⟨areaIndex (0,2,9),true,(357381/1000000)⟩, ⟨areaIndex (2,4,7),false,(2761/6250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 60,[31],⟨areaIndex (2,4,5),false,(865009/1000000)⟩⟩, .regular ⟨.polynomial 60,[53],⟨areaIndex (2,3,4),false,(290587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[334, 28, 31, 59, 365, 9, 340],⟨areaIndex (5,7,8),true,(91/625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[334, 25, 47, 60, 4, 11],⟨areaIndex (1,2,7),false,(412061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[335, 37, 369, 53, 384, 330],⟨areaIndex (0,2,8),false,(308671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[336, 38, 370, 54, 383, 324],⟨areaIndex (1,5,8),false,(611261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[337, 39, 371, 55, 380, 364, 5],⟨areaIndex (2,5,8),false,(589113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[338, 40, 372, 56, 374, 360],⟨areaIndex (4,5,8),true,(46837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[21, 358, 62, 65, 338, 69],⟨areaIndex (0,5,7),false,(438343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[22, 359, 63, 66, 21, 368, 68],⟨areaIndex (2,3,7),true,(88239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[23, 360, 64, 67, 63, 47, 42],⟨areaIndex (2,4,7),true,(222977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[24, 361, 65, 68, 21, 366, 66],⟨areaIndex (2,7,9),true,(40037/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(40037/250000)⟩, ⟨areaIndex (2,4,7),true,(222977/1000000)⟩, ⟨areaIndex (2,3,7),true,(88239/500000)⟩,
   ⟨areaIndex (0,5,7),false,(438343/1000000)⟩, ⟨areaIndex (4,5,8),true,(46837/500000)⟩, ⟨areaIndex (2,5,8),false,(589113/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(611261/1000000)⟩, ⟨areaIndex (0,2,8),false,(308671/500000)⟩, ⟨areaIndex (1,2,7),false,(412061/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(91/625)⟩, ⟨areaIndex (2,3,4),false,(290587/1000000)⟩, ⟨areaIndex (2,4,5),false,(865009/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[27, 347, 66, 377, 21, 3],⟨areaIndex (0,5,8),false,(12637/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[28, 348, 67, 378, 392, 35],⟨areaIndex (1,4,8),true,(29643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[29, 349, 68, 379, 26, 45, 4],⟨areaIndex (2,3,8),true,(99277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[9, 12, 365, 34, 345, 2],⟨areaIndex (0,5,7),false,(437469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 18, 359, 5, 396, 395, 394],⟨areaIndex (0,1,7),true,(31523/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 19, 360, 6, 16],⟨areaIndex (4,5,7),false,(68629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[0, 15, 353, 10, 54, 22, 6],⟨areaIndex (2,8,9),true,(194133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 36, 39, 11, 63, 383, 379],⟨areaIndex (0,7,8),true,(7493/50000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 355],⟨areaIndex (0,2,4),true,(355067/500000)⟩⟩, .regular ⟨.polynomial 37,[37, 356],⟨areaIndex (2,4,5),true,(355067/500000)⟩⟩,
   .regular ⟨.polynomial 0,[353, 5, 44],⟨areaIndex (0,4,7),false,(661/1250)⟩⟩, .regular ⟨.polynomial 39,[6, 3, 373],⟨areaIndex (0,1,8),true,(16019/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(16019/40000)⟩, ⟨areaIndex (0,4,7),false,(661/1250)⟩, ⟨areaIndex (2,4,5),true,(355067/500000)⟩,
   ⟨areaIndex (0,2,4),true,(355067/500000)⟩, ⟨areaIndex (0,7,8),true,(7493/50000)⟩, ⟨areaIndex (2,8,9),true,(194133/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(68629/125000)⟩, ⟨areaIndex (0,1,7),true,(31523/200000)⟩, ⟨areaIndex (0,5,7),false,(437469/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(99277/500000)⟩, ⟨areaIndex (1,4,8),true,(29643/200000)⟩, ⟨areaIndex (0,5,8),false,(12637/25000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[45, 53, 14],⟨areaIndex (0,2,3),true,(91509/200000)⟩⟩, .regular ⟨.polynomial 61,[46, 5, 41],⟨areaIndex (0,2,8),true,(183293/500000)⟩⟩,
   .regular ⟨.polynomial 41,[47, 386, 14],⟨areaIndex (0,2,9),true,(35959/100000)⟩⟩, .regular ⟨.polynomial 42,[392, 7, 362],⟨areaIndex (0,4,7),true,(16793/50000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 371, 46],⟨areaIndex (2,3,5),true,(112429/250000)⟩⟩, .regular ⟨.polynomial 44,[372, 45, 26],⟨areaIndex (2,5,8),true,(87221/250000)⟩⟩,
   .regular ⟨.polynomial 45,[373, 18, 57],⟨areaIndex (2,5,9),true,(369517/1000000)⟩⟩, .regular ⟨.polynomial 74,[371, 369, 23],⟨areaIndex (3,4,5),true,(139837/500000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 367, 29],⟨areaIndex (4,5,7),true,(166137/500000)⟩⟩, .regular ⟨.polynomial 75,[25, 53, 50],⟨areaIndex (4,5,9),true,(396613/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[414, 70, 13, 389, 359],⟨areaIndex (1,2,4),true,(59723/500000)⟩⟩, .regular ⟨.polynomial 47,[66, 4, 382, 13, 35],⟨areaIndex (2,4,9),true,(16093/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(16093/100000)⟩, ⟨areaIndex (1,2,4),true,(59723/500000)⟩, ⟨areaIndex (4,5,9),true,(396613/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(166137/500000)⟩, ⟨areaIndex (3,4,5),true,(139837/500000)⟩, ⟨areaIndex (2,5,9),true,(369517/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(87221/250000)⟩, ⟨areaIndex (2,3,5),true,(112429/250000)⟩, ⟨areaIndex (0,4,7),true,(16793/50000)⟩,
   ⟨areaIndex (0,2,9),true,(35959/100000)⟩, ⟨areaIndex (0,2,8),true,(183293/500000)⟩, ⟨areaIndex (0,2,3),true,(91509/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 7,[7, 375, 383, 4, 34],⟨areaIndex (3,5,9),true,(46687/200000)⟩⟩, .regular ⟨.polynomial 63,[404, 23, 402, 390, 368],⟨areaIndex (4,5,8),true,(46869/500000)⟩⟩,
   .regular ⟨.polynomial 9,[417, 373, 403, 60, 15],⟨areaIndex (1,4,8),true,(148287/1000000)⟩⟩, .regular ⟨.polynomial 10,[18, 374, 404, 28, 16],⟨areaIndex (2,4,8),true,(82053/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 379, 4, 8, 45],⟨areaIndex (2,3,4),true,(137429/1000000)⟩⟩, .regular ⟨.polynomial 14,[0, 401, 380, 62, 388, 13, 355],⟨areaIndex (0,3,7),true,(2753/15625)⟩⟩,
   .regular ⟨.polynomial 15,[381, 16, 6, 65, 389, 407, 40],⟨areaIndex (0,8,9),true,(4137/20000)⟩⟩, .regular ⟨.polynomial 19,[407, 67, 403, 396, 405, 65, 374],⟨areaIndex (5,7,9),true,(58527/500000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 394, 29, 27, 67, 401, 39],⟨areaIndex (1,3,7),true,(135877/1000000)⟩⟩, .regular ⟨.polynomial 65,[26, 28, 2, 402, 18, 395, 40],⟨areaIndex (1,7,9),true,(8431/62500)⟩⟩,
   .regular ⟨.polynomial 66,[399, 393, 12, 405, 52, 5, 46],⟨areaIndex (1,4,9),true,(21139/100000)⟩⟩, .regular ⟨.polynomial 67,[416, 7, 385, 26, 410, 6, 46],⟨areaIndex (0,3,8),true,(108767/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(108767/1000000)⟩, ⟨areaIndex (1,4,9),true,(21139/100000)⟩, ⟨areaIndex (1,7,9),true,(8431/62500)⟩,
   ⟨areaIndex (1,3,7),true,(135877/1000000)⟩, ⟨areaIndex (5,7,9),true,(58527/500000)⟩, ⟨areaIndex (0,8,9),true,(4137/20000)⟩,
   ⟨areaIndex (0,3,7),true,(2753/15625)⟩, ⟨areaIndex (2,3,4),true,(137429/1000000)⟩, ⟨areaIndex (2,4,8),true,(82053/500000)⟩,
   ⟨areaIndex (1,4,8),true,(148287/1000000)⟩, ⟨areaIndex (4,5,8),true,(46869/500000)⟩, ⟨areaIndex (3,5,9),true,(46687/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 77,[383, 406, 398, 26, 9, 391, 41],⟨areaIndex (1,4,7),true,(30039/200000)⟩⟩, .regular ⟨.polynomial 23,[428, 392, 416, 406, 427, 38, 368],⟨areaIndex (0,2,7),true,(21309/200000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 10, 19, 390, 397, 12, 50],⟨areaIndex (4,8,9),true,(11299/100000)⟩⟩, .regular ⟨.polynomial 24,[431, 18, 16, 415, 430, 394, 377],⟨areaIndex (1,5,7),true,(24173/200000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 8, 391, 395, 399, 19, 366],⟨areaIndex (3,5,7),true,(9091/50000)⟩⟩, .regular ⟨.polynomial 56,[392, 23, 17, 391, 400, 15, 51],⟨areaIndex (5,8,9),true,(193161/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[434, 389, 19, 34, 33, 404, 385],⟨areaIndex (2,7,8),true,(11081/100000)⟩⟩, .regular ⟨.polynomial 57,[386, 38, 6],⟨areaIndex (0,4,7),false,(527773/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[387, 28, 7],⟨areaIndex (0,1,7),false,(43691/125000)⟩⟩, .regular ⟨.polynomial 27,[388, 422, 18],⟨areaIndex (0,1,8),false,(74287/125000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 16, 48],⟨areaIndex (0,2,3),true,(91843/200000)⟩⟩, .regular ⟨.polynomial 78,[385, 9, 31],⟨areaIndex (2,4,7),false,(109793/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(109793/250000)⟩, ⟨areaIndex (0,2,3),true,(91843/200000)⟩, ⟨areaIndex (0,1,8),false,(74287/125000)⟩,
   ⟨areaIndex (0,1,7),false,(43691/125000)⟩, ⟨areaIndex (0,4,7),false,(527773/1000000)⟩, ⟨areaIndex (2,7,8),true,(11081/100000)⟩,
   ⟨areaIndex (5,8,9),true,(193161/1000000)⟩, ⟨areaIndex (3,5,7),true,(9091/50000)⟩, ⟨areaIndex (1,5,7),true,(24173/200000)⟩,
   ⟨areaIndex (4,8,9),true,(11299/100000)⟩, ⟨areaIndex (0,2,7),true,(21309/200000)⟩, ⟨areaIndex (1,4,7),true,(30039/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[10, 420, 48],⟨areaIndex (0,2,9),true,(359693/1000000)⟩⟩, .regular ⟨.polynomial 70,[33, 45, 43],⟨areaIndex (0,4,5),false,(650641/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[58, 13, 2],⟨areaIndex (1,2,4),false,(350519/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 413, 60],⟨areaIndex (1,5,8),true,(71893/200000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 18, 20],⟨areaIndex (1,5,9),true,(74563/200000)⟩⟩, .regular ⟨.polynomial 79,[64, 379, 34],⟨areaIndex (4,5,9),false,(200373/250000)⟩⟩,
   .regular ⟨.polynomial 34,[409, 54, 22],⟨areaIndex (2,5,9),true,(185101/500000)⟩⟩, .regular ⟨.polynomial 72,[407, 405, 29],⟨areaIndex (3,4,5),true,(139869/500000)⟩⟩,
   .regular ⟨.polynomial 73,[30, 403, 65],⟨areaIndex (4,5,7),true,(166169/500000)⟩⟩, .support 82 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [12, 65] ⟨areaIndex (0,1,2),false,(23411/40000)⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,5),false,(360131/500000)⟩⟩, .regular ⟨.polynomial 60,[30],⟨areaIndex (2,4,5),false,(862571/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(862571/1000000)⟩, ⟨areaIndex (2,3,5),false,(360131/500000)⟩, ⟨areaIndex (0,1,2),false,(23411/40000)⟩,
   ⟨areaIndex (4,5,7),true,(166169/500000)⟩, ⟨areaIndex (3,4,5),true,(139869/500000)⟩, ⟨areaIndex (2,5,9),true,(185101/500000)⟩,
   ⟨areaIndex (4,5,9),false,(200373/250000)⟩, ⟨areaIndex (1,5,9),true,(74563/200000)⟩, ⟨areaIndex (1,5,8),true,(71893/200000)⟩,
   ⟨areaIndex (1,2,4),false,(350519/500000)⟩, ⟨areaIndex (0,4,5),false,(650641/1000000)⟩, ⟨areaIndex (0,2,9),true,(359693/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 60,[50],⟨areaIndex (2,3,4),false,(144933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[405, 28, 31, 56, 436, 9, 411],⟨areaIndex (5,7,8),true,(73161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[405, 25, 46, 57, 4, 11],⟨areaIndex (1,2,7),false,(7969/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[406, 36, 440, 51, 455, 401],⟨areaIndex (0,2,8),false,(308329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[407, 37, 441, 52, 450, 434, 4],⟨areaIndex (2,5,8),false,(146659/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[408, 38, 442, 53, 444, 430],⟨areaIndex (4,5,8),true,(46873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[20, 428, 58, 61, 408, 65],⟨areaIndex (0,5,7),false,(434287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 429, 59, 62, 20, 438, 64],⟨areaIndex (2,3,7),true,(89151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[22, 430, 60, 63, 59, 45, 40],⟨areaIndex (2,4,7),true,(8949/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[23, 431, 61, 64, 20, 436, 62],⟨areaIndex (2,7,9),true,(32311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[26, 417, 62, 447, 20, 3],⟨areaIndex (0,5,8),false,(248933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[27, 418, 63, 448, 462, 34],⟨areaIndex (1,4,8),true,(148757/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(148757/1000000)⟩, ⟨areaIndex (0,5,8),false,(248933/500000)⟩, ⟨areaIndex (2,7,9),true,(32311/200000)⟩,
   ⟨areaIndex (2,4,7),true,(8949/40000)⟩, ⟨areaIndex (2,3,7),true,(89151/500000)⟩, ⟨areaIndex (0,5,7),false,(434287/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(46873/500000)⟩, ⟨areaIndex (2,5,8),false,(146659/250000)⟩, ⟨areaIndex (0,2,8),false,(308329/500000)⟩,
   ⟨areaIndex (1,2,7),false,(7969/20000)⟩, ⟨areaIndex (5,7,8),true,(73161/500000)⟩, ⟨areaIndex (2,3,4),false,(144933/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[28, 419, 64, 449, 25, 43, 4],⟨areaIndex (2,3,8),true,(201333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 16, 428, 4, 465, 464, 463],⟨areaIndex (0,1,7),true,(78899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[14, 17, 429, 5, 14],⟨areaIndex (2,4,7),false,(437233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 18, 430, 6, 15],⟨areaIndex (4,5,7),false,(272923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[0, 14, 423, 10, 52, 21, 6],⟨areaIndex (2,8,9),true,(49173/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 35, 38, 11, 61, 453, 449],⟨areaIndex (0,7,8),true,(151529/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 425],⟨areaIndex (0,2,4),true,(35533/50000)⟩⟩, .regular ⟨.polynomial 37,[36, 426],⟨areaIndex (2,4,5),true,(35533/50000)⟩⟩,
   .regular ⟨.polynomial 0,[423, 6, 43],⟨areaIndex (0,4,7),false,(52759/100000)⟩⟩, .regular ⟨.polynomial 39,[7, 3, 443],⟨areaIndex (0,1,8),true,(402327/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 52, 14],⟨areaIndex (0,2,3),true,(461039/1000000)⟩⟩, .regular ⟨.polynomial 61,[45, 5, 40],⟨areaIndex (0,2,8),true,(92221/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(92221/250000)⟩, ⟨areaIndex (0,2,3),true,(461039/1000000)⟩, ⟨areaIndex (0,1,8),true,(402327/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(52759/100000)⟩, ⟨areaIndex (2,4,5),true,(35533/50000)⟩, ⟨areaIndex (0,2,4),true,(35533/50000)⟩,
   ⟨areaIndex (0,7,8),true,(151529/1000000)⟩, ⟨areaIndex (2,8,9),true,(49173/250000)⟩, ⟨areaIndex (4,5,7),false,(272923/500000)⟩,
   ⟨areaIndex (2,4,7),false,(437233/1000000)⟩, ⟨areaIndex (0,1,7),true,(78899/500000)⟩, ⟨areaIndex (2,3,8),true,(201333/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 41,[46, 456, 14],⟨areaIndex (0,2,9),true,(3611/10000)⟩⟩, .regular ⟨.polynomial 42,[462, 7, 432],⟨areaIndex (0,4,7),true,(337529/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 441, 45],⟨areaIndex (2,3,5),true,(226561/500000)⟩⟩, .regular ⟨.polynomial 44,[442, 44, 25],⟨areaIndex (2,5,8),true,(87533/250000)⟩⟩,
   .regular ⟨.polynomial 45,[443, 18, 56],⟨areaIndex (2,5,9),true,(371609/1000000)⟩⟩, .regular ⟨.polynomial 74,[441, 439, 23],⟨areaIndex (3,4,5),true,(139873/500000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 437, 28],⟨areaIndex (4,5,7),true,(83267/250000)⟩⟩, .regular ⟨.polynomial 75,[25, 52, 49],⟨areaIndex (4,5,9),true,(399897/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[484, 68, 13, 459, 429],⟨areaIndex (1,2,4),true,(7491/62500)⟩⟩, .regular ⟨.polynomial 47,[64, 4, 452, 13, 34],⟨areaIndex (2,4,9),true,(20333/125000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 445, 453, 4, 33],⟨areaIndex (3,5,9),true,(235131/1000000)⟩⟩, .regular ⟨.polynomial 63,[474, 23, 472, 460, 438],⟨areaIndex (4,5,8),true,(46899/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(46899/500000)⟩, ⟨areaIndex (3,5,9),true,(235131/1000000)⟩, ⟨areaIndex (2,4,9),true,(20333/125000)⟩,
   ⟨areaIndex (1,2,4),true,(7491/62500)⟩, ⟨areaIndex (4,5,9),true,(399897/1000000)⟩, ⟨areaIndex (4,5,7),true,(83267/250000)⟩,
   ⟨areaIndex (3,4,5),true,(139873/500000)⟩, ⟨areaIndex (2,5,9),true,(371609/1000000)⟩, ⟨areaIndex (2,5,8),true,(87533/250000)⟩,
   ⟨areaIndex (2,3,5),true,(226561/500000)⟩, ⟨areaIndex (0,4,7),true,(337529/1000000)⟩, ⟨areaIndex (0,2,9),true,(3611/10000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 9,[487, 443, 473, 59, 15],⟨areaIndex (1,4,8),true,(18601/125000)⟩⟩, .regular ⟨.polynomial 10,[18, 444, 474, 28, 16],⟨areaIndex (2,4,8),true,(164707/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 449, 4, 8, 44],⟨areaIndex (2,3,4),true,(27847/200000)⟩⟩, .regular ⟨.polynomial 14,[0, 471, 450, 61, 458, 13, 425],⟨areaIndex (0,3,7),true,(554/3125)⟩⟩,
   .regular ⟨.polynomial 15,[451, 16, 6, 64, 459, 477, 39],⟨areaIndex (0,8,9),true,(104613/500000)⟩⟩, .regular ⟨.polynomial 19,[477, 66, 473, 466, 475, 64, 444],⟨areaIndex (5,7,9),true,(58743/500000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 464, 29, 28, 66, 471, 38],⟨areaIndex (1,3,7),true,(137453/1000000)⟩⟩, .regular ⟨.polynomial 65,[26, 29, 2, 472, 18, 465, 39],⟨areaIndex (1,7,9),true,(17043/125000)⟩⟩,
   .regular ⟨.polynomial 66,[469, 463, 12, 475, 51, 5, 45],⟨areaIndex (1,4,9),true,(213313/1000000)⟩⟩, .regular ⟨.polynomial 67,[486, 7, 455, 26, 480, 6, 45],⟨areaIndex (0,3,8),true,(109391/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[453, 476, 468, 26, 9, 461, 41],⟨areaIndex (1,4,7),true,(30199/200000)⟩⟩, .regular ⟨.polynomial 23,[498, 462, 486, 476, 497, 38, 438],⟨areaIndex (0,2,7),true,(1666/15625)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(1666/15625)⟩, ⟨areaIndex (1,4,7),true,(30199/200000)⟩, ⟨areaIndex (0,3,8),true,(109391/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(213313/1000000)⟩, ⟨areaIndex (1,7,9),true,(17043/125000)⟩, ⟨areaIndex (1,3,7),true,(137453/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(58743/500000)⟩, ⟨areaIndex (0,8,9),true,(104613/500000)⟩, ⟨areaIndex (0,3,7),true,(554/3125)⟩,
   ⟨areaIndex (2,3,4),true,(27847/200000)⟩, ⟨areaIndex (2,4,8),true,(164707/1000000)⟩, ⟨areaIndex (1,4,8),true,(18601/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 55,[13, 10, 19, 460, 467, 12, 49],⟨areaIndex (4,8,9),true,(56931/500000)⟩⟩, .regular ⟨.polynomial 24,[501, 18, 16, 485, 500, 464, 447],⟨areaIndex (1,5,7),true,(3781/31250)⟩⟩,
   .regular ⟨.polynomial 68,[11, 8, 461, 465, 469, 19, 436],⟨areaIndex (3,5,7),true,(182949/1000000)⟩⟩, .regular ⟨.polynomial 56,[462, 23, 17, 461, 470, 15, 50],⟨areaIndex (5,8,9),true,(97309/500000)⟩⟩,
   .regular ⟨.polynomial 25,[504, 459, 19, 34, 33, 474, 455],⟨areaIndex (2,7,8),true,(55591/500000)⟩⟩, .regular ⟨.polynomial 57,[456, 39, 6],⟨areaIndex (0,4,7),false,(52679/100000)⟩⟩,
   .regular ⟨.polynomial 57,[457, 28, 7],⟨areaIndex (0,1,7),false,(347059/1000000)⟩⟩, .regular ⟨.polynomial 27,[458, 492, 18],⟨areaIndex (0,1,8),false,(23751/40000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 16, 48],⟨areaIndex (0,2,3),true,(231103/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 489, 47],⟨areaIndex (0,2,9),true,(361179/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[32, 51, 42],⟨areaIndex (0,4,5),false,(160651/250000)⟩⟩, .regular ⟨.polynomial 81,[56, 12, 44],⟨areaIndex (1,2,4),false,(42793/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(42793/62500)⟩, ⟨areaIndex (0,4,5),false,(160651/250000)⟩, ⟨areaIndex (0,2,9),true,(361179/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(231103/500000)⟩, ⟨areaIndex (0,1,8),false,(23751/40000)⟩, ⟨areaIndex (0,1,7),false,(347059/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(52679/100000)⟩, ⟨areaIndex (2,7,8),true,(55591/500000)⟩, ⟨areaIndex (5,8,9),true,(97309/500000)⟩,
   ⟨areaIndex (3,5,7),true,(182949/1000000)⟩, ⟨areaIndex (1,5,7),true,(3781/31250)⟩, ⟨areaIndex (4,8,9),true,(56931/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[10, 482, 58],⟨areaIndex (1,5,8),true,(180157/500000)⟩⟩, .regular ⟨.polynomial 58,[11, 17, 19],⟨areaIndex (1,5,9),true,(187411/500000)⟩⟩,
   .regular ⟨.polynomial 79,[62, 448, 33],⟨areaIndex (4,5,9),false,(398481/500000)⟩⟩, .regular ⟨.polynomial 34,[478, 53, 21],⟨areaIndex (2,5,9),true,(372041/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[476, 474, 28],⟨areaIndex (3,4,5),true,(139899/500000)⟩⟩, .regular ⟨.polynomial 73,[29, 472, 63],⟨areaIndex (4,5,7),true,(1041/3125)⟩⟩,
   .support 82 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [11, 63] ⟨areaIndex (0,1,2),false,(142119/250000)⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,5),false,(360101/500000)⟩⟩,
   .regular ⟨.polynomial 60,[29],⟨areaIndex (2,4,5),false,(172153/200000)⟩⟩, .regular ⟨.polynomial 60,[49],⟨areaIndex (2,3,4),false,(14467/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[474, 27, 30, 56, 505, 9, 480],⟨areaIndex (5,7,8),true,(73411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[474, 24, 45, 57, 4, 11],⟨areaIndex (1,2,7),false,(48389/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(48389/125000)⟩, ⟨areaIndex (5,7,8),true,(73411/500000)⟩, ⟨areaIndex (2,3,4),false,(14467/50000)⟩,
   ⟨areaIndex (2,4,5),false,(172153/200000)⟩, ⟨areaIndex (2,3,5),false,(360101/500000)⟩, ⟨areaIndex (0,1,2),false,(142119/250000)⟩,
   ⟨areaIndex (4,5,7),true,(1041/3125)⟩, ⟨areaIndex (3,4,5),true,(139899/500000)⟩, ⟨areaIndex (2,5,9),true,(372041/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(398481/500000)⟩, ⟨areaIndex (1,5,9),true,(187411/500000)⟩, ⟨areaIndex (1,5,8),true,(180157/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[475, 35, 509, 50, 524, 470],⟨areaIndex (0,2,8),false,(616109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[476, 36, 510, 51, 519, 503, 4],⟨areaIndex (2,5,8),false,(584757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[477, 37, 511, 52, 513, 499],⟨areaIndex (4,5,8),true,(23451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[19, 497, 57, 61, 477, 64],⟨areaIndex (0,5,7),false,(86437/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 498, 58, 62, 19, 507, 63],⟨areaIndex (2,3,7),true,(5613/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[21, 499, 59, 63, 58, 44, 39],⟨areaIndex (2,4,7),true,(224309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[22, 500, 60, 64, 20, 505, 61],⟨areaIndex (2,7,9),true,(508/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[25, 486, 61, 516, 20, 3],⟨areaIndex (0,5,8),false,(492011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[26, 487, 62, 517, 531, 33],⟨areaIndex (1,4,8),true,(18647/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[27, 488, 63, 518, 24, 42, 4],⟨areaIndex (2,3,8),true,(203381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 16, 497, 4, 534, 533, 532],⟨areaIndex (0,1,7),true,(78967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[14, 17, 498, 5, 14],⟨areaIndex (2,4,7),false,(86929/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(86929/200000)⟩, ⟨areaIndex (0,1,7),true,(78967/500000)⟩, ⟨areaIndex (2,3,8),true,(203381/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(18647/125000)⟩, ⟨areaIndex (0,5,8),false,(492011/1000000)⟩, ⟨areaIndex (2,7,9),true,(508/3125)⟩,
   ⟨areaIndex (2,4,7),true,(224309/1000000)⟩, ⟨areaIndex (2,3,7),true,(5613/31250)⟩, ⟨areaIndex (0,5,7),false,(86437/200000)⟩,
   ⟨areaIndex (4,5,8),true,(23451/250000)⟩, ⟨areaIndex (2,5,8),false,(584757/1000000)⟩, ⟨areaIndex (0,2,8),false,(616109/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 18, 499, 6, 15],⟨areaIndex (4,5,7),false,(16983/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[0, 14, 492, 10, 51, 21, 6],⟨areaIndex (2,8,9),true,(39687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 34, 37, 11, 60, 522, 518],⟨areaIndex (0,7,8),true,(152713/1000000)⟩⟩, .regular ⟨.polynomial 36,[34, 494],⟨areaIndex (0,2,4),true,(88879/125000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 495],⟨areaIndex (2,4,5),true,(88879/125000)⟩⟩, .regular ⟨.polynomial 0,[492, 6, 42],⟨areaIndex (0,4,7),false,(263327/500000)⟩⟩,
   .regular ⟨.polynomial 38,[493, 527, 9],⟨areaIndex (0,1,8),false,(593407/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 4, 513],⟨areaIndex (0,1,8),true,(403647/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[9, 524, 48],⟨areaIndex (0,1,9),true,(193639/500000)⟩⟩, .regular ⟨.polynomial 40,[45, 53, 16],⟨areaIndex (0,2,3),true,(2897/6250)⟩⟩,
   .regular ⟨.polynomial 61,[46, 7, 41],⟨areaIndex (0,2,8),true,(370519/1000000)⟩⟩, .regular ⟨.polynomial 41,[47, 527, 16],⟨areaIndex (0,2,9),true,(45273/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(45273/125000)⟩, ⟨areaIndex (0,2,8),true,(370519/1000000)⟩, ⟨areaIndex (0,2,3),true,(2897/6250)⟩,
   ⟨areaIndex (0,1,9),true,(193639/500000)⟩, ⟨areaIndex (0,1,8),true,(403647/1000000)⟩, ⟨areaIndex (0,1,8),false,(593407/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(263327/500000)⟩, ⟨areaIndex (2,4,5),true,(88879/125000)⟩, ⟨areaIndex (0,2,4),true,(88879/125000)⟩,
   ⟨areaIndex (0,7,8),true,(152713/1000000)⟩, ⟨areaIndex (2,8,9),true,(39687/200000)⟩, ⟨areaIndex (4,5,7),false,(16983/31250)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 42,[533, 9, 503],⟨areaIndex (0,4,7),true,(338713/1000000)⟩⟩, .regular ⟨.polynomial 62,[20, 512, 46],⟨areaIndex (2,3,5),true,(91113/200000)⟩⟩,
   .regular ⟨.polynomial 44,[513, 45, 27],⟨areaIndex (2,5,8),true,(87751/250000)⟩⟩, .regular ⟨.polynomial 45,[514, 20, 57],⟨areaIndex (2,5,9),true,(186523/500000)⟩⟩,
   .regular ⟨.polynomial 74,[512, 510, 25],⟨areaIndex (3,4,5),true,(69951/250000)⟩⟩, .regular ⟨.polynomial 46,[26, 508, 30],⟨areaIndex (4,5,7),true,(166813/500000)⟩⟩,
   .regular ⟨.polynomial 75,[27, 53, 50],⟨areaIndex (4,5,9),true,(100571/250000)⟩⟩, .regular ⟨.polynomial 84,[553, 62, 10, 538, 12],⟨areaIndex (0,5,9),true,(18697/200000)⟩⟩,
   .regular ⟨.polynomial 4,[556, 70, 16, 531, 501],⟨areaIndex (1,2,4),true,(60073/500000)⟩⟩, .regular ⟨.polynomial 47,[66, 5, 524, 16, 37],⟨areaIndex (2,4,9),true,(5123/31250)⟩⟩,
   .regular ⟨.polynomial 7,[8, 517, 525, 5, 36],⟨areaIndex (3,5,9),true,(236363/1000000)⟩⟩, .regular ⟨.polynomial 63,[546, 26, 544, 532, 510],⟨areaIndex (4,5,8),true,(18769/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(18769/200000)⟩, ⟨areaIndex (3,5,9),true,(236363/1000000)⟩, ⟨areaIndex (2,4,9),true,(5123/31250)⟩,
   ⟨areaIndex (1,2,4),true,(60073/500000)⟩, ⟨areaIndex (0,5,9),true,(18697/200000)⟩, ⟨areaIndex (4,5,9),true,(100571/250000)⟩,
   ⟨areaIndex (4,5,7),true,(166813/500000)⟩, ⟨areaIndex (3,4,5),true,(69951/250000)⟩, ⟨areaIndex (2,5,9),true,(186523/500000)⟩,
   ⟨areaIndex (2,5,8),true,(87751/250000)⟩, ⟨areaIndex (2,3,5),true,(91113/200000)⟩, ⟨areaIndex (0,4,7),true,(338713/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 9,[559, 515, 545, 61, 18],⟨areaIndex (1,4,8),true,(74607/500000)⟩⟩, .regular ⟨.polynomial 10,[21, 516, 546, 31, 19],⟨areaIndex (2,4,8),true,(10323/62500)⟩⟩,
   .regular ⟨.polynomial 49,[21, 521, 4, 9, 47],⟨areaIndex (2,3,4),true,(8783/62500)⟩⟩, .regular ⟨.polynomial 14,[0, 543, 522, 63, 530, 14, 497],⟨areaIndex (0,3,7),true,(178057/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[523, 17, 6, 66, 531, 549, 42],⟨areaIndex (0,8,9),true,(52741/250000)⟩⟩, .regular ⟨.polynomial 19,[549, 68, 545, 538, 9, 66, 516],⟨areaIndex (5,7,9),true,(29469/250000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 536, 32, 31, 68, 543, 41],⟨areaIndex (1,3,7),true,(69307/500000)⟩⟩, .regular ⟨.polynomial 65,[29, 32, 2, 544, 19, 537, 42],⟨areaIndex (1,7,9),true,(68691/500000)⟩⟩,
   .regular ⟨.polynomial 66,[541, 535, 13, 547, 54, 5, 48],⟨areaIndex (1,4,9),true,(2147/10000)⟩⟩, .regular ⟨.polynomial 67,[558, 7, 527, 29, 552, 6, 48],⟨areaIndex (0,3,8),true,(2197/20000)⟩⟩,
   .regular ⟨.polynomial 77,[525, 548, 540, 29, 9, 533, 44],⟨areaIndex (1,4,7),true,(37901/250000)⟩⟩, .regular ⟨.polynomial 23,[570, 534, 558, 548, 569, 41, 510],⟨areaIndex (0,2,7),true,(21337/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(21337/200000)⟩, ⟨areaIndex (1,4,7),true,(37901/250000)⟩, ⟨areaIndex (0,3,8),true,(2197/20000)⟩,
   ⟨areaIndex (1,4,9),true,(2147/10000)⟩, ⟨areaIndex (1,7,9),true,(68691/500000)⟩, ⟨areaIndex (1,3,7),true,(69307/500000)⟩,
   ⟨areaIndex (5,7,9),true,(29469/250000)⟩, ⟨areaIndex (0,8,9),true,(52741/250000)⟩, ⟨areaIndex (0,3,7),true,(178057/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(8783/62500)⟩, ⟨areaIndex (2,4,8),true,(10323/62500)⟩, ⟨areaIndex (1,4,8),true,(74607/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 55,[13, 10, 20, 532, 539, 12, 52],⟨areaIndex (4,8,9),true,(1789/15625)⟩⟩, .regular ⟨.polynomial 24,[573, 19, 16, 557, 572, 536, 519],⟨areaIndex (1,5,7),true,(121081/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 8, 533, 537, 541, 20, 508],⟨areaIndex (3,5,7),true,(91897/500000)⟩⟩, .regular ⟨.polynomial 56,[534, 24, 17, 533, 542, 15, 53],⟨areaIndex (5,8,9),true,(48919/250000)⟩⟩,
   .regular ⟨.polynomial 25,[576, 531, 19, 37, 36, 546, 527],⟨areaIndex (2,7,8),true,(55723/500000)⟩⟩, .regular ⟨.polynomial 57,[528, 42, 6],⟨areaIndex (0,4,7),false,(105209/200000)⟩⟩,
   .regular ⟨.polynomial 57,[529, 29, 7],⟨areaIndex (0,1,7),false,(172633/500000)⟩⟩, .regular ⟨.polynomial 27,[530, 564, 18],⟨areaIndex (0,1,8),false,(593369/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 16, 51],⟨areaIndex (0,2,3),true,(232179/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 561, 50],⟨areaIndex (0,2,9),true,(72449/200000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 567, 542],⟨areaIndex (0,3,4),true,(5917/20000)⟩⟩, .regular ⟨.polynomial 70,[34, 55, 46],⟨areaIndex (0,4,5),false,(9952/15625)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(9952/15625)⟩, ⟨areaIndex (0,3,4),true,(5917/20000)⟩, ⟨areaIndex (0,2,9),true,(72449/200000)⟩,
   ⟨areaIndex (0,2,3),true,(232179/500000)⟩, ⟨areaIndex (0,1,8),false,(593369/1000000)⟩, ⟨areaIndex (0,1,7),false,(172633/500000)⟩,
   ⟨areaIndex (0,4,7),false,(105209/200000)⟩, ⟨areaIndex (2,7,8),true,(55723/500000)⟩, ⟨areaIndex (5,8,9),true,(48919/250000)⟩,
   ⟨areaIndex (3,5,7),true,(91897/500000)⟩, ⟨areaIndex (1,5,7),true,(121081/1000000)⟩, ⟨areaIndex (4,8,9),true,(1789/15625)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 81,[60, 13, 48],⟨areaIndex (1,2,4),false,(670153/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 555, 62],⟨areaIndex (1,5,8),true,(360903/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 18, 20],⟨areaIndex (1,5,9),true,(376339/1000000)⟩⟩, .regular ⟨.polynomial 79,[66, 521, 35],⟨areaIndex (4,5,9),false,(793719/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[551, 57, 22],⟨areaIndex (2,5,9),true,(93359/250000)⟩⟩, .regular ⟨.polynomial 72,[549, 547, 29],⟨areaIndex (3,4,5),true,(55969/200000)⟩⟩,
   .regular ⟨.polynomial 73,[30, 545, 67],⟨areaIndex (4,5,7),true,(333667/1000000)⟩⟩, .support 82 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [12, 67] ⟨areaIndex (0,1,2),false,(111091/200000)⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,5),false,(144031/200000)⟩⟩, .regular ⟨.polynomial 60,[30],⟨areaIndex (2,4,5),false,(53717/62500)⟩⟩,
   .regular ⟨.polynomial 60,[53],⟨areaIndex (2,3,4),false,(36121/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[547, 28, 31, 60, 578, 9, 553],⟨areaIndex (5,7,8),true,(147177/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(147177/1000000)⟩, ⟨areaIndex (2,3,4),false,(36121/125000)⟩, ⟨areaIndex (2,4,5),false,(53717/62500)⟩,
   ⟨areaIndex (2,3,5),false,(144031/200000)⟩, ⟨areaIndex (0,1,2),false,(111091/200000)⟩, ⟨areaIndex (4,5,7),true,(333667/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(55969/200000)⟩, ⟨areaIndex (2,5,9),true,(93359/250000)⟩, ⟨areaIndex (4,5,9),false,(793719/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(376339/1000000)⟩, ⟨areaIndex (1,5,8),true,(360903/1000000)⟩, ⟨areaIndex (1,2,4),false,(670153/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[547, 25, 47, 61, 4, 11],⟨areaIndex (1,2,7),false,(377689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[548, 36, 582, 53, 597, 543],⟨areaIndex (0,2,8),false,(1924/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[549, 37, 583, 54, 592, 576, 4],⟨areaIndex (2,5,8),false,(4667/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[550, 38, 584, 55, 586, 572],⟨areaIndex (4,5,8),true,(93849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[20, 570, 61, 65, 550, 68],⟨areaIndex (0,5,7),false,(215281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 571, 62, 66, 20, 580, 67],⟨areaIndex (2,3,7),true,(180583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[22, 572, 63, 67, 62, 45, 40],⟨areaIndex (2,4,7),true,(11237/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[23, 573, 64, 68, 21, 578, 65],⟨areaIndex (2,7,9),true,(81631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[26, 559, 65, 589, 20, 3],⟨areaIndex (0,5,8),false,(243921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[27, 560, 66, 590, 604, 34],⟨areaIndex (1,4,8),true,(29899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[28, 561, 67, 591, 25, 43, 4],⟨areaIndex (2,3,8),true,(204859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 16, 570, 4, 607, 606, 605],⟨areaIndex (0,1,7),true,(158031/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(158031/1000000)⟩, ⟨areaIndex (2,3,8),true,(204859/1000000)⟩, ⟨areaIndex (1,4,8),true,(29899/200000)⟩,
   ⟨areaIndex (0,5,8),false,(243921/500000)⟩, ⟨areaIndex (2,7,9),true,(81631/500000)⟩, ⟨areaIndex (2,4,7),true,(11237/50000)⟩,
   ⟨areaIndex (2,3,7),true,(180583/1000000)⟩, ⟨areaIndex (0,5,7),false,(215281/500000)⟩, ⟨areaIndex (4,5,8),true,(93849/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(4667/8000)⟩, ⟨areaIndex (0,2,8),false,(1924/3125)⟩, ⟨areaIndex (1,2,7),false,(377689/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[14, 17, 571, 5, 14],⟨areaIndex (2,4,7),false,(86561/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 18, 572, 6, 15],⟨areaIndex (4,5,7),false,(135433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[0, 14, 565, 10, 52, 21, 6],⟨areaIndex (2,8,9),true,(99763/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 35, 38, 11, 62, 595, 591],⟨areaIndex (0,7,8),true,(6143/40000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 567],⟨areaIndex (0,2,4),true,(11114/15625)⟩⟩, .regular ⟨.polynomial 37,[36, 568],⟨areaIndex (2,4,5),true,(11114/15625)⟩⟩,
   .regular ⟨.polynomial 0,[565, 6, 43],⟨areaIndex (0,4,7),false,(131487/250000)⟩⟩, .regular ⟨.polynomial 38,[566, 600, 9],⟨areaIndex (0,1,8),false,(9267/15625)⟩⟩,
   .regular ⟨.polynomial 39,[8, 4, 586],⟨areaIndex (0,1,8),true,(202303/500000)⟩⟩, .regular ⟨.polynomial 83,[9, 597, 49],⟨areaIndex (0,1,9),true,(388413/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[46, 54, 16],⟨areaIndex (0,2,3),true,(18613/40000)⟩⟩, .regular ⟨.polynomial 61,[47, 7, 42],⟨areaIndex (0,2,8),true,(185853/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(185853/500000)⟩, ⟨areaIndex (0,2,3),true,(18613/40000)⟩, ⟨areaIndex (0,1,9),true,(388413/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(202303/500000)⟩, ⟨areaIndex (0,1,8),false,(9267/15625)⟩, ⟨areaIndex (0,4,7),false,(131487/250000)⟩,
   ⟨areaIndex (2,4,5),true,(11114/15625)⟩, ⟨areaIndex (0,2,4),true,(11114/15625)⟩, ⟨areaIndex (0,7,8),true,(6143/40000)⟩,
   ⟨areaIndex (2,8,9),true,(99763/500000)⟩, ⟨areaIndex (4,5,7),false,(135433/250000)⟩, ⟨areaIndex (2,4,7),false,(86561/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 41,[48, 600, 16],⟨areaIndex (0,2,9),true,(362947/1000000)⟩⟩, .regular ⟨.polynomial 42,[606, 9, 576],⟨areaIndex (0,4,7),true,(13583/40000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 585, 47],⟨areaIndex (2,3,5),true,(457377/1000000)⟩⟩, .regular ⟨.polynomial 44,[586, 46, 27],⟨areaIndex (2,5,8),true,(351623/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[587, 20, 58],⟨areaIndex (2,5,9),true,(187069/500000)⟩⟩, .regular ⟨.polynomial 74,[585, 583, 25],⟨areaIndex (3,4,5),true,(279849/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 581, 30],⟨areaIndex (4,5,7),true,(167013/500000)⟩⟩, .regular ⟨.polynomial 75,[27, 54, 51],⟨areaIndex (4,5,9),true,(404021/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[626, 63, 10, 611, 12],⟨areaIndex (0,5,9),true,(46993/500000)⟩⟩, .regular ⟨.polynomial 4,[629, 71, 16, 604, 574],⟨areaIndex (1,2,4),true,(120357/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[67, 5, 597, 16, 37],⟨areaIndex (2,4,9),true,(164863/1000000)⟩⟩, .regular ⟨.polynomial 47,[38, 565, 68, 6, 17],⟨areaIndex (2,3,9),false,(47179/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(47179/200000)⟩, ⟨areaIndex (2,4,9),true,(164863/1000000)⟩, ⟨areaIndex (1,2,4),true,(120357/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(46993/500000)⟩, ⟨areaIndex (4,5,9),true,(404021/1000000)⟩, ⟨areaIndex (4,5,7),true,(167013/500000)⟩,
   ⟨areaIndex (3,4,5),true,(279849/1000000)⟩, ⟨areaIndex (2,5,9),true,(187069/500000)⟩, ⟨areaIndex (2,5,8),true,(351623/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(457377/1000000)⟩, ⟨areaIndex (0,4,7),true,(13583/40000)⟩, ⟨areaIndex (0,2,9),true,(362947/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 6,[13, 591, 49, 599, 37],⟨areaIndex (0,3,9),true,(61243/250000)⟩⟩, .regular ⟨.polynomial 7,[10, 592, 600, 7, 38],⟨areaIndex (3,5,9),true,(47453/200000)⟩⟩,
   .regular ⟨.polynomial 63,[621, 28, 619, 607, 585],⟨areaIndex (4,5,8),true,(2347/25000)⟩⟩, .regular ⟨.polynomial 9,[634, 590, 620, 64, 20],⟨areaIndex (1,4,8),true,(74761/500000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 591, 621, 33, 21],⟨areaIndex (2,4,8),true,(165513/1000000)⟩⟩, .regular ⟨.polynomial 49,[23, 596, 6, 11, 49],⟨areaIndex (2,3,4),true,(141469/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 618, 597, 66, 605, 16, 572],⟨areaIndex (0,3,7),true,(178623/1000000)⟩⟩, .regular ⟨.polynomial 15,[598, 19, 8, 69, 606, 624, 44],⟨areaIndex (0,8,9),true,(21223/100000)⟩⟩,
   .regular ⟨.polynomial 19,[624, 71, 620, 613, 11, 69, 591],⟨areaIndex (5,7,9),true,(11819/100000)⟩⟩, .regular ⟨.polynomial 64,[22, 611, 34, 33, 71, 618, 43],⟨areaIndex (1,3,7),true,(17433/125000)⟩⟩,
   .regular ⟨.polynomial 65,[31, 34, 2, 619, 21, 612, 44],⟨areaIndex (1,7,9),true,(27619/200000)⟩⟩, .regular ⟨.polynomial 66,[616, 610, 15, 622, 56, 5, 50],⟨areaIndex (1,4,9),true,(107863/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(107863/500000)⟩, ⟨areaIndex (1,7,9),true,(27619/200000)⟩, ⟨areaIndex (1,3,7),true,(17433/125000)⟩,
   ⟨areaIndex (5,7,9),true,(11819/100000)⟩, ⟨areaIndex (0,8,9),true,(21223/100000)⟩, ⟨areaIndex (0,3,7),true,(178623/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(141469/1000000)⟩, ⟨areaIndex (2,4,8),true,(165513/1000000)⟩, ⟨areaIndex (1,4,8),true,(74761/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2347/25000)⟩, ⟨areaIndex (3,5,9),true,(47453/200000)⟩, ⟨areaIndex (0,3,9),true,(61243/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 67,[633, 7, 602, 31, 627, 6, 50],⟨areaIndex (0,3,8),true,(110183/1000000)⟩⟩, .regular ⟨.polynomial 77,[600, 623, 615, 31, 9, 608, 46],⟨areaIndex (1,4,7),true,(76027/500000)⟩⟩,
   .regular ⟨.polynomial 23,[645, 609, 633, 623, 644, 43, 585],⟨areaIndex (0,2,7),true,(106731/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 10, 22, 607, 614, 12, 54],⟨areaIndex (4,8,9),true,(114969/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[648, 21, 18, 632, 647, 611, 594],⟨areaIndex (1,5,7),true,(60573/500000)⟩⟩, .regular ⟨.polynomial 68,[11, 8, 608, 612, 616, 22, 583],⟨areaIndex (3,5,7),true,(184423/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[609, 26, 19, 608, 617, 15, 55],⟨areaIndex (5,8,9),true,(196437/1000000)⟩⟩, .regular ⟨.polynomial 25,[651, 606, 21, 39, 38, 621, 602],⟨areaIndex (2,7,8),true,(55819/500000)⟩⟩,
   .regular ⟨.polynomial 57,[603, 44, 6],⟨areaIndex (0,4,7),false,(262749/500000)⟩⟩, .regular ⟨.polynomial 57,[604, 31, 7],⟨areaIndex (0,1,7),false,(171977/500000)⟩⟩,
   .regular ⟨.polynomial 27,[605, 639, 18],⟨areaIndex (0,1,8),false,(593061/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 16, 53],⟨areaIndex (0,2,3),true,(465937/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(465937/1000000)⟩, ⟨areaIndex (0,1,8),false,(593061/1000000)⟩, ⟨areaIndex (0,1,7),false,(171977/500000)⟩,
   ⟨areaIndex (0,4,7),false,(262749/500000)⟩, ⟨areaIndex (2,7,8),true,(55819/500000)⟩, ⟨areaIndex (5,8,9),true,(196437/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(184423/1000000)⟩, ⟨areaIndex (1,5,7),true,(60573/500000)⟩, ⟨areaIndex (4,8,9),true,(114969/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106731/1000000)⟩, ⟨areaIndex (1,4,7),true,(76027/500000)⟩, ⟨areaIndex (0,3,8),true,(110183/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 69,[602, 35, 590],⟨areaIndex (0,4,9),false,(82463/100000)⟩⟩, .regular ⟨.polynomial 30,[10, 637, 53],⟨areaIndex (0,2,9),true,(362993/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 643, 618],⟨areaIndex (0,3,4),true,(296183/1000000)⟩⟩, .regular ⟨.polynomial 70,[37, 58, 49],⟨areaIndex (0,4,5),false,(632719/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[63, 14, 51],⟨areaIndex (1,2,4),false,(16461/25000)⟩⟩, .regular ⟨.polynomial 33,[12, 631, 65],⟨areaIndex (1,5,8),true,(361323/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 19, 21],⟨areaIndex (1,5,9),true,(377431/1000000)⟩⟩, .regular ⟨.polynomial 85,[70, 31, 29],⟨areaIndex (2,5,9),false,(143757/200000)⟩⟩,
   .regular ⟨.polynomial 79,[70, 598, 39],⟨areaIndex (4,5,9),false,(395667/500000)⟩⟩, .regular ⟨.polynomial 34,[628, 61, 24],⟨areaIndex (2,5,9),true,(93613/250000)⟩⟩,
   .regular ⟨.polynomial 72,[626, 624, 31],⟨areaIndex (3,4,5),true,(6997/25000)⟩⟩, .regular ⟨.polynomial 73,[32, 622, 71],⟨areaIndex (4,5,7),true,(334057/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(334057/1000000)⟩, ⟨areaIndex (3,4,5),true,(6997/25000)⟩, ⟨areaIndex (2,5,9),true,(93613/250000)⟩,
   ⟨areaIndex (4,5,9),false,(395667/500000)⟩, ⟨areaIndex (2,5,9),false,(143757/200000)⟩, ⟨areaIndex (1,5,9),true,(377431/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(361323/1000000)⟩, ⟨areaIndex (1,2,4),false,(16461/25000)⟩, ⟨areaIndex (0,4,5),false,(632719/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(296183/1000000)⟩, ⟨areaIndex (0,2,9),true,(362993/1000000)⟩, ⟨areaIndex (0,4,9),false,(82463/100000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 59,[33, 20, 17],⟨areaIndex (4,5,9),true,(202643/500000)⟩⟩, .support 82 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [15, 72] ⟨areaIndex (0,1,2),false,(109053/200000)⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,5),false,(18003/25000)⟩⟩, .regular ⟨.polynomial 60,[33],⟨areaIndex (2,4,5),false,(858531/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[58],⟨areaIndex (2,3,4),false,(4511/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[625, 31, 34, 65, 656, 11, 631],⟨areaIndex (5,7,8),true,(73717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[625, 28, 52, 66, 4, 13],⟨areaIndex (1,2,7),false,(18513/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[626, 39, 660, 58, 675, 621],⟨areaIndex (0,2,8),false,(123071/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[627, 40, 661, 59, 674, 615],⟨areaIndex (1,5,8),false,(76133/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[628, 41, 662, 60, 671, 655, 5],⟨areaIndex (2,5,8),false,(145589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[629, 42, 663, 61, 665, 651],⟨areaIndex (4,5,8),true,(93883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[24, 649, 67, 71, 629, 74],⟨areaIndex (0,5,7),false,(429401/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(429401/1000000)⟩, ⟨areaIndex (4,5,8),true,(93883/1000000)⟩, ⟨areaIndex (2,5,8),false,(145589/250000)⟩,
   ⟨areaIndex (1,5,8),false,(76133/125000)⟩, ⟨areaIndex (0,2,8),false,(123071/200000)⟩, ⟨areaIndex (1,2,7),false,(18513/50000)⟩,
   ⟨areaIndex (5,7,8),true,(73717/500000)⟩, ⟨areaIndex (2,3,4),false,(4511/15625)⟩, ⟨areaIndex (2,4,5),false,(858531/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(18003/25000)⟩, ⟨areaIndex (0,1,2),false,(109053/200000)⟩, ⟨areaIndex (4,5,9),true,(202643/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[25, 650, 68, 72, 678, 3],⟨areaIndex (1,5,7),false,(85313/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[26, 651, 69, 73, 25, 660, 74],⟨areaIndex (2,3,7),true,(22661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[27, 652, 70, 74, 69, 52, 45],⟨areaIndex (2,4,7),true,(7033/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[28, 653, 71, 75, 25, 658, 72],⟨areaIndex (2,7,9),true,(40931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[630, 1, 62, 37, 51, 651, 643],⟨areaIndex (3,7,9),true,(32949/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[32, 640, 73, 670, 25, 5],⟨areaIndex (0,5,8),false,(242381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[33, 641, 74, 671, 685, 40],⟨areaIndex (1,4,8),true,(14973/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[34, 642, 75, 672, 31, 49, 5],⟨areaIndex (2,3,8),true,(102969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[35, 643, 76, 673, 55, 647, 3],⟨areaIndex (3,8,9),true,(126761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[17, 21, 652, 6, 689, 688, 687],⟨areaIndex (0,1,7),true,(158103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[18, 22, 653, 7, 17, 19],⟨areaIndex (2,3,7),false,(393187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[19, 23, 654, 8, 19],⟨areaIndex (2,4,7),false,(215737/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(215737/500000)⟩, ⟨areaIndex (2,3,7),false,(393187/1000000)⟩, ⟨areaIndex (0,1,7),true,(158103/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(126761/1000000)⟩, ⟨areaIndex (2,3,8),true,(102969/500000)⟩, ⟨areaIndex (1,4,8),true,(14973/100000)⟩,
   ⟨areaIndex (0,5,8),false,(242381/500000)⟩, ⟨areaIndex (3,7,9),true,(32949/250000)⟩, ⟨areaIndex (2,7,9),true,(40931/250000)⟩,
   ⟨areaIndex (2,4,7),true,(7033/31250)⟩, ⟨areaIndex (2,3,7),true,(22661/125000)⟩, ⟨areaIndex (1,5,7),false,(85313/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 24, 655, 9, 21, 25],⟨areaIndex (3,5,7),false,(423023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[21, 25, 656, 10, 21],⟨areaIndex (4,5,7),false,(21619/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[22, 26, 657, 11, 30, 25],⟨areaIndex (5,7,9),false,(204299/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[1, 21, 650, 16, 64, 29, 11],⟨areaIndex (2,8,9),true,(100147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[31, 45, 48, 17, 74, 680, 676],⟨areaIndex (0,7,8),true,(4819/31250)⟩⟩, .regular ⟨.polynomial 36,[45, 652],⟨areaIndex (0,2,4),true,(11117/15625)⟩⟩,
   .regular ⟨.polynomial 37,[46, 653],⟨areaIndex (2,4,5),true,(11117/15625)⟩⟩, .regular ⟨.polynomial 37,[27, 654],⟨areaIndex (2,7,8),false,(258681/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[651, 10, 54],⟨areaIndex (0,4,7),false,(262713/500000)⟩⟩, .regular ⟨.polynomial 38,[652, 686, 14],⟨areaIndex (0,1,8),false,(592853/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 5, 672],⟨areaIndex (0,1,8),true,(405311/1000000)⟩⟩, .regular ⟨.polynomial 83,[13, 683, 60],⟨areaIndex (0,1,9),true,(194599/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(194599/500000)⟩, ⟨areaIndex (0,1,8),true,(405311/1000000)⟩, ⟨areaIndex (0,1,8),false,(592853/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(262713/500000)⟩, ⟨areaIndex (2,7,8),false,(258681/1000000)⟩, ⟨areaIndex (2,4,5),true,(11117/15625)⟩,
   ⟨areaIndex (0,2,4),true,(11117/15625)⟩, ⟨areaIndex (0,7,8),true,(4819/31250)⟩, ⟨areaIndex (2,8,9),true,(100147/500000)⟩,
   ⟨areaIndex (5,7,9),false,(204299/500000)⟩, ⟨areaIndex (4,5,7),false,(21619/40000)⟩, ⟨areaIndex (3,5,7),false,(423023/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 40,[57, 65, 22],⟨areaIndex (0,2,3),true,(233321/500000)⟩⟩, .regular ⟨.polynomial 61,[58, 8, 53],⟨areaIndex (0,2,8),true,(372577/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[59, 686, 22],⟨areaIndex (0,2,9),true,(72691/200000)⟩⟩, .regular ⟨.polynomial 42,[692, 10, 662],⟨areaIndex (0,4,7),true,(21263/62500)⟩⟩,
   .regular ⟨.polynomial 62,[26, 671, 58],⟨areaIndex (2,3,5),true,(458711/1000000)⟩⟩, .regular ⟨.polynomial 44,[672, 57, 35],⟨areaIndex (2,5,8),true,(44009/125000)⟩⟩,
   .regular ⟨.polynomial 45,[673, 26, 69],⟨areaIndex (2,5,9),true,(187457/500000)⟩⟩, .regular ⟨.polynomial 74,[671, 669, 32],⟨areaIndex (3,4,5),true,(279883/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 667, 38],⟨areaIndex (4,5,7),true,(334317/1000000)⟩⟩, .regular ⟨.polynomial 75,[34, 65, 62],⟨areaIndex (4,5,9),true,(405289/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[712, 74, 10, 697, 12],⟨areaIndex (0,5,9),true,(18869/200000)⟩⟩, .regular ⟨.polynomial 4,[715, 84, 17, 690, 660],⟨areaIndex (1,2,4),true,(120511/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(120511/1000000)⟩, ⟨areaIndex (0,5,9),true,(18869/200000)⟩, ⟨areaIndex (4,5,9),true,(405289/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(334317/1000000)⟩, ⟨areaIndex (3,4,5),true,(279883/1000000)⟩, ⟨areaIndex (2,5,9),true,(187457/500000)⟩,
   ⟨areaIndex (2,5,8),true,(44009/125000)⟩, ⟨areaIndex (2,3,5),true,(458711/1000000)⟩, ⟨areaIndex (0,4,7),true,(21263/62500)⟩,
   ⟨areaIndex (0,2,9),true,(72691/200000)⟩, ⟨areaIndex (0,2,8),true,(372577/1000000)⟩, ⟨areaIndex (0,2,3),true,(233321/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 86,[662, 45, 710, 78, 17],⟨areaIndex (0,2,3),false,(873781/1000000)⟩⟩, .regular ⟨.polynomial 47,[79, 6, 684, 18, 46],⟨areaIndex (2,4,9),true,(165537/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[47, 652, 80, 7, 19],⟨areaIndex (2,3,9),false,(235167/1000000)⟩⟩, .regular ⟨.polynomial 6,[14, 678, 60, 686, 46],⟨areaIndex (0,3,9),true,(7679/31250)⟩⟩,
   .regular ⟨.polynomial 7,[11, 679, 687, 8, 47],⟨areaIndex (3,5,9),true,(118961/500000)⟩⟩, .regular ⟨.polynomial 63,[708, 34, 706, 694, 672],⟨areaIndex (4,5,8),true,(46953/500000)⟩⟩,
   .regular ⟨.polynomial 9,[721, 677, 707, 76, 21],⟨areaIndex (1,4,8),true,(599/4000)⟩⟩, .regular ⟨.polynomial 10,[25, 678, 708, 40, 22],⟨areaIndex (2,4,8),true,(165767/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[697, 683, 80, 12, 59],⟨areaIndex (1,3,4),true,(7893/50000)⟩⟩, .regular ⟨.polynomial 49,[26, 684, 7, 13, 60],⟨areaIndex (2,3,4),true,(35541/250000)⟩⟩,
   .regular ⟨.polynomial 49,[53, 61, 8, 14, 27],⟨areaIndex (3,4,9),false,(127993/500000)⟩⟩, .regular ⟨.polynomial 88,[702, 686, 83, 694, 661],⟨areaIndex (1,3,9),true,(23457/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(23457/250000)⟩, ⟨areaIndex (3,4,9),false,(127993/500000)⟩, ⟨areaIndex (2,3,4),true,(35541/250000)⟩,
   ⟨areaIndex (1,3,4),true,(7893/50000)⟩, ⟨areaIndex (2,4,8),true,(165767/1000000)⟩, ⟨areaIndex (1,4,8),true,(599/4000)⟩,
   ⟨areaIndex (4,5,8),true,(46953/500000)⟩, ⟨areaIndex (3,5,9),true,(118961/500000)⟩, ⟨areaIndex (0,3,9),true,(7679/31250)⟩,
   ⟨areaIndex (2,3,9),false,(235167/1000000)⟩, ⟨areaIndex (2,4,9),true,(165537/1000000)⟩, ⟨areaIndex (0,2,3),false,(873781/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 14,[2, 708, 687, 81, 695, 20, 662],⟨areaIndex (0,3,7),true,(179041/1000000)⟩⟩, .regular ⟨.polynomial 15,[688, 23, 11, 84, 696, 714, 56],⟨areaIndex (0,8,9),true,(6661/31250)⟩⟩,
   .regular ⟨.polynomial 51,[37, 681, 719, 84, 714, 5, 703],⟨areaIndex (0,3,7),false,(233897/500000)⟩⟩, .regular ⟨.polynomial 19,[715, 87, 711, 704, 16, 85, 682],⟨areaIndex (5,7,9),true,(5921/50000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 702, 44, 42, 87, 709, 56],⟨areaIndex (1,3,7),true,(17511/125000)⟩⟩, .regular ⟨.polynomial 65,[37, 43, 3, 710, 26, 703, 57],⟨areaIndex (1,7,9),true,(27721/200000)⟩⟩,
   .regular ⟨.polynomial 21,[42, 32, 36, 704, 87, 11, 26],⟨areaIndex (1,2,8),false,(510421/1000000)⟩⟩, .regular ⟨.polynomial 66,[708, 702, 21, 714, 72, 9, 64],⟨areaIndex (1,4,9),true,(216479/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[725, 12, 694, 38, 719, 10, 64],⟨areaIndex (0,3,8),true,(27607/250000)⟩⟩, .regular ⟨.polynomial 89,[80, 66, 78, 26, 696, 731, 38],⟨areaIndex (0,3,9),false,(666407/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[693, 716, 708, 39, 15, 701, 60],⟨areaIndex (1,4,7),true,(38097/250000)⟩⟩, .regular ⟨.polynomial 23,[738, 702, 726, 716, 737, 56, 678],⟨areaIndex (0,2,7),true,(26691/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(26691/250000)⟩, ⟨areaIndex (1,4,7),true,(38097/250000)⟩, ⟨areaIndex (0,3,9),false,(666407/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(27607/250000)⟩, ⟨areaIndex (1,4,9),true,(216479/1000000)⟩, ⟨areaIndex (1,2,8),false,(510421/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(27721/200000)⟩, ⟨areaIndex (1,3,7),true,(17511/125000)⟩, ⟨areaIndex (5,7,9),true,(5921/50000)⟩,
   ⟨areaIndex (0,3,7),false,(233897/500000)⟩, ⟨areaIndex (0,8,9),true,(6661/31250)⟩, ⟨areaIndex (0,3,7),true,(179041/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 55,[19, 16, 29, 700, 707, 18, 69],⟨areaIndex (4,8,9),true,(115313/1000000)⟩⟩, .regular ⟨.polynomial 24,[741, 28, 25, 725, 740, 704, 687],⟨areaIndex (1,5,7),true,(121193/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 10, 701, 705, 709, 29, 676],⟨areaIndex (3,5,7),true,(184887/1000000)⟩⟩, .regular ⟨.polynomial 56,[702, 33, 25, 701, 710, 21, 70],⟨areaIndex (5,8,9),true,(98493/500000)⟩⟩,
   .regular ⟨.polynomial 25,[744, 699, 28, 47, 46, 714, 695],⟨areaIndex (2,7,8),true,(111779/1000000)⟩⟩, .regular ⟨.polynomial 90,[19, 13, 33, 61, 46, 60, 74],⟨areaIndex (4,7,9),true,(217227/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[56, 17, 13],⟨areaIndex (0,1,3),true,(29827/62500)⟩⟩, .regular ⟨.polynomial 57,[698, 57, 8],⟨areaIndex (0,4,7),false,(131273/250000)⟩⟩,
   .regular ⟨.polynomial 57,[699, 40, 9],⟨areaIndex (0,1,7),false,(342987/1000000)⟩⟩, .regular ⟨.polynomial 57,[700, 59, 41],⟨areaIndex (1,4,7),false,(42159/125000)⟩⟩,
   .regular ⟨.polynomial 27,[701, 735, 27],⟨areaIndex (0,1,8),false,(592833/1000000)⟩⟩, .regular ⟨.polynomial 27,[702, 48, 736],⟨areaIndex (1,4,8),false,(42159/125000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(42159/125000)⟩, ⟨areaIndex (0,1,8),false,(592833/1000000)⟩, ⟨areaIndex (1,4,7),false,(42159/125000)⟩,
   ⟨areaIndex (0,1,7),false,(342987/1000000)⟩, ⟨areaIndex (0,4,7),false,(131273/250000)⟩, ⟨areaIndex (0,1,3),true,(29827/62500)⟩,
   ⟨areaIndex (4,7,9),true,(217227/1000000)⟩, ⟨areaIndex (2,7,8),true,(111779/1000000)⟩, ⟨areaIndex (5,8,9),true,(98493/500000)⟩,
   ⟨areaIndex (3,5,7),true,(184887/1000000)⟩, ⟨areaIndex (1,5,7),true,(121193/1000000)⟩, ⟨areaIndex (4,8,9),true,(115313/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 92,[62, 732, 18],⟨areaIndex (0,1,9),true,(97427/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 24, 71],⟨areaIndex (0,2,3),true,(467093/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[700, 46, 71],⟨areaIndex (0,2,7),false,(316313/1000000)⟩⟩, .regular ⟨.polynomial 69,[701, 48, 689],⟨areaIndex (0,4,9),false,(412061/500000)⟩⟩,
   .regular ⟨.polynomial 93,[1, 76, 719],⟨areaIndex (0,2,5),false,(326357/500000)⟩⟩, .regular ⟨.polynomial 94,[17, 60, 12],⟨areaIndex (0,2,8),true,(372751/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 738, 74],⟨areaIndex (0,2,9),true,(11359/31250)⟩⟩, .regular ⟨.polynomial 31,[22, 744, 719],⟨areaIndex (0,3,4),true,(74107/250000)⟩⟩,
   .regular ⟨.polynomial 95,[31, 80, 67],⟨areaIndex (0,3,5),false,(673383/1000000)⟩⟩, .regular ⟨.polynomial 70,[53, 81, 67],⟨areaIndex (0,4,5),false,(157417/250000)⟩⟩,
   .regular ⟨.polynomial 96,[14, 747, 717],⟨areaIndex (0,7,8),false,(84773/250000)⟩⟩, .regular ⟨.polynomial 32,[748, 33, 22],⟨areaIndex (0,4,9),true,(84293/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(84293/200000)⟩, ⟨areaIndex (0,7,8),false,(84773/250000)⟩, ⟨areaIndex (0,4,5),false,(157417/250000)⟩,
   ⟨areaIndex (0,3,5),false,(673383/1000000)⟩, ⟨areaIndex (0,3,4),true,(74107/250000)⟩, ⟨areaIndex (0,2,9),true,(11359/31250)⟩,
   ⟨areaIndex (0,2,8),true,(372751/1000000)⟩, ⟨areaIndex (0,2,5),false,(326357/500000)⟩, ⟨areaIndex (0,4,9),false,(412061/500000)⟩,
   ⟨areaIndex (0,2,7),false,(316313/1000000)⟩, ⟨areaIndex (0,2,3),true,(467093/1000000)⟩, ⟨areaIndex (0,1,9),true,(97427/250000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 97,[84, 744, 69],⟨areaIndex (0,5,9),false,(744999/1000000)⟩⟩, .regular ⟨.polynomial 81,[90, 26, 73],⟨areaIndex (1,2,4),false,(324673/500000)⟩⟩,
   .regular ⟨.polynomial 98,[91, 85, 729],⟨areaIndex (1,2,5),false,(38657/62500)⟩⟩, .regular ⟨.polynomial 99,[34, 25, 24],⟨areaIndex (1,3,5),true,(55771/125000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 738, 94],⟨areaIndex (1,5,8),true,(361627/1000000)⟩⟩, .regular ⟨.polynomial 58,[27, 35, 37],⟨areaIndex (1,5,9),true,(189109/500000)⟩⟩,
   .regular ⟨.polynomial 71,[88, 733, 27],⟨areaIndex (2,3,5),true,(18367/40000)⟩⟩, .regular ⟨.polynomial 85,[100, 52, 50],⟨areaIndex (2,5,9),false,(143473/200000)⟩⟩,
   .regular ⟨.polynomial 85,[101, 53, 61],⟨areaIndex (3,5,9),false,(580373/1000000)⟩⟩, .regular ⟨.polynomial 79,[101, 707, 62],⟨areaIndex (4,5,9),false,(789617/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[737, 29, 100],⟨areaIndex (2,5,8),true,(352213/1000000)⟩⟩, .regular ⟨.polynomial 34,[738, 91, 43],⟨areaIndex (2,5,9),true,(46893/125000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(46893/125000)⟩, ⟨areaIndex (2,5,8),true,(352213/1000000)⟩, ⟨areaIndex (4,5,9),false,(789617/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(580373/1000000)⟩, ⟨areaIndex (2,5,9),false,(143473/200000)⟩, ⟨areaIndex (2,3,5),true,(18367/40000)⟩,
   ⟨areaIndex (1,5,9),true,(189109/500000)⟩, ⟨areaIndex (1,5,8),true,(361627/1000000)⟩, ⟨areaIndex (1,3,5),true,(55771/125000)⟩,
   ⟨areaIndex (1,2,5),false,(38657/62500)⟩, ⟨areaIndex (1,2,4),false,(324673/500000)⟩, ⟨areaIndex (0,5,9),false,(744999/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 72,[736, 734, 54],⟨areaIndex (3,4,5),true,(139953/500000)⟩⟩, .regular ⟨.polynomial 73,[55, 732, 103],⟨areaIndex (4,5,7),true,(16717/50000)⟩⟩,
   .regular ⟨.polynomial 59,[56, 37, 34],⟨areaIndex (4,5,9),true,(81241/200000)⟩⟩, .support 82 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [30, 104] ⟨areaIndex (0,1,2),false,(537543/1000000)⟩,
   .support 101 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1023/1000)⟩ [89, 105] ⟨areaIndex (1,2,3),false,(616219/1000000)⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,5),false,(360047/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (3,4,5),false,(21633/40000)⟩⟩, .regular ⟨.polynomial 60,[57],⟨areaIndex (2,4,5),false,(214459/250000)⟩⟩,
   .regular ⟨.polynomial 60,[85],⟨areaIndex (2,3,4),false,(4508/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[737, 52, 56, 95, 768, 16, 743],⟨areaIndex (5,7,8),true,(18453/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[737, 47, 78, 96, 6, 20],⟨areaIndex (1,2,7),false,(14583/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[738, 64, 772, 84, 787, 733],⟨areaIndex (0,2,8),false,(123023/200000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(123023/200000)⟩, ⟨areaIndex (1,2,7),false,(14583/40000)⟩, ⟨areaIndex (5,7,8),true,(18453/125000)⟩,
   ⟨areaIndex (2,3,4),false,(4508/15625)⟩, ⟨areaIndex (2,4,5),false,(214459/250000)⟩, ⟨areaIndex (3,4,5),false,(21633/40000)⟩,
   ⟨areaIndex (2,3,5),false,(360047/500000)⟩, ⟨areaIndex (1,2,3),false,(616219/1000000)⟩, ⟨areaIndex (0,1,2),false,(537543/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(81241/200000)⟩, ⟨areaIndex (4,5,7),true,(16717/50000)⟩, ⟨areaIndex (3,4,5),true,(139953/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[739, 65, 773, 85, 740, 730],⟨areaIndex (1,3,8),false,(133651/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[740, 66, 774, 86, 787, 728],⟨areaIndex (1,5,8),false,(304399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[741, 67, 775, 87, 784, 768, 6],⟨areaIndex (2,5,8),false,(145401/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[742, 68, 776, 88, 778, 764],⟨areaIndex (4,5,8),true,(23477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[41, 762, 95, 102, 742, 106],⟨areaIndex (0,5,7),false,(428541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[42, 763, 96, 103, 791, 3],⟨areaIndex (1,5,7),false,(42543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[43, 764, 97, 104, 40, 773, 106],⟨areaIndex (2,3,7),true,(45451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[44, 765, 98, 105, 97, 79, 71],⟨areaIndex (2,4,7),true,(225289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[45, 766, 99, 106, 37, 771, 100],⟨areaIndex (2,7,9),true,(82023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[46, 767, 100, 107, 782, 45],⟨areaIndex (4,7,8),false,(179827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[744, 2, 90, 58, 744],⟨areaIndex (0,2,7),false,(3951/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,3, true⟩,[745, 3, 91, 59, 751, 778, 741],⟨areaIndex (1,3,7),false,(238143/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(238143/500000)⟩, ⟨areaIndex (0,2,7),false,(3951/12500)⟩, ⟨areaIndex (4,7,8),false,(179827/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(82023/500000)⟩, ⟨areaIndex (2,4,7),true,(225289/1000000)⟩, ⟨areaIndex (2,3,7),true,(45451/250000)⟩,
   ⟨areaIndex (1,5,7),false,(42543/125000)⟩, ⟨areaIndex (0,5,7),false,(428541/1000000)⟩, ⟨areaIndex (4,5,8),true,(23477/250000)⟩,
   ⟨areaIndex (2,5,8),false,(145401/250000)⟩, ⟨areaIndex (1,5,8),false,(304399/500000)⟩, ⟨areaIndex (1,3,8),false,(133651/200000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[746, 4, 92, 60, 748, 775, 738],⟨areaIndex (1,7,9),false,(46827/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[747, 5, 93, 61, 795, 17],⟨areaIndex (2,5,7),false,(141901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[748, 6, 94, 62, 747, 736],⟨areaIndex (2,7,9),false,(370461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[749, 7, 95, 63, 83, 770, 762],⟨areaIndex (3,7,9),true,(132029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[750, 80, 789, 46, 752, 779, 742],⟨areaIndex (1,8,9),false,(725807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[751, 81, 790, 47, 750, 739],⟨areaIndex (2,8,9),false,(22419/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[751, 9, 786, 66, 46, 80, 765],⟨areaIndex (3,4,7),true,(29821/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[752, 10, 787, 67, 70, 119, 118],⟨areaIndex (3,7,8),true,(6307/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, true⟩,[60, 763, 111, 793, 752, 79],⟨areaIndex (0,3,8),false,(200227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[61, 764, 112, 794, 47, 16],⟨areaIndex (0,5,8),false,(19301/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[62, 765, 113, 795, 54, 790],⟨areaIndex (0,8,9),false,(32233/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[63, 766, 114, 796, 811, 95, 788],⟨areaIndex (1,2,8),true,(101079/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(101079/1000000)⟩, ⟨areaIndex (0,8,9),false,(32233/62500)⟩, ⟨areaIndex (0,5,8),false,(19301/40000)⟩,
   ⟨areaIndex (0,3,8),false,(200227/500000)⟩, ⟨areaIndex (3,7,8),true,(6307/50000)⟩, ⟨areaIndex (3,4,7),true,(29821/200000)⟩,
   ⟨areaIndex (2,8,9),false,(22419/50000)⟩, ⟨areaIndex (1,8,9),false,(725807/1000000)⟩, ⟨areaIndex (3,7,9),true,(132029/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(370461/1000000)⟩, ⟨areaIndex (2,5,7),false,(141901/500000)⟩, ⟨areaIndex (1,7,9),false,(46827/100000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[64, 767, 115, 797, 65, 87, 79],⟨areaIndex (1,3,8),true,(205019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[65, 768, 116, 798, 812, 74],⟨areaIndex (1,4,8),true,(29981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[66, 769, 117, 799, 124, 64],⟨areaIndex (1,7,8),false,(189801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[67, 770, 118, 800, 62, 79, 81],⟨areaIndex (1,8,9),true,(51487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[68, 771, 119, 801, 62, 90, 21],⟨areaIndex (2,3,8),true,(206733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[69, 772, 120, 802, 119, 21],⟨areaIndex (2,4,8),true,(82957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,5, false⟩,[70, 773, 121, 803, 807, 35, 75],⟨areaIndex (3,5,8),false,(60007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[71, 774, 122, 804, 99, 778, 15],⟨areaIndex (3,8,9),true,(63481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,5,7, true⟩,[72, 775, 123, 805, 804, 126],⟨areaIndex (5,7,8),false,(66511/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[73, 776, 124, 806, 106, 47, 89],⟨areaIndex (5,8,9),false,(472233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,8,9, false⟩,[40, 79, 785, 27, 16, 2, 0],⟨areaIndex (7,8,9),false,(388723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[39, 45, 786, 27, 823, 822, 821],⟨areaIndex (0,1,7),true,(31631/200000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(31631/200000)⟩, ⟨areaIndex (7,8,9),false,(388723/1000000)⟩, ⟨areaIndex (5,8,9),false,(472233/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(66511/200000)⟩, ⟨areaIndex (3,8,9),true,(63481/500000)⟩, ⟨areaIndex (3,5,8),false,(60007/200000)⟩,
   ⟨areaIndex (2,4,8),true,(82957/500000)⟩, ⟨areaIndex (2,3,8),true,(206733/1000000)⟩, ⟨areaIndex (1,8,9),true,(51487/250000)⟩,
   ⟨areaIndex (1,7,8),false,(189801/1000000)⟩, ⟨areaIndex (1,4,8),true,(29981/200000)⟩, ⟨areaIndex (1,3,8),true,(205019/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,9, false⟩,[40, 46, 787, 28, 769, 60, 109],⟨areaIndex (0,7,9),false,(354893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[41, 47, 788, 29, 40, 43],⟨areaIndex (2,3,7),false,(7853/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[42, 48, 789, 30, 42],⟨areaIndex (2,4,7),false,(13453/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[43, 49, 790, 31, 42, 44],⟨areaIndex (3,4,7),false,(76771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[44, 50, 791, 32, 46, 51],⟨areaIndex (3,5,7),false,(52821/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, false⟩,[45, 51, 792, 33, 110, 102, 56],⟨areaIndex (3,7,9),false,(410663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[46, 52, 793, 34, 46],⟨areaIndex (4,5,7),false,(539547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[47, 53, 794, 35, 765, 57],⟨areaIndex (4,7,9),false,(128881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[48, 54, 795, 36, 60, 53],⟨areaIndex (5,7,9),false,(407159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[49, 41, 58, 15, 48, 51],⟨areaIndex (2,3,8),false,(92813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[50, 42, 59, 16, 50],⟨areaIndex (2,4,8),false,(82343/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[51, 43, 60, 17, 50, 52],⟨areaIndex (3,4,8),false,(291151/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(291151/1000000)⟩, ⟨areaIndex (2,4,8),false,(82343/200000)⟩, ⟨areaIndex (2,3,8),false,(92813/200000)⟩,
   ⟨areaIndex (5,7,9),false,(407159/1000000)⟩, ⟨areaIndex (4,7,9),false,(128881/250000)⟩, ⟨areaIndex (4,5,7),false,(539547/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(410663/1000000)⟩, ⟨areaIndex (3,5,7),false,(52821/125000)⟩, ⟨areaIndex (3,4,7),false,(76771/200000)⟩,
   ⟨areaIndex (2,4,7),false,(13453/31250)⟩, ⟨areaIndex (2,3,7),false,(7853/20000)⟩, ⟨areaIndex (0,7,9),false,(354893/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, false⟩,[52, 44, 61, 18, 117, 109, 63],⟨areaIndex (3,8,9),false,(102349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[53, 45, 62, 19, 771, 63],⟨areaIndex (4,8,9),false,(51559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[55, 46, 796, 798, 34, 92, 106],⟨areaIndex (7,8,9),true,(137773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[8, 53, 794, 47, 826, 91],⟨areaIndex (0,4,8),false,(54977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[9, 54, 795, 48, 122, 64, 43],⟨areaIndex (2,8,9),true,(5021/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, false⟩,[10, 55, 796, 49, 13, 12],⟨areaIndex (3,7,8),false,(338429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[11, 56, 797, 50, 11],⟨areaIndex (4,5,8),false,(298923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[69, 99, 102, 51, 135, 827, 823],⟨areaIndex (0,7,8),true,(154671/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(154671/1000000)⟩, ⟨areaIndex (4,5,8),false,(298923/1000000)⟩, ⟨areaIndex (3,7,8),false,(338429/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(5021/25000)⟩, ⟨areaIndex (0,4,8),false,(54977/200000)⟩, ⟨areaIndex (7,8,9),true,(137773/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(51559/125000)⟩, ⟨areaIndex (3,8,9),false,(102349/250000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(537543/1000000)⟩, ⟨areaIndex (0,1,3),true,(29827/62500)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(31631/200000)⟩,
   ⟨areaIndex (0,1,7),false,(342987/1000000)⟩, ⟨areaIndex (0,1,8),true,(405311/1000000)⟩, ⟨areaIndex (0,1,8),false,(592833/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(97427/250000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(467093/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(873781/1000000)⟩, ⟨areaIndex (0,2,4),true,(11117/15625)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(326357/500000)⟩, ⟨areaIndex (0,2,7),true,(26691/250000)⟩,
   ⟨areaIndex (0,2,7),false,(3951/12500)⟩, ⟨areaIndex (0,2,8),true,(372751/1000000)⟩, ⟨areaIndex (0,2,8),false,(123023/200000)⟩,
   ⟨areaIndex (0,2,9),true,(11359/31250)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(74107/250000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(673383/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(179041/1000000)⟩, ⟨areaIndex (0,3,7),false,(233897/500000)⟩, ⟨areaIndex (0,3,8),true,(27607/250000)⟩,
   ⟨areaIndex (0,3,8),false,(200227/500000)⟩, ⟨areaIndex (0,3,9),true,(7679/31250)⟩, ⟨areaIndex (0,3,9),false,(666407/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(157417/250000)⟩, ⟨areaIndex (0,4,7),true,(21263/62500)⟩,
   ⟨areaIndex (0,4,7),false,(131273/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(54977/200000)⟩,
   ⟨areaIndex (0,4,9),true,(84293/200000)⟩, ⟨areaIndex (0,4,9),false,(412061/500000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),false,(428541/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(19301/40000)⟩,
   ⟨areaIndex (0,5,9),true,(18869/200000)⟩, ⟨areaIndex (0,5,9),false,(744999/1000000)⟩, ⟨areaIndex (0,7,8),true,(154671/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(84773/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(354893/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(6661/31250)⟩, ⟨areaIndex (0,8,9),false,(32233/62500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(616219/1000000)⟩, ⟨areaIndex (1,2,4),true,(120511/1000000)⟩, ⟨areaIndex (1,2,4),false,(324673/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(38657/62500)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(14583/40000)⟩, ⟨areaIndex (1,2,8),true,(101079/1000000)⟩, ⟨areaIndex (1,2,8),false,(510421/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(7893/50000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,3,5),true,(55771/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(17511/125000)⟩, ⟨areaIndex (1,3,7),false,(238143/500000)⟩, ⟨areaIndex (1,3,8),true,(205019/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(133651/200000)⟩, ⟨areaIndex (1,3,9),true,(23457/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(38097/250000)⟩,
   ⟨areaIndex (1,4,7),false,(42159/125000)⟩, ⟨areaIndex (1,4,8),true,(29981/200000)⟩, ⟨areaIndex (1,4,8),false,(42159/125000)⟩,
   ⟨areaIndex (1,4,9),true,(216479/1000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(121193/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(42543/125000)⟩, ⟨areaIndex (1,5,8),true,(361627/1000000)⟩, ⟨areaIndex (1,5,8),false,(304399/500000)⟩,
   ⟨areaIndex (1,5,9),true,(189109/500000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(189801/1000000)⟩, ⟨areaIndex (1,7,9),true,(27721/200000)⟩, ⟨areaIndex (1,7,9),false,(46827/100000)⟩,
   ⟨areaIndex (1,8,9),true,(51487/250000)⟩, ⟨areaIndex (1,8,9),false,(725807/1000000)⟩, ⟨areaIndex (2,3,4),true,(35541/250000)⟩,
   ⟨areaIndex (2,3,4),false,(4508/15625)⟩, ⟨areaIndex (2,3,5),true,(18367/40000)⟩, ⟨areaIndex (2,3,5),false,(360047/500000)⟩,
   ⟨areaIndex (2,3,7),true,(45451/250000)⟩, ⟨areaIndex (2,3,7),false,(7853/20000)⟩, ⟨areaIndex (2,3,8),true,(206733/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(92813/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(235167/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(11117/15625)⟩, ⟨areaIndex (2,4,5),false,(214459/250000)⟩, ⟨areaIndex (2,4,7),true,(225289/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(13453/31250)⟩, ⟨areaIndex (2,4,8),true,(82957/500000)⟩, ⟨areaIndex (2,4,8),false,(82343/200000)⟩,
   ⟨areaIndex (2,4,9),true,(165537/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(141901/500000)⟩, ⟨areaIndex (2,5,8),true,(352213/1000000)⟩, ⟨areaIndex (2,5,8),false,(145401/250000)⟩,
   ⟨areaIndex (2,5,9),true,(46893/125000)⟩, ⟨areaIndex (2,5,9),false,(143473/200000)⟩, ⟨areaIndex (2,7,8),true,(111779/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(258681/1000000)⟩, ⟨areaIndex (2,7,9),true,(82023/500000)⟩, ⟨areaIndex (2,7,9),false,(370461/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(5021/25000)⟩, ⟨areaIndex (2,8,9),false,(22419/50000)⟩, ⟨areaIndex (3,4,5),true,(139953/500000)⟩,
   ⟨areaIndex (3,4,5),false,(21633/40000)⟩, ⟨areaIndex (3,4,7),true,(29821/200000)⟩, ⟨areaIndex (3,4,7),false,(76771/200000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(291151/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(127993/500000)⟩, ⟨areaIndex (3,5,7),true,(184887/1000000)⟩, ⟨areaIndex (3,5,7),false,(52821/125000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(60007/200000)⟩, ⟨areaIndex (3,5,9),true,(118961/500000)⟩,
   ⟨areaIndex (3,5,9),false,(580373/1000000)⟩, ⟨areaIndex (3,7,8),true,(6307/50000)⟩, ⟨areaIndex (3,7,8),false,(338429/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(132029/1000000)⟩, ⟨areaIndex (3,7,9),false,(410663/1000000)⟩, ⟨areaIndex (3,8,9),true,(63481/500000)⟩,
   ⟨areaIndex (3,8,9),false,(102349/250000)⟩, ⟨areaIndex (4,5,7),true,(16717/50000)⟩, ⟨areaIndex (4,5,7),false,(539547/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(23477/250000)⟩, ⟨areaIndex (4,5,8),false,(298923/1000000)⟩, ⟨areaIndex (4,5,9),true,(81241/200000)⟩,
   ⟨areaIndex (4,5,9),false,(789617/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(179827/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(217227/1000000)⟩, ⟨areaIndex (4,7,9),false,(128881/250000)⟩, ⟨areaIndex (4,8,9),true,(115313/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(51559/125000)⟩, ⟨areaIndex (5,7,8),true,(18453/125000)⟩, ⟨areaIndex (5,7,8),false,(66511/200000)⟩,
   ⟨areaIndex (5,7,9),true,(5921/50000)⟩, ⟨areaIndex (5,7,9),false,(407159/1000000)⟩, ⟨areaIndex (5,8,9),true,(98493/500000)⟩,
   ⟨areaIndex (5,8,9),false,(472233/1000000)⟩, ⟨areaIndex (7,8,9),true,(137773/1000000)⟩, ⟨areaIndex (7,8,9),false,(388723/1000000)⟩]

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
  have hsub : exported.all (state64.contains) = true := by decide +kernel
  intro e he
  exact hb65 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage0
