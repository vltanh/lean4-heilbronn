module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmpmStage0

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩,
   ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩,
   ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩,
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 1 2 3 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 9 1 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 3 0 1 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 0 1 2 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 1 2 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 1 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 1 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,4,5)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,4,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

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

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 4 0 2 5 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 1 3 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 1 4 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 5 1 4 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 3 5 2 4 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,1,4,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[(1,3,4),(1,3,7)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(3,4,7)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 8) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 7 0 1 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 7 8 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,1,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,5,7)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 4 7 2 3 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨2,1,3,7,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,4,7)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,3,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,3,5,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,4,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 4 1 2 5 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 8 2 3 4 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 1 8 0 2 4 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 8 0 4 7 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 7 9 0 1 2 4

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 8 9 0 1 2 4

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,1,3,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,2,3,4)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,2,3,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,5,7)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,3,5,7)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,2,5,7)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (3,5,7,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 32],⟨areaIndex (7,8,9),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[28, 70, 49],⟨areaIndex (0,4,7),false,(649583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 60, 33],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[75, 60, 74, 69, 25],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 58, 0, 63, 23],⟨areaIndex (0,1,7),true,(119747/1000000)⟩⟩, .regular ⟨.polynomial 5,[73, 59, 71, 64, 24],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[77, 52, 1, 53, 31],⟨areaIndex (1,4,7),true,(118663/1000000)⟩⟩, .regular ⟨.polynomial 7,[79, 48, 75, 59, 28],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 8,[61, 51, 60, 52, 11],⟨areaIndex (1,2,3),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 9,[77, 2, 68, 1, 36],⟨areaIndex (2,4,7),true,(33673/250000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 51, 67, 2, 32],⟨areaIndex (1,4,9),true,(19801/125000)⟩⟩, .regular ⟨.polynomial 11,[82, 43, 69, 4, 9],⟨areaIndex (1,4,8),true,(116347/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(116347/1000000)⟩, ⟨areaIndex (1,4,9),true,(19801/125000)⟩, ⟨areaIndex (2,4,7),true,(33673/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101017/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (1,4,7),true,(118663/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,7),true,(119747/1000000)⟩, ⟨areaIndex (0,1,9),true,(146423/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(649583/1000000)⟩, ⟨areaIndex (7,8,9),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[71, 1, 69, 5, 39],⟨areaIndex (4,7,9),true,(18931/125000)⟩⟩, .regular ⟨.polynomial 13,[81, 45, 71, 3, 11],⟨areaIndex (2,4,8),true,(59321/500000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 1, 71, 46, 12],⟨areaIndex (4,8,9),true,(121041/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 49, 54, 53, 22],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 57, 73, 68, 26],⟨areaIndex (0,2,9),true,(94877/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 52, 74, 60, 37],⟨areaIndex (2,4,9),true,(18641/200000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 90, 62, 89, 26, 44, 23],⟨areaIndex (0,1,3),true,(375943/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 15, 65, 76, 7, 73, 16],⟨areaIndex (1,4,7),true,(128187/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[91, 63, 77, 11, 16, 65, 43],⟨areaIndex (1,4,9),true,(84499/500000)⟩⟩, .regular ⟨.polynomial 21,[72, 61, 58, 74, 1, 65, 26],⟨areaIndex (1,3,7),true,(126077/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[94, 55, 14, 78, 93, 62, 44],⟨areaIndex (1,5,7),true,(114061/1000000)⟩⟩, .regular ⟨.polynomial 23,[95, 55, 15, 78, 91, 69, 50],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (1,5,7),true,(114061/1000000)⟩, ⟨areaIndex (1,3,7),true,(126077/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(84499/500000)⟩, ⟨areaIndex (1,4,7),true,(128187/1000000)⟩, ⟨areaIndex (0,1,3),true,(375943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(18641/200000)⟩, ⟨areaIndex (0,2,9),true,(94877/1000000)⟩, ⟨areaIndex (4,5,8),true,(24183/250000)⟩,
   ⟨areaIndex (4,8,9),true,(121041/1000000)⟩, ⟨areaIndex (2,4,8),true,(59321/500000)⟩, ⟨areaIndex (4,7,9),true,(18931/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 79, 81, 70, 20, 56, 51],⟨areaIndex (7,8,9),true,(28087/250000)⟩⟩, .regular ⟨.polynomial 25,[76, 55, 63, 71, 75, 57, 36],⟨areaIndex (3,7,8),true,(98377/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[97, 52, 37],⟨areaIndex (0,4,5),false,(176683/250000)⟩⟩, .regular ⟨.polynomial 27,[54, 85, 15],⟨areaIndex (0,1,8),false,(156559/250000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 83, 74],⟨areaIndex (0,1,8),true,(305747/1000000)⟩⟩, .regular ⟨.polynomial 29,[51, 86, 33],⟨areaIndex (0,2,9),false,(493577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[85, 84, 5],⟨areaIndex (0,8,9),true,(74587/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 77, 61],⟨areaIndex (1,5,8),true,(300061/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[72, 8, 62],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 65, 63],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩,
   .regular ⟨.polynomial 34,[25],⟨areaIndex (1,2,5),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 35,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101017/1000000)⟩, ⟨areaIndex (4,5,7),true,(70683/250000)⟩,
   ⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (1,5,8),true,(300061/1000000)⟩, ⟨areaIndex (0,8,9),true,(74587/250000)⟩,
   ⟨areaIndex (0,2,9),false,(493577/1000000)⟩, ⟨areaIndex (0,1,8),true,(305747/1000000)⟩, ⟨areaIndex (0,1,8),false,(156559/250000)⟩,
   ⟨areaIndex (0,4,5),false,(176683/250000)⟩, ⟨areaIndex (3,7,8),true,(98377/1000000)⟩, ⟨areaIndex (7,8,9),true,(28087/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[80],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[64, 25, 95, 8, 63, 10],⟨areaIndex (0,5,8),false,(11749/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[65, 26, 96, 9, 108, 49],⟨areaIndex (1,5,8),false,(323879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[11, 85, 94, 34, 65, 1],⟨areaIndex (0,5,7),false,(122517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[12, 86, 95, 35, 108, 32, 26],⟨areaIndex (2,4,7),true,(197207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[13, 87, 96, 36, 98, 20, 26],⟨areaIndex (4,7,9),true,(853/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[64, 1, 101, 36, 64],⟨areaIndex (0,4,7),false,(290779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,3, true⟩,[65, 2, 102, 37, 71, 34, 57],⟨areaIndex (1,3,7),false,(542393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[66, 3, 103, 38, 105, 87, 79],⟨areaIndex (3,7,9),true,(134607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[2, 77, 100, 103, 18, 5],⟨areaIndex (0,5,8),false,(559067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[3, 78, 101, 104, 27, 97, 24],⟨areaIndex (1,3,8),true,(42287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[4, 79, 102, 105, 118, 27],⟨areaIndex (1,4,8),true,(3287/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(3287/25000)⟩, ⟨areaIndex (1,3,8),true,(42287/250000)⟩, ⟨areaIndex (0,5,8),false,(559067/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(134607/1000000)⟩, ⟨areaIndex (1,3,7),false,(542393/1000000)⟩, ⟨areaIndex (0,4,7),false,(290779/500000)⟩,
   ⟨areaIndex (4,7,9),true,(853/4000)⟩, ⟨areaIndex (2,4,7),true,(197207/1000000)⟩, ⟨areaIndex (0,5,7),false,(122517/250000)⟩,
   ⟨areaIndex (1,5,8),false,(323879/500000)⟩, ⟨areaIndex (0,5,8),false,(11749/20000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[5, 80, 103, 106, 116, 7],⟨areaIndex (2,4,8),true,(142517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[6, 81, 104, 107, 106, 7],⟨areaIndex (4,8,9),true,(145083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[69, 0, 19, 108, 69],⟨areaIndex (0,8,9),false,(321027/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[62, 35, 19, 3, 42, 96, 95],⟨areaIndex (2,3,8),true,(9769/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[13, 82, 98, 29, 78, 6],⟨areaIndex (0,5,7),false,(473071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,3, false⟩,[14, 83, 99, 30, 103, 6],⟨areaIndex (1,3,7),true,(129423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 84, 100, 31, 45, 98, 2],⟨areaIndex (2,3,7),true,(12673/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[16, 85, 101, 32, 47, 97, 6],⟨areaIndex (2,4,7),true,(198363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[20, 90, 23, 4, 123, 120],⟨areaIndex (0,5,8),true,(487/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 91, 24, 5, 99, 95],⟨areaIndex (4,5,8),true,(100447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[63, 24, 98, 2, 130, 129, 128],⟨areaIndex (0,1,7),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[64, 25, 99, 3, 67, 22],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (0,1,7),true,(156401/1000000)⟩, ⟨areaIndex (4,5,8),true,(100447/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(487/5000)⟩, ⟨areaIndex (2,4,7),true,(198363/1000000)⟩, ⟨areaIndex (2,3,7),true,(12673/62500)⟩,
   ⟨areaIndex (1,3,7),true,(129423/1000000)⟩, ⟨areaIndex (0,5,7),false,(473071/1000000)⟩, ⟨areaIndex (2,3,8),true,(9769/50000)⟩,
   ⟨areaIndex (0,8,9),false,(321027/500000)⟩, ⟨areaIndex (4,8,9),true,(145083/1000000)⟩, ⟨areaIndex (2,4,8),true,(142517/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[65, 26, 100, 4, 24, 98],⟨areaIndex (3,5,7),false,(37339/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[66, 27, 101, 5, 66],⟨areaIndex (4,5,7),false,(295107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 92, 94, 4, 35, 9],⟨areaIndex (0,5,8),false,(555607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 93, 95, 5, 114, 113, 9],⟨areaIndex (1,3,8),true,(55231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 94, 96, 6, 109, 108, 9],⟨areaIndex (2,3,8),true,(223471/1000000)⟩⟩, .regular ⟨.polynomial 36,[41, 97],⟨areaIndex (0,2,4),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 0,[98, 41],⟨areaIndex (0,4,9),true,(356099/500000)⟩⟩, .regular ⟨.polynomial 37,[113, 41],⟨areaIndex (1,3,5),true,(698227/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 42],⟨areaIndex (2,3,5),true,(140973/200000)⟩⟩, .regular ⟨.polynomial 39,[45, 101],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 1,[97, 11, 50],⟨areaIndex (0,4,7),false,(110199/200000)⟩⟩, .regular ⟨.polynomial 1,[98, 12, 130],⟨areaIndex (1,4,7),false,(200091/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(200091/500000)⟩, ⟨areaIndex (0,4,7),false,(110199/200000)⟩, ⟨areaIndex (2,4,5),true,(21859/31250)⟩,
   ⟨areaIndex (2,3,5),true,(140973/200000)⟩, ⟨areaIndex (1,3,5),true,(698227/1000000)⟩, ⟨areaIndex (0,4,9),true,(356099/500000)⟩,
   ⟨areaIndex (0,2,4),true,(21859/31250)⟩, ⟨areaIndex (2,3,8),true,(223471/1000000)⟩, ⟨areaIndex (1,3,8),true,(55231/250000)⟩,
   ⟨areaIndex (0,5,8),false,(555607/1000000)⟩, ⟨areaIndex (4,5,7),false,(295107/500000)⟩, ⟨areaIndex (3,5,7),false,(37339/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[99, 130, 24],⟨areaIndex (0,1,8),false,(611103/1000000)⟩⟩, .regular ⟨.polynomial 41,[135, 16, 107],⟨areaIndex (0,3,5),true,(1417/5000)⟩⟩,
   .regular ⟨.polynomial 42,[137, 128, 29],⟨areaIndex (0,3,9),true,(320607/1000000)⟩⟩, .regular ⟨.polynomial 43,[39, 10, 109],⟨areaIndex (2,5,8),false,(590529/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 108, 106],⟨areaIndex (4,5,7),true,(286447/1000000)⟩⟩, .regular ⟨.polynomial 3,[149, 10, 148, 60, 99],⟨areaIndex (0,1,9),true,(149821/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[149, 124, 19, 30, 5],⟨areaIndex (1,4,7),true,(27853/200000)⟩⟩, .regular ⟨.polynomial 7,[151, 61, 13, 131, 49],⟨areaIndex (1,2,4),true,(149359/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 123, 132, 11, 83],⟨areaIndex (1,2,3),true,(103441/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 124, 133, 12, 98],⟨areaIndex (2,5,9),true,(13499/125000)⟩⟩,
   .regular ⟨.polynomial 10,[153, 64, 15, 2, 104],⟨areaIndex (1,4,9),true,(38807/200000)⟩⟩, .regular ⟨.polynomial 11,[154, 115, 141, 4, 12],⟨areaIndex (1,4,8),true,(140643/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(140643/1000000)⟩, ⟨areaIndex (1,4,9),true,(38807/200000)⟩, ⟨areaIndex (2,5,9),true,(13499/125000)⟩,
   ⟨areaIndex (1,2,3),true,(103441/1000000)⟩, ⟨areaIndex (1,2,4),true,(149359/1000000)⟩, ⟨areaIndex (1,4,7),true,(27853/200000)⟩,
   ⟨areaIndex (0,1,9),true,(149821/1000000)⟩, ⟨areaIndex (4,5,7),true,(286447/1000000)⟩, ⟨areaIndex (2,5,8),false,(590529/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(320607/1000000)⟩, ⟨areaIndex (0,3,5),true,(1417/5000)⟩, ⟨areaIndex (0,1,8),false,(611103/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[142, 42, 17, 116, 13],⟨areaIndex (4,8,9),true,(78101/500000)⟩⟩, .regular ⟨.polynomial 45,[155, 16, 11, 50, 98],⟨areaIndex (0,2,5),true,(19023/200000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 120, 53, 124, 50],⟨areaIndex (4,5,8),true,(10101/100000)⟩⟩, .regular ⟨.polynomial 46,[28, 119, 146, 133, 15],⟨areaIndex (0,7,8),true,(1581/15625)⟩⟩,
   .regular ⟨.polynomial 47,[65, 120, 134, 11, 16],⟨areaIndex (5,7,8),true,(3723/40000)⟩⟩, .regular ⟨.polynomial 16,[11, 71, 22, 141, 99],⟨areaIndex (0,2,9),true,(97353/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 125, 23, 133, 110],⟨areaIndex (2,4,9),true,(2989/31250)⟩⟩, .regular ⟨.polynomial 19,[123, 13, 137, 24, 7, 145, 40],⟨areaIndex (1,4,7),true,(145233/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 0, 132, 163, 148, 12, 103],⟨areaIndex (0,2,7),true,(104637/1000000)⟩⟩, .regular ⟨.polynomial 49,[67, 58, 139, 24, 29, 133, 17],⟨areaIndex (1,3,7),true,(162627/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[126, 59, 140, 24, 10, 134, 18],⟨areaIndex (1,4,7),true,(148217/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 129, 127, 27, 141, 133, 34],⟨areaIndex (1,4,8),true,(146241/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(146241/1000000)⟩, ⟨areaIndex (1,4,7),true,(148217/1000000)⟩, ⟨areaIndex (1,3,7),true,(162627/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(104637/1000000)⟩, ⟨areaIndex (1,4,7),true,(145233/1000000)⟩, ⟨areaIndex (2,4,9),true,(2989/31250)⟩,
   ⟨areaIndex (0,2,9),true,(97353/1000000)⟩, ⟨areaIndex (5,7,8),true,(3723/40000)⟩, ⟨areaIndex (0,7,8),true,(1581/15625)⟩,
   ⟨areaIndex (4,5,8),true,(10101/100000)⟩, ⟨areaIndex (0,2,5),true,(19023/200000)⟩, ⟨areaIndex (4,8,9),true,(78101/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 52,[40, 130, 128, 27, 72, 134, 35],⟨areaIndex (2,4,8),true,(78057/500000)⟩⟩, .regular ⟨.polynomial 22,[169, 20, 17, 153, 168, 137, 119],⟨areaIndex (1,5,7),true,(59593/500000)⟩⟩,
   .regular ⟨.polynomial 23,[170, 130, 18, 10, 32, 144, 125],⟨areaIndex (2,7,8),true,(10629/100000)⟩⟩, .regular ⟨.polynomial 24,[16, 11, 32, 145, 21, 131, 126],⟨areaIndex (7,8,9),true,(59719/500000)⟩⟩,
   .regular ⟨.polynomial 25,[151, 11, 138, 146, 32, 132, 111],⟨areaIndex (3,7,8),true,(19767/200000)⟩⟩, .regular ⟨.polynomial 53,[128, 42, 6],⟨areaIndex (0,4,7),false,(106193/200000)⟩⟩,
   .regular ⟨.polynomial 27,[129, 160, 6],⟨areaIndex (0,1,8),false,(298171/500000)⟩⟩, .regular ⟨.polynomial 28,[44, 15, 149],⟨areaIndex (0,1,8),true,(70117/200000)⟩⟩,
   .regular ⟨.polynomial 29,[126, 37, 108],⟨areaIndex (0,2,9),false,(475379/1000000)⟩⟩, .regular ⟨.polynomial 54,[163, 17, 137],⟨areaIndex (0,4,7),true,(17949/62500)⟩⟩,
   .regular ⟨.polynomial 31,[8, 152, 17],⟨areaIndex (1,5,8),true,(305261/1000000)⟩⟩, .regular ⟨.polynomial 32,[147, 8, 18],⟨areaIndex (2,5,8),true,(58473/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(58473/200000)⟩, ⟨areaIndex (1,5,8),true,(305261/1000000)⟩, ⟨areaIndex (0,4,7),true,(17949/62500)⟩,
   ⟨areaIndex (0,2,9),false,(475379/1000000)⟩, ⟨areaIndex (0,1,8),true,(70117/200000)⟩, ⟨areaIndex (0,1,8),false,(298171/500000)⟩,
   ⟨areaIndex (0,4,7),false,(106193/200000)⟩, ⟨areaIndex (3,7,8),true,(19767/200000)⟩, ⟨areaIndex (7,8,9),true,(59719/500000)⟩,
   ⟨areaIndex (2,7,8),true,(10629/100000)⟩, ⟨areaIndex (1,5,7),true,(59593/500000)⟩, ⟨areaIndex (2,4,8),true,(78057/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[21, 140, 19],⟨areaIndex (4,5,7),true,(57417/200000)⟩⟩, .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [49, 65] ⟨areaIndex (1,3,4),false,(582629/1000000)⟩,
   .regular ⟨.polynomial 34,[29],⟨areaIndex (1,2,5),true,(103441/1000000)⟩⟩, .regular ⟨.polynomial 35,[42],⟨areaIndex (3,4,5),false,(59027/200000)⟩⟩,
   .regular ⟨.polynomial 56,[42],⟨areaIndex (2,3,4),false,(9391/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[140, 18, 7, 54, 141, 3],⟨areaIndex (1,3,7),false,(261057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[141, 19, 8, 55, 141],⟨areaIndex (1,4,7),false,(195999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[142, 19, 173, 11, 37, 134],⟨areaIndex (0,8,9),false,(122293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[143, 20, 174, 12, 143],⟨areaIndex (1,4,8),false,(195999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[144, 21, 175, 13, 187, 128],⟨areaIndex (1,5,8),false,(612891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[15, 164, 30, 59, 144, 55],⟨areaIndex (0,5,7),false,(18511/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[16, 165, 31, 60, 53, 39, 22],⟨areaIndex (2,4,7),true,(236923/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(236923/1000000)⟩, ⟨areaIndex (0,5,7),false,(18511/40000)⟩, ⟨areaIndex (1,5,8),false,(612891/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(195999/500000)⟩, ⟨areaIndex (0,8,9),false,(122293/200000)⟩, ⟨areaIndex (1,4,7),false,(195999/500000)⟩,
   ⟨areaIndex (1,3,7),false,(261057/500000)⟩, ⟨areaIndex (2,3,4),false,(9391/31250)⟩, ⟨areaIndex (3,4,5),false,(59027/200000)⟩,
   ⟨areaIndex (1,2,5),true,(103441/1000000)⟩, ⟨areaIndex (1,3,4),false,(582629/1000000)⟩, ⟨areaIndex (4,5,7),true,(57417/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[17, 166, 32, 61, 53, 37, 35],⟨areaIndex (4,7,9),true,(249329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[143, 1, 15, 28, 145, 173, 131],⟨areaIndex (1,7,9),false,(523323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[144, 2, 16, 29, 47, 165, 157],⟨areaIndex (3,7,9),true,(154169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[21, 155, 35, 181, 96, 4],⟨areaIndex (0,5,8),false,(540217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[22, 156, 36, 182, 195, 29],⟨areaIndex (1,4,8),true,(36879/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[144, 4, 179, 19, 197, 45, 177],⟨areaIndex (1,2,7),true,(19791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[137, 39, 19, 1, 178, 35, 44],⟨areaIndex (2,8,9),true,(3857/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 38, 173, 29, 46, 58, 62],⟨areaIndex (2,3,7),true,(109021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[10, 39, 174, 30, 180, 46, 1],⟨areaIndex (2,7,9),true,(4797/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[93, 163, 21, 64, 59, 167],⟨areaIndex (4,5,8),true,(1017/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[135, 21, 170, 10, 152, 190],⟨areaIndex (0,4,7),false,(526661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[136, 22, 171, 11, 18, 19],⟨areaIndex (3,4,7),false,(133683/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(133683/500000)⟩, ⟨areaIndex (0,4,7),false,(526661/1000000)⟩, ⟨areaIndex (4,5,8),true,(1017/10000)⟩,
   ⟨areaIndex (2,7,9),true,(4797/50000)⟩, ⟨areaIndex (2,3,7),true,(109021/500000)⟩, ⟨areaIndex (2,8,9),true,(3857/40000)⟩,
   ⟨areaIndex (1,2,7),true,(19791/200000)⟩, ⟨areaIndex (1,4,8),true,(36879/250000)⟩, ⟨areaIndex (0,5,8),false,(540217/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(154169/1000000)⟩, ⟨areaIndex (1,7,9),false,(523323/1000000)⟩, ⟨areaIndex (4,7,9),true,(249329/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[137, 23, 172, 12, 96, 170],⟨areaIndex (3,5,7),false,(69719/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[138, 24, 173, 13, 138],⟨areaIndex (4,5,7),false,(275827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 45, 166, 4, 185, 66, 40],⟨areaIndex (1,3,8),true,(15117/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 46, 167, 5, 180, 66, 7],⟨areaIndex (2,3,8),true,(58913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 47, 168, 6, 45, 54, 7],⟨areaIndex (2,8,9),true,(48891/500000)⟩⟩, .regular ⟨.polynomial 36,[38, 169],⟨areaIndex (0,2,4),true,(35307/50000)⟩⟩,
   .regular ⟨.polynomial 0,[170, 38],⟨areaIndex (0,4,9),true,(89911/125000)⟩⟩, .regular ⟨.polynomial 37,[185, 38],⟨areaIndex (1,3,5),true,(139737/200000)⟩⟩,
   .regular ⟨.polynomial 38,[41, 39],⟨areaIndex (2,3,5),true,(28479/40000)⟩⟩, .regular ⟨.polynomial 39,[42, 173],⟨areaIndex (2,4,5),true,(35307/50000)⟩⟩,
   .regular ⟨.polynomial 42,[205, 196, 19],⟨areaIndex (0,3,9),true,(340169/1000000)⟩⟩, .regular ⟨.polynomial 43,[107, 7, 177],⟨areaIndex (2,5,8),false,(144587/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(144587/250000)⟩, ⟨areaIndex (0,3,9),true,(340169/1000000)⟩, ⟨areaIndex (2,4,5),true,(35307/50000)⟩,
   ⟨areaIndex (2,3,5),true,(28479/40000)⟩, ⟨areaIndex (1,3,5),true,(139737/200000)⟩, ⟨areaIndex (0,4,9),true,(89911/125000)⟩,
   ⟨areaIndex (0,2,4),true,(35307/50000)⟩, ⟨areaIndex (2,8,9),true,(48891/500000)⟩, ⟨areaIndex (2,3,8),true,(58913/250000)⟩,
   ⟨areaIndex (1,3,8),true,(15117/62500)⟩, ⟨areaIndex (4,5,7),false,(275827/500000)⟩, ⟨areaIndex (3,5,7),false,(69719/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[14, 176, 55],⟨areaIndex (4,5,7),true,(11511/40000)⟩⟩, .regular ⟨.polynomial 3,[217, 6, 216, 55, 167],⟨areaIndex (0,1,9),true,(76259/500000)⟩⟩,
   .regular ⟨.polynomial 7,[218, 55, 8, 198, 41],⟨areaIndex (1,2,4),true,(19607/125000)⟩⟩, .regular ⟨.polynomial 8,[36, 190, 199, 6, 150],⟨areaIndex (1,2,3),true,(20933/200000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 191, 200, 7, 165],⟨areaIndex (2,5,9),true,(10927/100000)⟩⟩, .regular ⟨.polynomial 10,[220, 58, 10, 2, 171],⟨areaIndex (1,4,9),true,(203277/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[221, 182, 208, 55, 19],⟨areaIndex (1,4,8),true,(74361/500000)⟩⟩, .regular ⟨.polynomial 14,[209, 30, 12, 183, 20],⟨areaIndex (4,8,9),true,(85521/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 186, 44, 190, 116],⟨areaIndex (4,5,8),true,(51191/500000)⟩⟩, .regular ⟨.polynomial 46,[94, 185, 47, 199, 38],⟨areaIndex (0,7,8),true,(52619/500000)⟩⟩,
   .regular ⟨.polynomial 57,[47, 186, 200, 1, 37],⟨areaIndex (5,7,8),true,(96711/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 64, 16, 207, 165],⟨areaIndex (0,2,9),true,(98911/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(98911/1000000)⟩, ⟨areaIndex (5,7,8),true,(96711/1000000)⟩, ⟨areaIndex (0,7,8),true,(52619/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51191/500000)⟩, ⟨areaIndex (4,8,9),true,(85521/500000)⟩, ⟨areaIndex (1,4,8),true,(74361/500000)⟩,
   ⟨areaIndex (1,4,9),true,(203277/1000000)⟩, ⟨areaIndex (2,5,9),true,(10927/100000)⟩, ⟨areaIndex (1,2,3),true,(20933/200000)⟩,
   ⟨areaIndex (1,2,4),true,(19607/125000)⟩, ⟨areaIndex (0,1,9),true,(76259/500000)⟩, ⟨areaIndex (4,5,7),true,(11511/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[0, 191, 17, 199, 176],⟨areaIndex (2,4,9),true,(96669/1000000)⟩⟩, .regular ⟨.polynomial 19,[189, 11, 203, 18, 6, 211, 41],⟨areaIndex (1,4,7),true,(31043/200000)⟩⟩,
   .regular ⟨.polynomial 49,[57, 47, 204, 17, 23, 198, 14],⟨areaIndex (1,3,7),true,(85529/500000)⟩⟩, .regular ⟨.polynomial 58,[230, 199, 219, 33, 229, 39, 170],⟨areaIndex (0,2,7),true,(27161/250000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 194, 192, 20, 206, 198, 27],⟨areaIndex (1,4,8),true,(78943/500000)⟩⟩, .regular ⟨.polynomial 52,[41, 195, 193, 20, 62, 199, 28],⟨areaIndex (2,4,8),true,(87971/500000)⟩⟩,
   .regular ⟨.polynomial 22,[234, 17, 15, 218, 233, 202, 184],⟨areaIndex (1,5,7),true,(120117/1000000)⟩⟩, .regular ⟨.polynomial 23,[235, 195, 16, 9, 25, 209, 190],⟨areaIndex (2,7,8),true,(108699/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 10, 25, 210, 18, 196, 191],⟨areaIndex (7,8,9),true,(122633/1000000)⟩⟩, .regular ⟨.polynomial 59,[210, 10, 203, 1, 24, 197, 170],⟨areaIndex (3,7,8),true,(49783/500000)⟩⟩,
   .regular ⟨.polynomial 27,[193, 224, 5],⟨areaIndex (0,1,8),false,(584697/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 13, 213],⟨areaIndex (0,1,7),false,(386459/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(386459/1000000)⟩, ⟨areaIndex (0,1,8),false,(584697/1000000)⟩, ⟨areaIndex (3,7,8),true,(49783/500000)⟩,
   ⟨areaIndex (7,8,9),true,(122633/1000000)⟩, ⟨areaIndex (2,7,8),true,(108699/1000000)⟩, ⟨areaIndex (1,5,7),true,(120117/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(87971/500000)⟩, ⟨areaIndex (1,4,8),true,(78943/500000)⟩, ⟨areaIndex (0,2,7),true,(27161/250000)⟩,
   ⟨areaIndex (1,3,7),true,(85529/500000)⟩, ⟨areaIndex (1,4,7),true,(31043/200000)⟩, ⟨areaIndex (2,4,9),true,(96669/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[109, 14, 214],⟨areaIndex (0,1,8),true,(354639/1000000)⟩⟩, .regular ⟨.polynomial 60,[1, 223, 47],⟨areaIndex (0,1,9),false,(408391/500000)⟩⟩,
   .regular ⟨.polynomial 29,[192, 31, 174],⟨areaIndex (0,2,9),false,(468289/1000000)⟩⟩, .regular ⟨.polynomial 54,[229, 17, 203],⟨areaIndex (0,4,7),true,(145619/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 218, 17],⟨areaIndex (1,5,8),true,(77457/250000)⟩⟩, .regular ⟨.polynomial 32,[213, 9, 18],⟨areaIndex (2,5,8),true,(29841/100000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 206, 19],⟨areaIndex (4,5,7),true,(292093/1000000)⟩⟩, .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [43, 61] ⟨areaIndex (1,3,4),false,(34129/62500)⟩,
   .regular ⟨.polynomial 34,[28],⟨areaIndex (1,2,5),true,(20933/200000)⟩⟩, .regular ⟨.polynomial 35,[36],⟨areaIndex (3,4,5),false,(11521/40000)⟩⟩,
   .regular ⟨.polynomial 56,[36],⟨areaIndex (2,3,4),false,(14693/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[206, 21, 7, 120, 207, 3],⟨areaIndex (1,3,7),false,(255499/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(255499/500000)⟩, ⟨areaIndex (2,3,4),false,(14693/50000)⟩, ⟨areaIndex (3,4,5),false,(11521/40000)⟩,
   ⟨areaIndex (1,2,5),true,(20933/200000)⟩, ⟨areaIndex (1,3,4),false,(34129/62500)⟩, ⟨areaIndex (4,5,7),true,(292093/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(29841/100000)⟩, ⟨areaIndex (1,5,8),true,(77457/250000)⟩, ⟨areaIndex (0,4,7),true,(145619/500000)⟩,
   ⟨areaIndex (0,2,9),false,(468289/1000000)⟩, ⟨areaIndex (0,1,9),false,(408391/500000)⟩, ⟨areaIndex (0,1,8),true,(354639/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[207, 22, 8, 121, 207],⟨areaIndex (1,4,7),false,(48493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[208, 20, 239, 12, 35, 200],⟨areaIndex (0,8,9),false,(598899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[209, 21, 240, 13, 209],⟨areaIndex (1,4,8),false,(48493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[210, 22, 241, 14, 253, 194],⟨areaIndex (1,5,8),false,(599309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[17, 230, 30, 125, 210, 60],⟨areaIndex (0,5,7),false,(450501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[18, 231, 31, 126, 47, 38, 23],⟨areaIndex (2,4,7),true,(15583/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[19, 232, 32, 127, 47, 36, 34],⟨areaIndex (4,7,9),true,(132023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[209, 1, 15, 27, 209],⟨areaIndex (0,4,7),false,(104721/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[210, 2, 16, 28, 18, 240, 198],⟨areaIndex (1,7,9),false,(518937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[211, 3, 17, 29, 46, 232, 224],⟨areaIndex (3,7,9),true,(20363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[2, 222, 36, 248, 163, 5],⟨areaIndex (0,5,8),false,(33481/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[210, 4, 245, 19, 263, 44, 243],⟨areaIndex (1,2,7),true,(99747/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(99747/1000000)⟩, ⟨areaIndex (0,5,8),false,(33481/62500)⟩, ⟨areaIndex (3,7,9),true,(20363/125000)⟩,
   ⟨areaIndex (1,7,9),false,(518937/1000000)⟩, ⟨areaIndex (0,4,7),false,(104721/200000)⟩, ⟨areaIndex (4,7,9),true,(132023/500000)⟩,
   ⟨areaIndex (2,4,7),true,(15583/62500)⟩, ⟨areaIndex (0,5,7),false,(450501/1000000)⟩, ⟨areaIndex (1,5,8),false,(599309/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(48493/125000)⟩, ⟨areaIndex (0,8,9),false,(598899/1000000)⟩, ⟨areaIndex (1,4,7),false,(48493/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 37, 238, 29, 218, 1],⟨areaIndex (0,5,7),false,(449899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 38, 239, 30, 45, 52, 57],⟨areaIndex (2,3,7),true,(225159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[10, 39, 240, 31, 246, 45, 57],⟨areaIndex (2,7,9),true,(96483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[159, 229, 21, 59, 53, 233],⟨areaIndex (4,5,8),true,(51501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[201, 21, 236, 10, 218, 256],⟨areaIndex (0,4,7),false,(512947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[202, 22, 237, 11, 18, 19],⟨areaIndex (3,4,7),false,(26121/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[203, 23, 238, 12, 162, 236],⟨areaIndex (3,5,7),false,(54499/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[204, 24, 239, 13, 204],⟨areaIndex (4,5,7),false,(539249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 45, 232, 4, 251, 60, 41],⟨areaIndex (1,3,8),true,(122909/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 46, 233, 5, 246, 60, 7],⟨areaIndex (2,3,8),true,(9647/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 47, 234, 6, 45, 53, 7],⟨areaIndex (2,8,9),true,(98721/1000000)⟩⟩, .regular ⟨.polynomial 36,[39, 235],⟨areaIndex (0,2,4),true,(708549/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(708549/1000000)⟩, ⟨areaIndex (2,8,9),true,(98721/1000000)⟩, ⟨areaIndex (2,3,8),true,(9647/40000)⟩,
   ⟨areaIndex (1,3,8),true,(122909/500000)⟩, ⟨areaIndex (4,5,7),false,(539249/1000000)⟩, ⟨areaIndex (3,5,7),false,(54499/100000)⟩,
   ⟨areaIndex (3,4,7),false,(26121/100000)⟩, ⟨areaIndex (0,4,7),false,(512947/1000000)⟩, ⟨areaIndex (4,5,8),true,(51501/500000)⟩,
   ⟨areaIndex (2,7,9),true,(96483/1000000)⟩, ⟨areaIndex (2,3,7),true,(225159/1000000)⟩, ⟨areaIndex (0,5,7),false,(449899/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 0,[236, 39],⟨areaIndex (0,4,9),true,(722483/1000000)⟩⟩, .regular ⟨.polynomial 37,[251, 39],⟨areaIndex (1,3,5),true,(87427/125000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 40],⟨areaIndex (2,3,5),true,(143023/200000)⟩⟩, .regular ⟨.polynomial 39,[43, 239],⟨areaIndex (2,4,5),true,(708549/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[271, 262, 18],⟨areaIndex (0,3,9),true,(43613/125000)⟩⟩, .regular ⟨.polynomial 43,[173, 7, 243],⟨areaIndex (2,5,8),false,(22913/40000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 242, 55],⟨areaIndex (4,5,7),true,(292713/1000000)⟩⟩, .regular ⟨.polynomial 3,[283, 6, 282, 55, 233],⟨areaIndex (0,1,9),true,(77041/500000)⟩⟩,
   .regular ⟨.polynomial 7,[284, 55, 8, 264, 41],⟨areaIndex (1,2,4),true,(19989/125000)⟩⟩, .regular ⟨.polynomial 8,[36, 256, 265, 6, 216],⟨areaIndex (1,2,3),true,(4209/40000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 257, 266, 7, 231],⟨areaIndex (2,5,9),true,(21971/200000)⟩⟩, .regular ⟨.polynomial 10,[286, 58, 10, 2, 237],⟨areaIndex (1,4,9),true,(207153/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(207153/1000000)⟩, ⟨areaIndex (2,5,9),true,(21971/200000)⟩, ⟨areaIndex (1,2,3),true,(4209/40000)⟩,
   ⟨areaIndex (1,2,4),true,(19989/125000)⟩, ⟨areaIndex (0,1,9),true,(77041/500000)⟩, ⟨areaIndex (4,5,7),true,(292713/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(22913/40000)⟩, ⟨areaIndex (0,3,9),true,(43613/125000)⟩, ⟨areaIndex (2,4,5),true,(708549/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(143023/200000)⟩, ⟨areaIndex (1,3,5),true,(87427/125000)⟩, ⟨areaIndex (0,4,9),true,(722483/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[274, 29, 11, 248, 19],⟨areaIndex (4,8,9),true,(89431/500000)⟩⟩, .regular ⟨.polynomial 15,[9, 251, 43, 255, 181],⟨areaIndex (4,5,8),true,(103249/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[159, 250, 46, 264, 37],⟨areaIndex (0,7,8),true,(10731/100000)⟩⟩, .regular ⟨.polynomial 57,[46, 251, 265, 1, 36],⟨areaIndex (5,7,8),true,(3961/40000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 63, 15, 272, 230],⟨areaIndex (0,2,9),true,(24911/250000)⟩⟩, .regular ⟨.polynomial 17,[0, 256, 16, 264, 241],⟨areaIndex (2,4,9),true,(48567/500000)⟩⟩,
   .regular ⟨.polynomial 19,[254, 10, 268, 17, 61, 276, 40],⟨areaIndex (1,4,7),true,(80317/500000)⟩⟩, .regular ⟨.polynomial 49,[57, 46, 269, 16, 22, 263, 13],⟨areaIndex (1,3,7),true,(174203/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[295, 264, 284, 32, 294, 38, 235],⟨areaIndex (0,2,7),true,(27509/250000)⟩⟩, .regular ⟨.polynomial 51,[2, 259, 257, 19, 271, 263, 26],⟨areaIndex (1,4,8),true,(162633/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[40, 260, 258, 19, 62, 264, 27],⟨areaIndex (2,4,8),true,(91563/500000)⟩⟩, .regular ⟨.polynomial 22,[299, 16, 14, 283, 298, 267, 249],⟨areaIndex (1,5,7),true,(378/3125)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(378/3125)⟩, ⟨areaIndex (2,4,8),true,(91563/500000)⟩, ⟨areaIndex (1,4,8),true,(162633/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(27509/250000)⟩, ⟨areaIndex (1,3,7),true,(174203/1000000)⟩, ⟨areaIndex (1,4,7),true,(80317/500000)⟩,
   ⟨areaIndex (2,4,9),true,(48567/500000)⟩, ⟨areaIndex (0,2,9),true,(24911/250000)⟩, ⟨areaIndex (5,7,8),true,(3961/40000)⟩,
   ⟨areaIndex (0,7,8),true,(10731/100000)⟩, ⟨areaIndex (4,5,8),true,(103249/1000000)⟩, ⟨areaIndex (4,8,9),true,(89431/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[300, 260, 15, 9, 24, 274, 255],⟨areaIndex (2,7,8),true,(27437/250000)⟩⟩, .regular ⟨.polynomial 24,[13, 10, 24, 275, 17, 261, 256],⟨areaIndex (7,8,9),true,(31041/250000)⟩⟩,
   .regular ⟨.polynomial 59,[275, 10, 268, 1, 23, 262, 235],⟨areaIndex (3,7,8),true,(100319/1000000)⟩⟩, .regular ⟨.polynomial 27,[258, 289, 5],⟨areaIndex (0,1,8),false,(11599/20000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 13, 278],⟨areaIndex (0,1,7),false,(9491/25000)⟩⟩, .regular ⟨.polynomial 28,[174, 14, 279],⟨areaIndex (0,1,8),true,(356711/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 288, 45],⟨areaIndex (0,1,9),false,(805577/1000000)⟩⟩, .regular ⟨.polynomial 29,[257, 30, 239],⟨areaIndex (0,2,9),false,(232547/500000)⟩⟩,
   .regular ⟨.polynomial 61,[64, 43, 36],⟨areaIndex (0,4,5),false,(69791/100000)⟩⟩, .regular ⟨.polynomial 54,[295, 18, 269],⟨areaIndex (0,4,7),true,(29331/100000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 284, 18],⟨areaIndex (1,5,8),true,(62597/200000)⟩⟩, .regular ⟨.polynomial 32,[279, 10, 19],⟨areaIndex (2,5,8),true,(301773/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(301773/1000000)⟩, ⟨areaIndex (1,5,8),true,(62597/200000)⟩, ⟨areaIndex (0,4,7),true,(29331/100000)⟩,
   ⟨areaIndex (0,4,5),false,(69791/100000)⟩, ⟨areaIndex (0,2,9),false,(232547/500000)⟩, ⟨areaIndex (0,1,9),false,(805577/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(356711/1000000)⟩, ⟨areaIndex (0,1,7),false,(9491/25000)⟩, ⟨areaIndex (0,1,8),false,(11599/20000)⟩,
   ⟨areaIndex (3,7,8),true,(100319/1000000)⟩, ⟨areaIndex (7,8,9),true,(31041/250000)⟩, ⟨areaIndex (2,7,8),true,(27437/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[22, 272, 20],⟨areaIndex (4,5,7),true,(147637/500000)⟩⟩, .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [43, 61] ⟨areaIndex (1,3,4),false,(130477/250000)⟩,
   .regular ⟨.polynomial 34,[28],⟨areaIndex (1,2,5),true,(4209/40000)⟩⟩, .regular ⟨.polynomial 35,[36],⟨areaIndex (3,4,5),false,(56977/200000)⟩⟩,
   .regular ⟨.polynomial 56,[36],⟨areaIndex (2,3,4),false,(291451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[272, 22, 7, 186, 273, 3],⟨areaIndex (1,3,7),false,(252147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[273, 23, 8, 187, 273],⟨areaIndex (1,4,7),false,(24117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[274, 21, 305, 13, 35, 266],⟨areaIndex (0,8,9),false,(23749/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[275, 22, 306, 14, 275],⟨areaIndex (1,4,8),false,(24117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[276, 23, 307, 15, 319, 260],⟨areaIndex (1,5,8),false,(148443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[18, 296, 31, 191, 276, 59],⟨areaIndex (0,5,7),false,(111683/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[19, 297, 32, 192, 47, 38, 24],⟨areaIndex (2,4,7),true,(254151/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(254151/1000000)⟩, ⟨areaIndex (0,5,7),false,(111683/250000)⟩, ⟨areaIndex (1,5,8),false,(148443/250000)⟩,
   ⟨areaIndex (1,4,8),false,(24117/62500)⟩, ⟨areaIndex (0,8,9),false,(23749/40000)⟩, ⟨areaIndex (1,4,7),false,(24117/62500)⟩,
   ⟨areaIndex (1,3,7),false,(252147/500000)⟩, ⟨areaIndex (2,3,4),false,(291451/1000000)⟩, ⟨areaIndex (3,4,5),false,(56977/200000)⟩,
   ⟨areaIndex (1,2,5),true,(4209/40000)⟩, ⟨areaIndex (1,3,4),false,(130477/250000)⟩, ⟨areaIndex (4,5,7),true,(147637/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[20, 298, 33, 193, 317, 303, 288],⟨areaIndex (3,4,7),true,(2651/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[21, 299, 34, 194, 48, 37, 36],⟨areaIndex (4,7,9),true,(271271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[276, 2, 16, 29, 19, 306, 264],⟨areaIndex (1,7,9),false,(256757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[277, 3, 17, 30, 46, 298, 290],⟨areaIndex (3,7,9),true,(83387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[59, 288, 37, 314, 19, 5],⟨areaIndex (0,5,8),false,(131459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[276, 3, 311, 19, 329, 44, 309],⟨areaIndex (1,2,7),true,(10007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 38, 304, 30, 284, 1],⟨areaIndex (0,5,7),false,(442363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 39, 305, 31, 45, 52, 57],⟨areaIndex (2,3,7),true,(57111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[10, 40, 306, 32, 312, 45, 57],⟨areaIndex (2,7,9),true,(19361/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[225, 295, 21, 59, 53, 299],⟨areaIndex (4,5,8),true,(51797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[267, 21, 302, 10, 284, 322],⟨areaIndex (0,4,7),false,(101523/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[268, 22, 303, 11, 18, 19],⟨areaIndex (3,4,7),false,(258813/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(258813/1000000)⟩, ⟨areaIndex (0,4,7),false,(101523/200000)⟩, ⟨areaIndex (4,5,8),true,(51797/500000)⟩,
   ⟨areaIndex (2,7,9),true,(19361/200000)⟩, ⟨areaIndex (2,3,7),true,(57111/250000)⟩, ⟨areaIndex (0,5,7),false,(442363/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(10007/100000)⟩, ⟨areaIndex (0,5,8),false,(131459/250000)⟩, ⟨areaIndex (3,7,9),true,(83387/500000)⟩,
   ⟨areaIndex (1,7,9),false,(256757/500000)⟩, ⟨areaIndex (4,7,9),true,(271271/1000000)⟩, ⟨areaIndex (3,4,7),true,(2651/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[269, 23, 304, 12, 228, 302],⟨areaIndex (3,5,7),false,(540027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[270, 24, 305, 13, 270],⟨areaIndex (4,5,7),false,(267213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 46, 298, 4, 317, 60, 42],⟨areaIndex (1,3,8),true,(3867/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 47, 299, 5, 312, 60, 7],⟨areaIndex (2,3,8),true,(48717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 48, 300, 6, 46, 53, 7],⟨areaIndex (2,8,9),true,(1549/15625)⟩⟩, .regular ⟨.polynomial 36,[40, 301],⟨areaIndex (0,2,4),true,(354799/500000)⟩⟩,
   .regular ⟨.polynomial 0,[302, 40],⟨areaIndex (0,4,9),true,(362007/500000)⟩⟩, .regular ⟨.polynomial 37,[317, 40],⟨areaIndex (1,3,5),true,(700169/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 41],⟨areaIndex (2,3,5),true,(716917/1000000)⟩⟩, .regular ⟨.polynomial 39,[44, 305],⟨areaIndex (2,4,5),true,(354799/500000)⟩⟩,
   .regular ⟨.polynomial 42,[337, 328, 18],⟨areaIndex (0,3,9),true,(176387/500000)⟩⟩, .regular ⟨.polynomial 43,[239, 7, 309],⟨areaIndex (2,5,8),false,(114083/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(114083/200000)⟩, ⟨areaIndex (0,3,9),true,(176387/500000)⟩, ⟨areaIndex (2,4,5),true,(354799/500000)⟩,
   ⟨areaIndex (2,3,5),true,(716917/1000000)⟩, ⟨areaIndex (1,3,5),true,(700169/1000000)⟩, ⟨areaIndex (0,4,9),true,(362007/500000)⟩,
   ⟨areaIndex (0,2,4),true,(354799/500000)⟩, ⟨areaIndex (2,8,9),true,(1549/15625)⟩, ⟨areaIndex (2,3,8),true,(48717/200000)⟩,
   ⟨areaIndex (1,3,8),true,(3867/15625)⟩, ⟨areaIndex (4,5,7),false,(267213/500000)⟩, ⟨areaIndex (3,5,7),false,(540027/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[14, 308, 56],⟨areaIndex (4,5,7),true,(295619/1000000)⟩⟩, .regular ⟨.polynomial 3,[349, 6, 348, 56, 299],⟨areaIndex (0,1,9),true,(7741/50000)⟩⟩,
   .regular ⟨.polynomial 7,[350, 56, 8, 330, 42],⟨areaIndex (1,2,4),true,(161313/1000000)⟩⟩, .regular ⟨.polynomial 8,[36, 322, 331, 6, 282],⟨areaIndex (1,2,3),true,(13191/125000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 323, 332, 7, 297],⟨areaIndex (2,5,9),true,(110171/1000000)⟩⟩, .regular ⟨.polynomial 10,[352, 59, 10, 2, 303],⟨areaIndex (1,4,9),true,(52237/250000)⟩⟩,
   .regular ⟨.polynomial 14,[340, 28, 11, 314, 19],⟨areaIndex (4,8,9),true,(36469/200000)⟩⟩, .regular ⟨.polynomial 15,[9, 317, 43, 321, 247],⟨areaIndex (4,5,8),true,(103701/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[225, 316, 46, 330, 37],⟨areaIndex (0,7,8),true,(54193/500000)⟩⟩, .regular ⟨.polynomial 57,[46, 317, 331, 1, 36],⟨areaIndex (5,7,8),true,(50213/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 64, 15, 338, 296],⟨areaIndex (0,2,9),true,(99991/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 322, 16, 330, 307],⟨areaIndex (2,4,9),true,(19471/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(19471/200000)⟩, ⟨areaIndex (0,2,9),true,(99991/1000000)⟩, ⟨areaIndex (5,7,8),true,(50213/500000)⟩,
   ⟨areaIndex (0,7,8),true,(54193/500000)⟩, ⟨areaIndex (4,5,8),true,(103701/1000000)⟩, ⟨areaIndex (4,8,9),true,(36469/200000)⟩,
   ⟨areaIndex (1,4,9),true,(52237/250000)⟩, ⟨areaIndex (2,5,9),true,(110171/1000000)⟩, ⟨areaIndex (1,2,3),true,(13191/125000)⟩,
   ⟨areaIndex (1,2,4),true,(161313/1000000)⟩, ⟨areaIndex (0,1,9),true,(7741/50000)⟩, ⟨areaIndex (4,5,7),true,(295619/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[320, 10, 334, 17, 62, 342, 40],⟨areaIndex (1,4,7),true,(163133/1000000)⟩⟩, .regular ⟨.polynomial 49,[58, 46, 335, 16, 22, 329, 13],⟨areaIndex (1,3,7),true,(175741/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[361, 330, 350, 32, 360, 38, 301],⟨areaIndex (0,2,7),true,(110579/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 325, 323, 19, 337, 329, 26],⟨areaIndex (1,4,8),true,(10293/62500)⟩⟩,
   .regular ⟨.polynomial 52,[40, 326, 324, 19, 63, 330, 27],⟨areaIndex (2,4,8),true,(186131/1000000)⟩⟩, .regular ⟨.polynomial 62,[20, 325, 327, 41, 53, 40, 27],⟨areaIndex (2,3,8),true,(24383/100000)⟩⟩,
   .regular ⟨.polynomial 22,[366, 17, 15, 350, 365, 334, 316],⟨areaIndex (1,5,7),true,(24283/200000)⟩⟩, .regular ⟨.polynomial 23,[367, 327, 16, 10, 25, 341, 322],⟨areaIndex (2,7,8),true,(110253/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 11, 25, 342, 18, 328, 323],⟨areaIndex (7,8,9),true,(124917/1000000)⟩⟩, .regular ⟨.polynomial 59,[342, 11, 335, 1, 24, 329, 302],⟨areaIndex (3,7,8),true,(403/4000)⟩⟩,
   .regular ⟨.polynomial 27,[325, 356, 6],⟨areaIndex (0,1,8),false,(115579/200000)⟩⟩, .regular ⟨.polynomial 28,[0, 14, 345],⟨areaIndex (0,1,7),false,(376509/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(376509/1000000)⟩, ⟨areaIndex (0,1,8),false,(115579/200000)⟩, ⟨areaIndex (3,7,8),true,(403/4000)⟩,
   ⟨areaIndex (7,8,9),true,(124917/1000000)⟩, ⟨areaIndex (2,7,8),true,(110253/1000000)⟩, ⟨areaIndex (1,5,7),true,(24283/200000)⟩,
   ⟨areaIndex (2,3,8),true,(24383/100000)⟩, ⟨areaIndex (2,4,8),true,(186131/1000000)⟩, ⟨areaIndex (1,4,8),true,(10293/62500)⟩,
   ⟨areaIndex (0,2,7),true,(110579/1000000)⟩, ⟨areaIndex (1,3,7),true,(175741/1000000)⟩, ⟨areaIndex (1,4,7),true,(163133/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[241, 15, 346],⟨areaIndex (0,1,8),true,(357787/1000000)⟩⟩, .regular ⟨.polynomial 60,[1, 355, 46],⟨areaIndex (0,1,9),false,(797023/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[324, 31, 306],⟨areaIndex (0,2,9),false,(463563/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 18, 7],⟨areaIndex (0,2,8),true,(164609/500000)⟩⟩,
   .regular ⟨.polynomial 61,[66, 45, 38],⟨areaIndex (0,4,5),false,(683479/1000000)⟩⟩, .regular ⟨.polynomial 54,[363, 20, 337],⟨areaIndex (0,4,7),true,(147193/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 352, 20],⟨areaIndex (1,5,8),true,(314841/1000000)⟩⟩, .regular ⟨.polynomial 32,[347, 11, 21],⟨areaIndex (2,5,8),true,(303679/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 340, 22],⟨areaIndex (4,5,7),true,(297127/1000000)⟩⟩, .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [45, 63] ⟨areaIndex (1,3,4),false,(127609/250000)⟩,
   .regular ⟨.polynomial 34,[30],⟨areaIndex (1,2,5),true,(13191/125000)⟩⟩, .regular ⟨.polynomial 35,[38],⟨areaIndex (3,4,5),false,(283083/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(283083/1000000)⟩, ⟨areaIndex (1,2,5),true,(13191/125000)⟩, ⟨areaIndex (1,3,4),false,(127609/250000)⟩,
   ⟨areaIndex (4,5,7),true,(297127/1000000)⟩, ⟨areaIndex (2,5,8),true,(303679/1000000)⟩, ⟨areaIndex (1,5,8),true,(314841/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(147193/500000)⟩, ⟨areaIndex (0,4,5),false,(683479/1000000)⟩, ⟨areaIndex (0,2,8),true,(164609/500000)⟩,
   ⟨areaIndex (0,2,9),false,(463563/1000000)⟩, ⟨areaIndex (0,1,9),false,(797023/1000000)⟩, ⟨areaIndex (0,1,8),true,(357787/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 56,[38],⟨areaIndex (2,3,4),false,(145201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[340, 24, 7, 254, 342, 329],⟨areaIndex (1,2,7),false,(478647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[341, 25, 8, 255, 342, 4],⟨areaIndex (1,3,7),false,(501013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[342, 26, 9, 256, 342],⟨areaIndex (1,4,7),false,(96199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[343, 24, 374, 15, 343],⟨areaIndex (1,4,8),false,(96199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[344, 25, 375, 16, 387, 328],⟨areaIndex (1,5,8),false,(36961/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[19, 364, 33, 259, 344, 61],⟨areaIndex (0,5,7),false,(439961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[20, 365, 34, 260, 49, 40, 26],⟨areaIndex (2,4,7),true,(32033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[21, 366, 35, 261, 385, 371, 356],⟨areaIndex (3,4,7),true,(132789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[22, 367, 36, 262, 50, 39, 38],⟨areaIndex (4,7,9),true,(34313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[344, 2, 16, 31, 20, 374, 332],⟨areaIndex (1,7,9),false,(101973/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[345, 3, 17, 32, 20, 327],⟨areaIndex (2,7,9),false,(144501/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(144501/500000)⟩, ⟨areaIndex (1,7,9),false,(101973/200000)⟩, ⟨areaIndex (4,7,9),true,(34313/125000)⟩,
   ⟨areaIndex (3,4,7),true,(132789/1000000)⟩, ⟨areaIndex (2,4,7),true,(32033/125000)⟩, ⟨areaIndex (0,5,7),false,(439961/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(36961/62500)⟩, ⟨areaIndex (1,4,8),false,(96199/250000)⟩, ⟨areaIndex (1,4,7),false,(96199/250000)⟩,
   ⟨areaIndex (1,3,7),false,(501013/1000000)⟩, ⟨areaIndex (1,2,7),false,(478647/1000000)⟩, ⟨areaIndex (2,3,4),false,(145201/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[346, 4, 18, 33, 49, 367, 359],⟨areaIndex (3,7,9),true,(168513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[347, 32, 383, 21, 38, 344],⟨areaIndex (0,8,9),false,(295457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[63, 358, 41, 384, 21, 7],⟨areaIndex (0,5,8),false,(102729/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[346, 5, 381, 21, 399, 48, 379],⟨areaIndex (1,2,7),true,(50109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[347, 6, 382, 22, 350, 40],⟨areaIndex (2,4,7),false,(92199/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[11, 43, 375, 34, 355, 2],⟨areaIndex (0,5,7),false,(218191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 44, 376, 35, 50, 57, 36],⟨areaIndex (2,3,7),true,(230069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[13, 45, 377, 36, 383, 50, 62],⟨areaIndex (2,7,9),true,(303/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[296, 366, 24, 38, 58, 370],⟨areaIndex (4,5,8),true,(103897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[338, 24, 373, 13, 355, 393],⟨areaIndex (0,4,7),false,(1579/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[339, 25, 374, 14, 21, 22],⟨areaIndex (3,4,7),false,(6441/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[340, 26, 375, 15, 299, 373],⟨areaIndex (3,5,7),false,(268927/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(268927/500000)⟩, ⟨areaIndex (3,4,7),false,(6441/25000)⟩, ⟨areaIndex (0,4,7),false,(1579/3125)⟩,
   ⟨areaIndex (4,5,8),true,(103897/1000000)⟩, ⟨areaIndex (2,7,9),true,(303/3125)⟩, ⟨areaIndex (2,3,7),true,(230069/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(218191/500000)⟩, ⟨areaIndex (2,4,7),false,(92199/200000)⟩, ⟨areaIndex (1,2,7),true,(50109/500000)⟩,
   ⟨areaIndex (0,5,8),false,(102729/200000)⟩, ⟨areaIndex (0,8,9),false,(295457/500000)⟩, ⟨areaIndex (3,7,9),true,(168513/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[341, 27, 376, 16, 341],⟨areaIndex (4,5,7),false,(532313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 51, 369, 4, 388, 65, 47],⟨areaIndex (1,3,8),true,(248341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 52, 370, 5, 383, 65, 7],⟨areaIndex (2,3,8),true,(30597/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 53, 371, 6, 51, 58, 7],⟨areaIndex (2,8,9),true,(49671/500000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 372],⟨areaIndex (0,2,4),true,(710103/1000000)⟩⟩, .regular ⟨.polynomial 0,[373, 44],⟨areaIndex (0,4,9),true,(724767/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[388, 44],⟨areaIndex (1,3,5),true,(3503/5000)⟩⟩, .regular ⟨.polynomial 38,[47, 45],⟨areaIndex (2,3,5),true,(717853/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[48, 376],⟨areaIndex (2,4,5),true,(710103/1000000)⟩⟩, .regular ⟨.polynomial 42,[408, 399, 20],⟨areaIndex (0,3,9),true,(354513/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[310, 7, 380],⟨areaIndex (2,5,8),false,(71153/125000)⟩⟩, .regular ⟨.polynomial 44,[14, 379, 61],⟨areaIndex (4,5,7),true,(297323/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(297323/1000000)⟩, ⟨areaIndex (2,5,8),false,(71153/125000)⟩, ⟨areaIndex (0,3,9),true,(354513/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(710103/1000000)⟩, ⟨areaIndex (2,3,5),true,(717853/1000000)⟩, ⟨areaIndex (1,3,5),true,(3503/5000)⟩,
   ⟨areaIndex (0,4,9),true,(724767/1000000)⟩, ⟨areaIndex (0,2,4),true,(710103/1000000)⟩, ⟨areaIndex (2,8,9),true,(49671/500000)⟩,
   ⟨areaIndex (2,3,8),true,(30597/125000)⟩, ⟨areaIndex (1,3,8),true,(248341/1000000)⟩, ⟨areaIndex (4,5,7),false,(532313/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 3,[420, 6, 419, 61, 370],⟨areaIndex (0,1,9),true,(155173/1000000)⟩⟩, .regular ⟨.polynomial 7,[421, 61, 8, 401, 46],⟨areaIndex (1,2,4),true,(20249/125000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 393, 402, 6, 367],⟨areaIndex (2,5,9),true,(110337/1000000)⟩⟩, .regular ⟨.polynomial 64,[23, 394, 403, 20, 27],⟨areaIndex (1,2,3),true,(21257/200000)⟩⟩,
   .regular ⟨.polynomial 10,[423, 64, 10, 2, 374],⟨areaIndex (1,4,9),true,(104909/500000)⟩⟩, .regular ⟨.polynomial 14,[411, 31, 11, 385, 19],⟨areaIndex (4,8,9),true,(91961/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 388, 46, 392, 318],⟨areaIndex (4,5,8),true,(25987/250000)⟩⟩, .regular ⟨.polynomial 46,[296, 387, 49, 401, 39],⟨areaIndex (0,7,8),true,(108949/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[49, 388, 402, 1, 39],⟨areaIndex (5,7,8),true,(20243/200000)⟩⟩, .regular ⟨.polynomial 16,[8, 69, 15, 409, 367],⟨areaIndex (0,2,9),true,(100159/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 393, 16, 401, 378],⟨areaIndex (2,4,9),true,(12183/125000)⟩⟩, .regular ⟨.polynomial 19,[391, 10, 405, 17, 67, 413, 33],⟨areaIndex (1,4,7),true,(164407/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(164407/1000000)⟩, ⟨areaIndex (2,4,9),true,(12183/125000)⟩, ⟨areaIndex (0,2,9),true,(100159/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(20243/200000)⟩, ⟨areaIndex (0,7,8),true,(108949/1000000)⟩, ⟨areaIndex (4,5,8),true,(25987/250000)⟩,
   ⟨areaIndex (4,8,9),true,(91961/500000)⟩, ⟨areaIndex (1,4,9),true,(104909/500000)⟩, ⟨areaIndex (1,2,3),true,(21257/200000)⟩,
   ⟨areaIndex (2,5,9),true,(110337/1000000)⟩, ⟨areaIndex (1,2,4),true,(20249/125000)⟩, ⟨areaIndex (0,1,9),true,(155173/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[62, 49, 406, 16, 22, 400, 13],⟨areaIndex (1,3,7),true,(35307/200000)⟩⟩, .regular ⟨.polynomial 58,[432, 401, 421, 33, 431, 41, 372],⟨areaIndex (0,2,7),true,(55409/500000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 396, 394, 19, 408, 400, 26],⟨areaIndex (1,4,8),true,(10353/62500)⟩⟩, .regular ⟨.polynomial 52,[43, 397, 395, 19, 67, 401, 27],⟨areaIndex (2,4,8),true,(187497/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 396, 398, 44, 56, 43, 27],⟨areaIndex (2,3,8),true,(245941/1000000)⟩⟩, .regular ⟨.polynomial 22,[437, 17, 15, 421, 436, 405, 387],⟨areaIndex (1,5,7),true,(60833/500000)⟩⟩,
   .regular ⟨.polynomial 23,[438, 398, 16, 10, 25, 412, 393],⟨areaIndex (2,7,8),true,(55253/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 11, 25, 413, 18, 399, 394],⟨areaIndex (7,8,9),true,(62647/500000)⟩⟩,
   .regular ⟨.polynomial 59,[413, 11, 406, 1, 24, 400, 373],⟨areaIndex (3,7,8),true,(50491/500000)⟩⟩, .regular ⟨.polynomial 27,[396, 427, 6],⟨areaIndex (0,1,8),false,(115387/200000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 14, 416],⟨areaIndex (0,1,7),false,(187493/500000)⟩⟩, .regular ⟨.polynomial 28,[312, 15, 417],⟨areaIndex (0,1,8),true,(7167/20000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(7167/20000)⟩, ⟨areaIndex (0,1,7),false,(187493/500000)⟩, ⟨areaIndex (0,1,8),false,(115387/200000)⟩,
   ⟨areaIndex (3,7,8),true,(50491/500000)⟩, ⟨areaIndex (7,8,9),true,(62647/500000)⟩, ⟨areaIndex (2,7,8),true,(55253/500000)⟩,
   ⟨areaIndex (1,5,7),true,(60833/500000)⟩, ⟨areaIndex (2,3,8),true,(245941/1000000)⟩, ⟨areaIndex (2,4,8),true,(187497/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(10353/62500)⟩, ⟨areaIndex (0,2,7),true,(55409/500000)⟩, ⟨areaIndex (1,3,7),true,(35307/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 60,[1, 426, 49],⟨areaIndex (0,1,9),false,(791851/1000000)⟩⟩, .regular ⟨.polynomial 29,[395, 31, 377],⟨areaIndex (0,2,9),false,(46281/100000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 18, 7],⟨areaIndex (0,2,8),true,(330273/1000000)⟩⟩, .regular ⟨.polynomial 61,[69, 45, 38],⟨areaIndex (0,4,5),false,(674309/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[434, 20, 408],⟨areaIndex (0,4,7),true,(294949/1000000)⟩⟩, .regular ⟨.polynomial 65,[63, 17, 48],⟨areaIndex (1,2,4),false,(155047/200000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 424, 21],⟨areaIndex (1,5,8),true,(315881/1000000)⟩⟩, .regular ⟨.polynomial 66,[343, 14, 413],⟨areaIndex (2,5,8),false,(568059/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[420, 13, 23],⟨areaIndex (2,5,8),true,(304721/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 413, 24],⟨areaIndex (4,5,7),true,(298163/1000000)⟩⟩,
   .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [47, 67] ⟨areaIndex (1,3,4),false,(15779/31250)⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (1,2,5),true,(21257/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21257/200000)⟩, ⟨areaIndex (1,3,4),false,(15779/31250)⟩, ⟨areaIndex (4,5,7),true,(298163/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(304721/1000000)⟩, ⟨areaIndex (2,5,8),false,(568059/1000000)⟩, ⟨areaIndex (1,5,8),true,(315881/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(155047/200000)⟩, ⟨areaIndex (0,4,7),true,(294949/1000000)⟩, ⟨areaIndex (0,4,5),false,(674309/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(330273/1000000)⟩, ⟨areaIndex (0,2,9),false,(46281/100000)⟩, ⟨areaIndex (0,1,9),false,(791851/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[40],⟨areaIndex (3,4,5),false,(282147/1000000)⟩⟩, .regular ⟨.polynomial 56,[40],⟨areaIndex (2,3,4),false,(289897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[413, 26, 9, 327, 415, 8],⟨areaIndex (1,2,7),false,(477647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[414, 27, 10, 328, 415, 4],⟨areaIndex (1,3,7),false,(124847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[415, 28, 11, 329, 415],⟨areaIndex (1,4,7),false,(384233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[416, 26, 447, 17, 416],⟨areaIndex (1,4,8),false,(384233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[417, 27, 448, 18, 460, 401],⟨areaIndex (1,5,8),false,(36891/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[21, 437, 35, 332, 417, 64],⟨areaIndex (0,5,7),false,(54247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[22, 438, 36, 333, 51, 42, 28],⟨areaIndex (2,4,7),true,(257259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[23, 439, 37, 334, 458, 444, 429],⟨areaIndex (3,4,7),true,(66453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[24, 440, 38, 335, 52, 41, 40],⟨areaIndex (4,7,9),true,(137997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[417, 2, 18, 33, 22, 447, 405],⟨areaIndex (1,7,9),false,(25387/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(25387/50000)⟩, ⟨areaIndex (4,7,9),true,(137997/500000)⟩, ⟨areaIndex (3,4,7),true,(66453/500000)⟩,
   ⟨areaIndex (2,4,7),true,(257259/1000000)⟩, ⟨areaIndex (0,5,7),false,(54247/125000)⟩, ⟨areaIndex (1,5,8),false,(36891/62500)⟩,
   ⟨areaIndex (1,4,8),false,(384233/1000000)⟩, ⟨areaIndex (1,4,7),false,(384233/1000000)⟩, ⟨areaIndex (1,3,7),false,(124847/250000)⟩,
   ⟨areaIndex (1,2,7),false,(477647/1000000)⟩, ⟨areaIndex (2,3,4),false,(289897/1000000)⟩, ⟨areaIndex (3,4,5),false,(282147/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[418, 3, 19, 34, 22, 400],⟨areaIndex (2,7,9),false,(288257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[419, 4, 20, 35, 51, 440, 432],⟨areaIndex (3,7,9),true,(169313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[420, 34, 456, 23, 40, 417],⟨areaIndex (0,8,9),false,(589533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[65, 431, 43, 457, 23, 7],⟨areaIndex (0,5,8),false,(126491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[419, 5, 454, 23, 472, 50, 452],⟨areaIndex (1,2,7),true,(10029/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[420, 6, 455, 24, 423, 42],⟨areaIndex (2,4,7),false,(115083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 45, 448, 36, 50, 58, 37],⟨areaIndex (2,3,7),true,(231429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 46, 449, 37, 455, 52, 63],⟨areaIndex (2,7,9),true,(48519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[368, 438, 23, 39, 59, 442],⟨areaIndex (4,5,8),true,(20811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[410, 23, 445, 12, 427, 465],⟨areaIndex (0,4,7),false,(25209/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[411, 24, 446, 13, 20, 21],⟨areaIndex (3,4,7),false,(128527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[412, 25, 447, 14, 371, 445],⟨areaIndex (3,5,7),false,(53683/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(53683/100000)⟩, ⟨areaIndex (3,4,7),false,(128527/500000)⟩, ⟨areaIndex (0,4,7),false,(25209/50000)⟩,
   ⟨areaIndex (4,5,8),true,(20811/200000)⟩, ⟨areaIndex (2,7,9),true,(48519/500000)⟩, ⟨areaIndex (2,3,7),true,(231429/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(115083/250000)⟩, ⟨areaIndex (1,2,7),true,(10029/100000)⟩, ⟨areaIndex (0,5,8),false,(126491/250000)⟩,
   ⟨areaIndex (0,8,9),false,(589533/1000000)⟩, ⟨areaIndex (3,7,9),true,(169313/1000000)⟩, ⟨areaIndex (2,7,9),false,(288257/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[413, 26, 448, 15, 413],⟨areaIndex (4,5,7),false,(265659/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 52, 441, 4, 460, 66, 48],⟨areaIndex (1,3,8),true,(124387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[1, 53, 442, 5, 51, 59, 6],⟨areaIndex (2,8,9),true,(49723/500000)⟩⟩, .regular ⟨.polynomial 36,[44, 443],⟨areaIndex (0,2,4),true,(177589/250000)⟩⟩,
   .regular ⟨.polynomial 0,[444, 44],⟨areaIndex (0,4,9),true,(90643/125000)⟩⟩, .regular ⟨.polynomial 37,[459, 44],⟨areaIndex (1,3,5),true,(21901/31250)⟩⟩,
   .regular ⟨.polynomial 38,[47, 45],⟨areaIndex (2,3,5),true,(359169/500000)⟩⟩, .regular ⟨.polynomial 39,[48, 447],⟨areaIndex (2,4,5),true,(177589/250000)⟩⟩,
   .regular ⟨.polynomial 42,[479, 470, 18],⟨areaIndex (0,3,9),true,(355313/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 449, 60],⟨areaIndex (4,5,7),true,(29827/100000)⟩⟩,
   .regular ⟨.polynomial 3,[490, 5, 489, 60, 440],⟨areaIndex (0,1,9),true,(31069/200000)⟩⟩, .regular ⟨.polynomial 7,[491, 60, 7, 471, 45],⟨areaIndex (1,2,4),true,(20291/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(20291/125000)⟩, ⟨areaIndex (0,1,9),true,(31069/200000)⟩, ⟨areaIndex (4,5,7),true,(29827/100000)⟩,
   ⟨areaIndex (0,3,9),true,(355313/1000000)⟩, ⟨areaIndex (2,4,5),true,(177589/250000)⟩, ⟨areaIndex (2,3,5),true,(359169/500000)⟩,
   ⟨areaIndex (1,3,5),true,(21901/31250)⟩, ⟨areaIndex (0,4,9),true,(90643/125000)⟩, ⟨areaIndex (0,2,4),true,(177589/250000)⟩,
   ⟨areaIndex (2,8,9),true,(49723/500000)⟩, ⟨areaIndex (1,3,8),true,(124387/500000)⟩, ⟨areaIndex (4,5,7),false,(265659/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 8,[36, 463, 472, 5, 437],⟨areaIndex (2,5,9),true,(13813/125000)⟩⟩, .regular ⟨.polynomial 64,[20, 464, 473, 18, 24],⟨areaIndex (1,2,3),true,(53511/500000)⟩⟩,
   .regular ⟨.polynomial 10,[493, 63, 9, 2, 444],⟨areaIndex (1,4,9),true,(210249/1000000)⟩⟩, .regular ⟨.polynomial 14,[481, 28, 10, 455, 17],⟨areaIndex (4,8,9),true,(184667/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 458, 43, 462, 388],⟨areaIndex (4,5,8),true,(104081/1000000)⟩⟩, .regular ⟨.polynomial 46,[366, 457, 48, 471, 36],⟨areaIndex (0,7,8),true,(21849/200000)⟩⟩,
   .regular ⟨.polynomial 57,[47, 458, 472, 1, 36],⟨areaIndex (5,7,8),true,(101647/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 68, 14, 479, 437],⟨areaIndex (0,2,9),true,(50121/500000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 463, 15, 471, 448],⟨areaIndex (2,4,9),true,(97519/1000000)⟩⟩, .regular ⟨.polynomial 19,[461, 10, 475, 16, 66, 483, 30],⟨areaIndex (1,4,7),true,(16503/100000)⟩⟩,
   .regular ⟨.polynomial 49,[61, 46, 476, 15, 20, 470, 50],⟨areaIndex (1,3,7),true,(7089/40000)⟩⟩, .regular ⟨.polynomial 58,[502, 471, 491, 30, 501, 38, 442],⟨areaIndex (0,2,7),true,(11093/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(11093/100000)⟩, ⟨areaIndex (1,3,7),true,(7089/40000)⟩, ⟨areaIndex (1,4,7),true,(16503/100000)⟩,
   ⟨areaIndex (2,4,9),true,(97519/1000000)⟩, ⟨areaIndex (0,2,9),true,(50121/500000)⟩, ⟨areaIndex (5,7,8),true,(101647/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(21849/200000)⟩, ⟨areaIndex (4,5,8),true,(104081/1000000)⟩, ⟨areaIndex (4,8,9),true,(184667/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(210249/1000000)⟩, ⟨areaIndex (1,2,3),true,(53511/500000)⟩, ⟨areaIndex (2,5,9),true,(13813/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 51,[2, 466, 464, 18, 478, 470, 24],⟨areaIndex (1,4,8),true,(5191/31250)⟩⟩, .regular ⟨.polynomial 52,[40, 467, 465, 18, 66, 471, 25],⟨areaIndex (2,4,8),true,(37631/200000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 466, 468, 41, 53, 40, 25],⟨areaIndex (2,3,8),true,(246989/1000000)⟩⟩, .regular ⟨.polynomial 22,[507, 17, 15, 491, 506, 475, 457],⟨areaIndex (1,5,7),true,(121801/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[508, 468, 16, 10, 24, 482, 463],⟨areaIndex (2,7,8),true,(27659/250000)⟩⟩, .regular ⟨.polynomial 24,[14, 11, 24, 483, 18, 469, 464],⟨areaIndex (7,8,9),true,(62743/500000)⟩⟩,
   .regular ⟨.polynomial 59,[483, 11, 476, 1, 23, 470, 443],⟨areaIndex (3,7,8),true,(20221/200000)⟩⟩, .regular ⟨.polynomial 27,[466, 497, 6],⟨areaIndex (0,1,8),false,(576471/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 14, 486],⟨areaIndex (0,1,7),false,(187113/500000)⟩⟩, .regular ⟨.polynomial 28,[382, 15, 487],⟨areaIndex (0,1,8),true,(179323/500000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 496, 46],⟨areaIndex (0,1,9),false,(394483/500000)⟩⟩, .regular ⟨.polynomial 29,[465, 30, 447],⟨areaIndex (0,2,9),false,(462433/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,9),false,(462433/1000000)⟩, ⟨areaIndex (0,1,9),false,(394483/500000)⟩, ⟨areaIndex (0,1,8),true,(179323/500000)⟩,
   ⟨areaIndex (0,1,7),false,(187113/500000)⟩, ⟨areaIndex (0,1,8),false,(576471/1000000)⟩, ⟨areaIndex (3,7,8),true,(20221/200000)⟩,
   ⟨areaIndex (7,8,9),true,(62743/500000)⟩, ⟨areaIndex (2,7,8),true,(27659/250000)⟩, ⟨areaIndex (1,5,7),true,(121801/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(246989/1000000)⟩, ⟨areaIndex (2,4,8),true,(37631/200000)⟩, ⟨areaIndex (1,4,8),true,(5191/31250)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 63,[12, 18, 7],⟨areaIndex (0,2,8),true,(330811/1000000)⟩⟩, .regular ⟨.polynomial 61,[68, 53, 36],⟨areaIndex (0,4,5),false,(134069/200000)⟩⟩,
   .regular ⟨.polynomial 54,[504, 20, 478],⟨areaIndex (0,4,7),true,(59049/200000)⟩⟩, .regular ⟨.polynomial 65,[60, 17, 45],⟨areaIndex (1,2,4),false,(772949/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 494, 21],⟨areaIndex (1,5,8),true,(9889/31250)⟩⟩, .regular ⟨.polynomial 66,[413, 14, 483],⟨areaIndex (2,5,8),false,(567011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[490, 13, 23],⟨areaIndex (2,5,8),true,(305283/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 483, 24],⟨areaIndex (4,5,7),true,(37341/125000)⟩⟩,
   .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [45, 64] ⟨areaIndex (1,3,4),false,(62777/125000)⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (1,2,5),true,(53511/500000)⟩⟩,
   .regular ⟨.polynomial 35,[39],⟨areaIndex (3,4,5),false,(140831/500000)⟩⟩, .regular ⟨.polynomial 56,[39],⟨areaIndex (2,3,4),false,(72411/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(72411/250000)⟩, ⟨areaIndex (3,4,5),false,(140831/500000)⟩, ⟨areaIndex (1,2,5),true,(53511/500000)⟩,
   ⟨areaIndex (1,3,4),false,(62777/125000)⟩, ⟨areaIndex (4,5,7),true,(37341/125000)⟩, ⟨areaIndex (2,5,8),true,(305283/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(567011/1000000)⟩, ⟨areaIndex (1,5,8),true,(9889/31250)⟩, ⟨areaIndex (1,2,4),false,(772949/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(59049/200000)⟩, ⟨areaIndex (0,4,5),false,(134069/200000)⟩, ⟨areaIndex (0,2,8),true,(330811/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[483, 26, 9, 397, 485, 8],⟨areaIndex (1,2,7),false,(238127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[484, 27, 10, 398, 485, 4],⟨areaIndex (1,3,7),false,(498569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[485, 28, 11, 399, 485],⟨areaIndex (1,4,7),false,(383937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[486, 26, 517, 17, 486],⟨areaIndex (1,4,8),false,(383937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[487, 27, 518, 18, 530, 471],⟨areaIndex (1,5,8),false,(117943/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[21, 507, 35, 402, 487, 61],⟨areaIndex (0,5,7),false,(431823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[22, 508, 36, 403, 50, 42, 28],⟨areaIndex (2,4,7),true,(128873/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[23, 509, 37, 404, 528, 514, 499],⟨areaIndex (3,4,7),true,(26593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[24, 510, 38, 405, 51, 41, 40],⟨areaIndex (4,7,9),true,(69177/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[487, 2, 18, 33, 22, 517, 475],⟨areaIndex (1,7,9),false,(506571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[488, 3, 19, 34, 22, 470],⟨areaIndex (2,7,9),false,(143939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[489, 4, 20, 35, 50, 510, 502],⟨areaIndex (3,7,9),true,(42423/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(42423/250000)⟩, ⟨areaIndex (2,7,9),false,(143939/500000)⟩, ⟨areaIndex (1,7,9),false,(506571/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(69177/250000)⟩, ⟨areaIndex (3,4,7),true,(26593/200000)⟩, ⟨areaIndex (2,4,7),true,(128873/500000)⟩,
   ⟨areaIndex (0,5,7),false,(431823/1000000)⟩, ⟨areaIndex (1,5,8),false,(117943/200000)⟩, ⟨areaIndex (1,4,8),false,(383937/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(383937/1000000)⟩, ⟨areaIndex (1,3,7),false,(498569/1000000)⟩, ⟨areaIndex (1,2,7),false,(238127/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[490, 34, 526, 23, 40, 487],⟨areaIndex (0,8,9),false,(588867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[63, 501, 43, 527, 23, 7],⟨areaIndex (0,5,8),false,(251349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[489, 5, 524, 23, 542, 50, 522],⟨areaIndex (1,2,7),true,(4013/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[490, 6, 525, 24, 493, 42],⟨areaIndex (2,4,7),false,(28749/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 45, 518, 36, 50, 57, 37],⟨areaIndex (2,3,7),true,(232337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 46, 519, 37, 525, 52, 62],⟨areaIndex (2,7,9),true,(97091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[438, 508, 23, 39, 58, 512],⟨areaIndex (4,5,8),true,(104139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[480, 23, 515, 12, 497, 535],⟨areaIndex (0,4,7),false,(503641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[481, 24, 516, 13, 20, 21],⟨areaIndex (3,4,7),false,(51351/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[482, 25, 517, 14, 441, 515],⟨areaIndex (3,5,7),false,(536329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[483, 26, 518, 15, 483],⟨areaIndex (4,5,7),false,(530831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 52, 511, 4, 530, 65, 48],⟨areaIndex (1,3,8),true,(249049/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(249049/1000000)⟩, ⟨areaIndex (4,5,7),false,(530831/1000000)⟩, ⟨areaIndex (3,5,7),false,(536329/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(51351/200000)⟩, ⟨areaIndex (0,4,7),false,(503641/1000000)⟩, ⟨areaIndex (4,5,8),true,(104139/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(97091/1000000)⟩, ⟨areaIndex (2,3,7),true,(232337/1000000)⟩, ⟨areaIndex (2,4,7),false,(28749/62500)⟩,
   ⟨areaIndex (1,2,7),true,(4013/40000)⟩, ⟨areaIndex (0,5,8),false,(251349/500000)⟩, ⟨areaIndex (0,8,9),false,(588867/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[1, 53, 512, 5, 51, 59, 6],⟨areaIndex (2,8,9),true,(49761/500000)⟩⟩, .regular ⟨.polynomial 36,[44, 513],⟨areaIndex (0,2,4),true,(355243/500000)⟩⟩,
   .regular ⟨.polynomial 0,[514, 44],⟨areaIndex (0,4,9),true,(90667/125000)⟩⟩, .regular ⟨.polynomial 37,[529, 44],⟨areaIndex (1,3,5),true,(140191/200000)⟩⟩,
   .regular ⟨.polynomial 38,[47, 45],⟨areaIndex (2,3,5),true,(718591/1000000)⟩⟩, .regular ⟨.polynomial 39,[48, 517],⟨areaIndex (2,4,5),true,(355243/500000)⟩⟩,
   .regular ⟨.polynomial 42,[549, 540, 18],⟨areaIndex (0,3,9),true,(88923/250000)⟩⟩, .regular ⟨.polynomial 44,[12, 519, 60],⟨areaIndex (4,5,7),true,(149393/500000)⟩⟩,
   .regular ⟨.polynomial 3,[560, 5, 559, 60, 510],⟨areaIndex (0,1,9),true,(15543/100000)⟩⟩, .regular ⟨.polynomial 7,[561, 60, 7, 541, 45],⟨areaIndex (1,2,4),true,(81249/500000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 533, 542, 5, 507],⟨areaIndex (2,5,9),true,(27659/250000)⟩⟩, .regular ⟨.polynomial 64,[20, 534, 543, 18, 24],⟨areaIndex (1,2,3),true,(107467/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(107467/1000000)⟩, ⟨areaIndex (2,5,9),true,(27659/250000)⟩, ⟨areaIndex (1,2,4),true,(81249/500000)⟩,
   ⟨areaIndex (0,1,9),true,(15543/100000)⟩, ⟨areaIndex (4,5,7),true,(149393/500000)⟩, ⟨areaIndex (0,3,9),true,(88923/250000)⟩,
   ⟨areaIndex (2,4,5),true,(355243/500000)⟩, ⟨areaIndex (2,3,5),true,(718591/1000000)⟩, ⟨areaIndex (1,3,5),true,(140191/200000)⟩,
   ⟨areaIndex (0,4,9),true,(90667/125000)⟩, ⟨areaIndex (0,2,4),true,(355243/500000)⟩, ⟨areaIndex (2,8,9),true,(49761/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 10,[563, 63, 9, 2, 514],⟨areaIndex (1,4,9),true,(52617/250000)⟩⟩, .regular ⟨.polynomial 14,[551, 28, 10, 525, 17],⟨areaIndex (4,8,9),true,(23129/125000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 528, 43, 532, 458],⟨areaIndex (4,5,8),true,(13019/125000)⟩⟩, .regular ⟨.polynomial 46,[436, 527, 48, 541, 36],⟨areaIndex (0,7,8),true,(547/5000)⟩⟩,
   .regular ⟨.polynomial 57,[47, 528, 542, 1, 36],⟨areaIndex (5,7,8),true,(2547/25000)⟩⟩, .regular ⟨.polynomial 16,[8, 68, 14, 549, 507],⟨areaIndex (0,2,9),true,(25071/250000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 533, 15, 541, 518],⟨areaIndex (2,4,9),true,(48773/500000)⟩⟩, .regular ⟨.polynomial 19,[531, 10, 545, 16, 66, 553, 30],⟨areaIndex (1,4,7),true,(165333/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[61, 46, 546, 15, 20, 540, 50],⟨areaIndex (1,3,7),true,(177793/1000000)⟩⟩, .regular ⟨.polynomial 58,[572, 541, 561, 30, 571, 38, 512],⟨areaIndex (0,2,7),true,(22197/200000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 536, 534, 18, 548, 540, 24],⟨areaIndex (1,4,8),true,(166341/1000000)⟩⟩, .regular ⟨.polynomial 52,[40, 537, 535, 18, 66, 541, 25],⟨areaIndex (2,4,8),true,(94241/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(94241/500000)⟩, ⟨areaIndex (1,4,8),true,(166341/1000000)⟩, ⟨areaIndex (0,2,7),true,(22197/200000)⟩,
   ⟨areaIndex (1,3,7),true,(177793/1000000)⟩, ⟨areaIndex (1,4,7),true,(165333/1000000)⟩, ⟨areaIndex (2,4,9),true,(48773/500000)⟩,
   ⟨areaIndex (0,2,9),true,(25071/250000)⟩, ⟨areaIndex (5,7,8),true,(2547/25000)⟩, ⟨areaIndex (0,7,8),true,(547/5000)⟩,
   ⟨areaIndex (4,5,8),true,(13019/125000)⟩, ⟨areaIndex (4,8,9),true,(23129/125000)⟩, ⟨areaIndex (1,4,9),true,(52617/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 62,[19, 536, 538, 41, 53, 40, 25],⟨areaIndex (2,3,8),true,(1547/6250)⟩⟩, .regular ⟨.polynomial 22,[577, 17, 15, 561, 576, 545, 527],⟨areaIndex (1,5,7),true,(60937/500000)⟩⟩,
   .regular ⟨.polynomial 23,[578, 538, 16, 10, 24, 552, 533],⟨areaIndex (2,7,8),true,(55351/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 11, 24, 553, 18, 539, 534],⟨areaIndex (7,8,9),true,(7849/62500)⟩⟩,
   .regular ⟨.polynomial 59,[553, 11, 546, 1, 23, 540, 513],⟨areaIndex (3,7,8),true,(10117/100000)⟩⟩, .regular ⟨.polynomial 27,[536, 567, 6],⟨areaIndex (0,1,8),false,(288121/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 14, 556],⟨areaIndex (0,1,7),false,(186921/500000)⟩⟩, .regular ⟨.polynomial 28,[452, 15, 557],⟨areaIndex (0,1,8),true,(358801/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 566, 46],⟨areaIndex (0,1,9),false,(787413/1000000)⟩⟩, .regular ⟨.polynomial 29,[535, 30, 517],⟨areaIndex (0,2,9),false,(462241/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 18, 7],⟨areaIndex (0,2,8),true,(331087/1000000)⟩⟩, .regular ⟨.polynomial 61,[68, 53, 36],⟨areaIndex (0,4,5),false,(667409/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(667409/1000000)⟩, ⟨areaIndex (0,2,8),true,(331087/1000000)⟩, ⟨areaIndex (0,2,9),false,(462241/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(787413/1000000)⟩, ⟨areaIndex (0,1,8),true,(358801/1000000)⟩, ⟨areaIndex (0,1,7),false,(186921/500000)⟩,
   ⟨areaIndex (0,1,8),false,(288121/500000)⟩, ⟨areaIndex (3,7,8),true,(10117/100000)⟩, ⟨areaIndex (7,8,9),true,(7849/62500)⟩,
   ⟨areaIndex (2,7,8),true,(55351/500000)⟩, ⟨areaIndex (1,5,7),true,(60937/500000)⟩, ⟨areaIndex (2,3,8),true,(1547/6250)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 54,[574, 20, 548],⟨areaIndex (0,4,7),true,(1477/5000)⟩⟩, .regular ⟨.polynomial 65,[60, 17, 45],⟨areaIndex (1,2,4),false,(154181/200000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 564, 21],⟨areaIndex (1,5,8),true,(158377/500000)⟩⟩, .regular ⟨.polynomial 66,[483, 14, 553],⟨areaIndex (2,5,8),false,(7081/12500)⟩⟩,
   .regular ⟨.polynomial 32,[560, 13, 23],⟨areaIndex (2,5,8),true,(152791/500000)⟩⟩, .regular ⟨.polynomial 33,[26, 553, 24],⟨areaIndex (4,5,7),true,(37379/125000)⟩⟩,
   .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [45, 64] ⟨areaIndex (1,3,4),false,(500849/1000000)⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (1,2,5),true,(107467/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[39],⟨areaIndex (3,4,5),false,(281409/1000000)⟩⟩, .regular ⟨.polynomial 56,[39],⟨areaIndex (2,3,4),false,(144757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[553, 26, 9, 467, 555, 8],⟨areaIndex (1,2,7),false,(475151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[554, 27, 10, 468, 555, 4],⟨areaIndex (1,3,7),false,(9963/20000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(9963/20000)⟩, ⟨areaIndex (1,2,7),false,(475151/1000000)⟩, ⟨areaIndex (2,3,4),false,(144757/500000)⟩,
   ⟨areaIndex (3,4,5),false,(281409/1000000)⟩, ⟨areaIndex (1,2,5),true,(107467/1000000)⟩, ⟨areaIndex (1,3,4),false,(500849/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(37379/125000)⟩, ⟨areaIndex (2,5,8),true,(152791/500000)⟩, ⟨areaIndex (2,5,8),false,(7081/12500)⟩,
   ⟨areaIndex (1,5,8),true,(158377/500000)⟩, ⟨areaIndex (1,2,4),false,(154181/200000)⟩, ⟨areaIndex (0,4,7),true,(1477/5000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[555, 28, 11, 469, 555],⟨areaIndex (1,4,7),false,(191891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[556, 26, 587, 17, 556],⟨areaIndex (1,4,8),false,(191891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[557, 27, 588, 18, 600, 541],⟨areaIndex (1,5,8),false,(73681/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[21, 577, 35, 472, 557, 61],⟨areaIndex (0,5,7),false,(215451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[22, 578, 36, 473, 50, 42, 28],⟨areaIndex (2,4,7),true,(25799/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[23, 579, 37, 474, 598, 584, 569],⟨areaIndex (3,4,7),true,(26599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[24, 580, 38, 475, 51, 41, 40],⟨areaIndex (4,7,9),true,(13853/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[557, 2, 18, 33, 22, 587, 545],⟨areaIndex (1,7,9),false,(101189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[558, 3, 19, 34, 22, 540],⟨areaIndex (2,7,9),false,(287683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[559, 4, 20, 35, 50, 580, 572],⟨areaIndex (3,7,9),true,(1359/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[560, 34, 596, 23, 40, 557],⟨areaIndex (0,8,9),false,(73567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[63, 571, 43, 597, 23, 7],⟨areaIndex (0,5,8),false,(500497/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(500497/1000000)⟩, ⟨areaIndex (0,8,9),false,(73567/125000)⟩, ⟨areaIndex (3,7,9),true,(1359/8000)⟩,
   ⟨areaIndex (2,7,9),false,(287683/1000000)⟩, ⟨areaIndex (1,7,9),false,(101189/200000)⟩, ⟨areaIndex (4,7,9),true,(13853/50000)⟩,
   ⟨areaIndex (3,4,7),true,(26599/200000)⟩, ⟨areaIndex (2,4,7),true,(25799/100000)⟩, ⟨areaIndex (0,5,7),false,(215451/500000)⟩,
   ⟨areaIndex (1,5,8),false,(73681/125000)⟩, ⟨areaIndex (1,4,8),false,(191891/500000)⟩, ⟨areaIndex (1,4,7),false,(191891/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[559, 5, 594, 23, 612, 50, 592],⟨areaIndex (1,2,7),true,(100343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[560, 6, 595, 24, 563, 42],⟨areaIndex (2,4,7),false,(459803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 45, 588, 36, 50, 57, 37],⟨areaIndex (2,3,7),true,(58211/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 46, 589, 37, 595, 52, 62],⟨areaIndex (2,7,9),true,(97131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[508, 578, 23, 39, 508],⟨areaIndex (2,3,8),false,(254209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[509, 579, 24, 40, 59, 583],⟨areaIndex (4,5,8),true,(104183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[551, 24, 586, 13, 568, 606],⟨areaIndex (0,4,7),false,(503371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[552, 25, 587, 14, 21, 22],⟨areaIndex (3,4,7),false,(256601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[553, 26, 588, 15, 512, 586],⟨areaIndex (3,5,7),false,(268039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[554, 27, 589, 16, 554],⟨areaIndex (4,5,7),false,(530587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 53, 582, 4, 601, 66, 49],⟨areaIndex (1,3,8),true,(15577/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[1, 54, 583, 5, 52, 60, 7],⟨areaIndex (2,8,9),true,(99577/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(99577/1000000)⟩, ⟨areaIndex (1,3,8),true,(15577/62500)⟩, ⟨areaIndex (4,5,7),false,(530587/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(268039/500000)⟩, ⟨areaIndex (3,4,7),false,(256601/1000000)⟩, ⟨areaIndex (0,4,7),false,(503371/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(104183/1000000)⟩, ⟨areaIndex (2,3,8),false,(254209/500000)⟩, ⟨areaIndex (2,7,9),true,(97131/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(58211/250000)⟩, ⟨areaIndex (2,4,7),false,(459803/1000000)⟩, ⟨areaIndex (1,2,7),true,(100343/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 36,[45, 584],⟨areaIndex (0,2,4),true,(88819/125000)⟩⟩, .regular ⟨.polynomial 0,[585, 45],⟨areaIndex (0,4,9),true,(362717/500000)⟩⟩,
   .regular ⟨.polynomial 37,[600, 45],⟨areaIndex (1,3,5),true,(35051/50000)⟩⟩, .regular ⟨.polynomial 38,[48, 46],⟨areaIndex (2,3,5),true,(359361/500000)⟩⟩,
   .regular ⟨.polynomial 39,[49, 588],⟨areaIndex (2,4,5),true,(88819/125000)⟩⟩, .regular ⟨.polynomial 42,[620, 611, 19],⟨areaIndex (0,3,9),true,(2847/8000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 590, 61],⟨areaIndex (4,5,7),true,(299063/1000000)⟩⟩, .regular ⟨.polynomial 3,[631, 5, 630, 61, 581],⟨areaIndex (0,1,9),true,(77737/500000)⟩⟩,
   .regular ⟨.polynomial 7,[632, 61, 7, 612, 46],⟨areaIndex (1,2,4),true,(20323/125000)⟩⟩, .regular ⟨.polynomial 8,[37, 604, 613, 5, 578],⟨areaIndex (2,5,9),true,(55357/500000)⟩⟩,
   .regular ⟨.polynomial 64,[21, 605, 614, 19, 25],⟨areaIndex (1,2,3),true,(10771/100000)⟩⟩, .regular ⟨.polynomial 10,[634, 64, 9, 2, 585],⟨areaIndex (1,4,9),true,(105289/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(105289/500000)⟩, ⟨areaIndex (1,2,3),true,(10771/100000)⟩, ⟨areaIndex (2,5,9),true,(55357/500000)⟩,
   ⟨areaIndex (1,2,4),true,(20323/125000)⟩, ⟨areaIndex (0,1,9),true,(77737/500000)⟩, ⟨areaIndex (4,5,7),true,(299063/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(2847/8000)⟩, ⟨areaIndex (2,4,5),true,(88819/125000)⟩, ⟨areaIndex (2,3,5),true,(359361/500000)⟩,
   ⟨areaIndex (1,3,5),true,(35051/50000)⟩, ⟨areaIndex (0,4,9),true,(362717/500000)⟩, ⟨areaIndex (0,2,4),true,(88819/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 14,[622, 29, 10, 596, 17],⟨areaIndex (4,8,9),true,(37043/200000)⟩⟩, .regular ⟨.polynomial 15,[8, 599, 44, 603, 529],⟨areaIndex (4,5,8),true,(10419/100000)⟩⟩,
   .regular ⟨.polynomial 46,[507, 598, 49, 612, 37],⟨areaIndex (0,7,8),true,(54741/500000)⟩⟩, .regular ⟨.polynomial 67,[52, 601, 629, 46, 22],⟨areaIndex (0,5,8),true,(116459/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[49, 600, 614, 2, 38],⟨areaIndex (5,7,8),true,(20401/200000)⟩⟩, .regular ⟨.polynomial 16,[9, 70, 15, 621, 579],⟨areaIndex (0,2,9),true,(50153/500000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 605, 16, 613, 590],⟨areaIndex (2,4,9),true,(2439/25000)⟩⟩, .regular ⟨.polynomial 19,[603, 11, 617, 17, 68, 625, 32],⟨areaIndex (1,4,7),true,(33097/200000)⟩⟩,
   .regular ⟨.polynomial 49,[63, 48, 618, 16, 21, 612, 52],⟨areaIndex (1,3,7),true,(178103/1000000)⟩⟩, .regular ⟨.polynomial 58,[644, 613, 633, 32, 643, 40, 584],⟨areaIndex (0,2,7),true,(111013/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 608, 606, 19, 620, 612, 25],⟨areaIndex (1,4,8),true,(166457/1000000)⟩⟩, .regular ⟨.polynomial 52,[42, 609, 607, 19, 68, 613, 26],⟨areaIndex (2,4,8),true,(94323/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(94323/500000)⟩, ⟨areaIndex (1,4,8),true,(166457/1000000)⟩, ⟨areaIndex (0,2,7),true,(111013/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(178103/1000000)⟩, ⟨areaIndex (1,4,7),true,(33097/200000)⟩, ⟨areaIndex (2,4,9),true,(2439/25000)⟩,
   ⟨areaIndex (0,2,9),true,(50153/500000)⟩, ⟨areaIndex (5,7,8),true,(20401/200000)⟩, ⟨areaIndex (0,5,8),true,(116459/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(54741/500000)⟩, ⟨areaIndex (4,5,8),true,(10419/100000)⟩, ⟨areaIndex (4,8,9),true,(37043/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 62,[20, 608, 610, 43, 55, 42, 26],⟨areaIndex (2,3,8),true,(247791/1000000)⟩⟩, .regular ⟨.polynomial 22,[649, 18, 16, 633, 648, 617, 599],⟨areaIndex (1,5,7),true,(15239/125000)⟩⟩,
   .regular ⟨.polynomial 23,[650, 610, 17, 11, 25, 624, 605],⟨areaIndex (2,7,8),true,(110737/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 12, 25, 625, 19, 611, 606],⟨areaIndex (7,8,9),true,(25127/200000)⟩⟩,
   .regular ⟨.polynomial 59,[625, 11, 618, 1, 24, 612, 585],⟨areaIndex (3,7,8),true,(25301/250000)⟩⟩, .regular ⟨.polynomial 27,[608, 639, 6],⟨areaIndex (0,1,8),false,(288063/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 15, 628],⟨areaIndex (0,1,7),false,(93411/250000)⟩⟩, .regular ⟨.polynomial 28,[524, 16, 629],⟨areaIndex (0,1,8),true,(358883/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 638, 48],⟨areaIndex (0,1,9),false,(786589/1000000)⟩⟩, .regular ⟨.polynomial 29,[607, 31, 589],⟨areaIndex (0,2,9),false,(462143/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 19, 7],⟨areaIndex (0,2,8),true,(10351/31250)⟩⟩, .regular ⟨.polynomial 68,[649, 19, 621],⟨areaIndex (0,3,5),true,(302459/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(302459/1000000)⟩, ⟨areaIndex (0,2,8),true,(10351/31250)⟩, ⟨areaIndex (0,2,9),false,(462143/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(786589/1000000)⟩, ⟨areaIndex (0,1,8),true,(358883/1000000)⟩, ⟨areaIndex (0,1,7),false,(93411/250000)⟩,
   ⟨areaIndex (0,1,8),false,(288063/500000)⟩, ⟨areaIndex (3,7,8),true,(25301/250000)⟩, ⟨areaIndex (7,8,9),true,(25127/200000)⟩,
   ⟨areaIndex (2,7,8),true,(110737/1000000)⟩, ⟨areaIndex (1,5,7),true,(15239/125000)⟩, ⟨areaIndex (2,3,8),true,(247791/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 61,[71, 56, 38],⟨areaIndex (0,4,5),false,(666089/1000000)⟩⟩, .regular ⟨.polynomial 54,[647, 22, 621],⟨areaIndex (0,4,7),true,(147741/500000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 609, 644],⟨areaIndex (4,7,9),false,(98331/200000)⟩⟩, .regular ⟨.polynomial 30,[24, 645, 11],⟨areaIndex (0,8,9),true,(328117/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[65, 20, 50],⟨areaIndex (1,2,4),false,(769469/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 639, 24],⟨areaIndex (1,5,8),true,(316917/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[558, 17, 628],⟨areaIndex (2,5,8),false,(566209/1000000)⟩⟩, .regular ⟨.polynomial 32,[635, 16, 26],⟨areaIndex (2,5,8),true,(152871/500000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 628, 27],⟨areaIndex (4,5,7),true,(59839/200000)⟩⟩, .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [49, 69] ⟨areaIndex (1,3,4),false,(500149/1000000)⟩,
   .regular ⟨.polynomial 34,[35],⟨areaIndex (1,2,5),true,(10771/100000)⟩⟩, .regular ⟨.polynomial 35,[43],⟨areaIndex (3,4,5),false,(140639/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(140639/500000)⟩, ⟨areaIndex (1,2,5),true,(10771/100000)⟩, ⟨areaIndex (1,3,4),false,(500149/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(59839/200000)⟩, ⟨areaIndex (2,5,8),true,(152871/500000)⟩, ⟨areaIndex (2,5,8),false,(566209/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(316917/1000000)⟩, ⟨areaIndex (1,2,4),false,(769469/1000000)⟩, ⟨areaIndex (0,8,9),true,(328117/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(98331/200000)⟩, ⟨areaIndex (0,4,7),true,(147741/500000)⟩, ⟨areaIndex (0,4,5),false,(666089/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 56,[43],⟨areaIndex (2,3,4),false,(36181/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[628, 29, 11, 542, 630, 8],⟨areaIndex (1,2,7),false,(47441/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[629, 30, 12, 543, 630, 4],⟨areaIndex (1,3,7),false,(124483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[630, 31, 13, 544, 630],⟨areaIndex (1,4,7),false,(3837/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[631, 29, 662, 20, 676, 626],⟨areaIndex (0,2,8),false,(37343/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[632, 30, 663, 21, 632],⟨areaIndex (1,4,8),false,(3837/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[633, 31, 664, 22, 676, 617],⟨areaIndex (1,5,8),false,(9208/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[25, 653, 40, 548, 633, 67],⟨areaIndex (0,5,7),false,(430287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[26, 654, 41, 549, 678, 1],⟨areaIndex (1,5,7),false,(22949/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[27, 655, 42, 550, 56, 48, 33],⟨areaIndex (2,4,7),true,(258113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[28, 656, 43, 551, 675, 661, 646],⟨areaIndex (3,4,7),true,(133011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[29, 657, 44, 552, 57, 47, 46],⟨areaIndex (4,7,9),true,(138619/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(138619/500000)⟩, ⟨areaIndex (3,4,7),true,(133011/1000000)⟩, ⟨areaIndex (2,4,7),true,(258113/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(22949/62500)⟩, ⟨areaIndex (0,5,7),false,(430287/1000000)⟩, ⟨areaIndex (1,5,8),false,(9208/15625)⟩,
   ⟨areaIndex (1,4,8),false,(3837/10000)⟩, ⟨areaIndex (0,2,8),false,(37343/62500)⟩, ⟨areaIndex (1,4,7),false,(3837/10000)⟩,
   ⟨areaIndex (1,3,7),false,(124483/250000)⟩, ⟨areaIndex (1,2,7),false,(47441/100000)⟩, ⟨areaIndex (2,3,4),false,(36181/125000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[634, 2, 22, 38, 634],⟨areaIndex (0,2,7),false,(163991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[635, 3, 23, 39, 28, 665, 623],⟨areaIndex (1,7,9),false,(252807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[636, 4, 24, 40, 28, 618],⟨areaIndex (2,7,9),false,(287583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[637, 5, 25, 41, 57, 658, 650],⟨areaIndex (3,7,9),true,(33993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[638, 40, 674, 29, 46, 635],⟨areaIndex (0,8,9),false,(58837/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[70, 649, 50, 675, 28, 9],⟨areaIndex (0,5,8),false,(499461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[637, 6, 672, 28, 690, 57, 670],⟨areaIndex (1,2,7),true,(1568/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[638, 7, 673, 29, 641, 48],⟨areaIndex (2,4,7),false,(459707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 51, 666, 42, 57, 64, 43],⟨areaIndex (2,3,7),true,(233113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[14, 52, 667, 43, 673, 59, 69],⟨areaIndex (2,7,9),true,(24289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[586, 656, 26, 45, 586],⟨areaIndex (2,3,8),false,(254129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[587, 657, 27, 46, 66, 661],⟨areaIndex (4,5,8),true,(52103/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52103/500000)⟩, ⟨areaIndex (2,3,8),false,(254129/500000)⟩, ⟨areaIndex (2,7,9),true,(24289/250000)⟩,
   ⟨areaIndex (2,3,7),true,(233113/1000000)⟩, ⟨areaIndex (2,4,7),false,(459707/1000000)⟩, ⟨areaIndex (1,2,7),true,(1568/15625)⟩,
   ⟨areaIndex (0,5,8),false,(499461/1000000)⟩, ⟨areaIndex (0,8,9),false,(58837/100000)⟩, ⟨areaIndex (3,7,9),true,(33993/200000)⟩,
   ⟨areaIndex (2,7,9),false,(287583/1000000)⟩, ⟨areaIndex (1,7,9),false,(252807/500000)⟩, ⟨areaIndex (0,2,7),false,(163991/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[629, 27, 664, 14, 646, 684],⟨areaIndex (0,4,7),false,(100647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[630, 28, 665, 15, 24, 25],⟨areaIndex (3,4,7),false,(128261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[631, 29, 666, 16, 590, 664],⟨areaIndex (3,5,7),false,(535951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[632, 30, 667, 17, 632],⟨areaIndex (4,5,7),false,(16577/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 59, 660, 4, 679, 73, 55],⟨areaIndex (1,3,8),true,(24933/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[1, 60, 661, 5, 58, 67, 7],⟨areaIndex (2,8,9),true,(9961/100000)⟩⟩,
   .regular ⟨.polynomial 36,[51, 662],⟨areaIndex (0,2,4),true,(710587/1000000)⟩⟩, .regular ⟨.polynomial 0,[663, 51],⟨areaIndex (0,4,9),true,(145097/200000)⟩⟩,
   .regular ⟨.polynomial 37,[678, 51],⟨areaIndex (1,3,5),true,(350527/500000)⟩⟩, .regular ⟨.polynomial 38,[54, 52],⟨areaIndex (2,3,5),true,(718791/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[55, 666],⟨areaIndex (2,4,5),true,(710587/1000000)⟩⟩, .regular ⟨.polynomial 42,[698, 689, 19],⟨areaIndex (0,3,9),true,(71193/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(71193/200000)⟩, ⟨areaIndex (2,4,5),true,(710587/1000000)⟩, ⟨areaIndex (2,3,5),true,(718791/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(350527/500000)⟩, ⟨areaIndex (0,4,9),true,(145097/200000)⟩, ⟨areaIndex (0,2,4),true,(710587/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(9961/100000)⟩, ⟨areaIndex (1,3,8),true,(24933/100000)⟩, ⟨areaIndex (4,5,7),false,(16577/31250)⟩,
   ⟨areaIndex (3,5,7),false,(535951/1000000)⟩, ⟨areaIndex (3,4,7),false,(128261/500000)⟩, ⟨areaIndex (0,4,7),false,(100647/200000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 44,[12, 668, 67],⟨areaIndex (4,5,7),true,(299211/1000000)⟩⟩, .regular ⟨.polynomial 3,[709, 5, 708, 67, 659],⟨areaIndex (0,1,9),true,(19437/125000)⟩⟩,
   .regular ⟨.polynomial 70,[708, 6, 0, 698, 665],⟨areaIndex (0,5,9),true,(24513/250000)⟩⟩, .regular ⟨.polynomial 7,[711, 68, 8, 691, 53],⟨areaIndex (1,2,4),true,(40657/250000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 683, 692, 6, 657],⟨areaIndex (2,5,9),true,(22151/200000)⟩⟩, .regular ⟨.polynomial 64,[22, 684, 693, 20, 26],⟨areaIndex (1,2,3),true,(107837/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 677, 685, 680, 41],⟨areaIndex (3,5,9),true,(260829/1000000)⟩⟩, .regular ⟨.polynomial 10,[714, 72, 11, 3, 665],⟨areaIndex (1,4,9),true,(105317/500000)⟩⟩,
   .regular ⟨.polynomial 72,[666, 44, 55, 43, 9],⟨areaIndex (0,3,4),false,(124057/200000)⟩⟩, .regular ⟨.polynomial 73,[13, 10, 56, 649, 667],⟨areaIndex (4,5,9),true,(353567/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[704, 34, 14, 678, 21],⟨areaIndex (4,8,9),true,(185307/1000000)⟩⟩, .regular ⟨.polynomial 45,[717, 13, 59, 48, 660],⟨areaIndex (0,2,5),true,(25103/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(25103/250000)⟩, ⟨areaIndex (4,8,9),true,(185307/1000000)⟩, ⟨areaIndex (4,5,9),true,(353567/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(124057/200000)⟩, ⟨areaIndex (1,4,9),true,(105317/500000)⟩, ⟨areaIndex (3,5,9),true,(260829/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(107837/1000000)⟩, ⟨areaIndex (2,5,9),true,(22151/200000)⟩, ⟨areaIndex (1,2,4),true,(40657/250000)⟩,
   ⟨areaIndex (0,5,9),true,(24513/250000)⟩, ⟨areaIndex (0,1,9),true,(19437/125000)⟩, ⟨areaIndex (4,5,7),true,(299211/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 15,[13, 682, 52, 686, 612],⟨areaIndex (4,5,8),true,(10421/100000)⟩⟩, .regular ⟨.polynomial 46,[590, 681, 59, 695, 45],⟨areaIndex (0,7,8),true,(4381/40000)⟩⟩,
   .regular ⟨.polynomial 67,[63, 684, 712, 54, 27],⟨areaIndex (0,5,8),true,(14569/125000)⟩⟩, .regular ⟨.polynomial 57,[57, 683, 697, 2, 45],⟨areaIndex (5,7,8),true,(102071/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[14, 695, 16, 704, 66],⟨areaIndex (1,3,9),true,(25731/250000)⟩⟩, .regular ⟨.polynomial 16,[15, 82, 21, 705, 663],⟨areaIndex (0,2,9),true,(100317/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 689, 22, 697, 674],⟨areaIndex (2,4,9),true,(3049/31250)⟩⟩, .regular ⟨.polynomial 75,[56, 23, 14, 726, 707, 715, 677],⟨areaIndex (1,5,9),true,(92819/500000)⟩⟩,
   .regular ⟨.polynomial 76,[55, 38, 56, 51, 22, 714, 21],⟨areaIndex (0,3,8),false,(86471/250000)⟩⟩, .regular ⟨.polynomial 19,[689, 19, 703, 25, 82, 711, 40],⟨areaIndex (1,4,7),true,(82781/500000)⟩⟩,
   .regular ⟨.polynomial 77,[38, 76, 27, 704, 84, 83, 68],⟨areaIndex (1,2,8),false,(610141/1000000)⟩⟩, .regular ⟨.polynomial 78,[68, 77, 713, 84, 27, 705, 69],⟨areaIndex (1,8,9),false,(169473/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(169473/250000)⟩, ⟨areaIndex (1,2,8),false,(610141/1000000)⟩, ⟨areaIndex (1,4,7),true,(82781/500000)⟩,
   ⟨areaIndex (0,3,8),false,(86471/250000)⟩, ⟨areaIndex (1,5,9),true,(92819/500000)⟩, ⟨areaIndex (2,4,9),true,(3049/31250)⟩,
   ⟨areaIndex (0,2,9),true,(100317/1000000)⟩, ⟨areaIndex (1,3,9),true,(25731/250000)⟩, ⟨areaIndex (5,7,8),true,(102071/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(14569/125000)⟩, ⟨areaIndex (0,7,8),true,(4381/40000)⟩, ⟨areaIndex (4,5,8),true,(10421/100000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 49,[79, 61, 706, 26, 31, 700, 65],⟨areaIndex (1,3,7),true,(89133/500000)⟩⟩, .regular ⟨.polynomial 58,[732, 701, 721, 42, 731, 51, 672],⟨areaIndex (0,2,7),true,(111027/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 696, 694, 29, 708, 700, 35],⟨areaIndex (1,4,8),true,(33303/200000)⟩⟩, .regular ⟨.polynomial 52,[53, 697, 695, 29, 84, 701, 36],⟨areaIndex (2,4,8),true,(188731/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[30, 696, 698, 54, 68, 53, 36],⟨areaIndex (2,3,8),true,(61983/250000)⟩⟩, .regular ⟨.polynomial 22,[737, 28, 25, 721, 736, 705, 687],⟨areaIndex (1,5,7),true,(30483/250000)⟩⟩,
   .regular ⟨.polynomial 23,[738, 698, 26, 16, 35, 712, 693],⟨areaIndex (2,7,8),true,(22151/200000)⟩⟩, .regular ⟨.polynomial 24,[23, 17, 35, 713, 29, 699, 694],⟨areaIndex (7,8,9),true,(125661/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[713, 16, 706, 1, 34, 700, 673],⟨areaIndex (3,7,8),true,(50611/500000)⟩⟩, .regular ⟨.polynomial 79,[741, 57, 29, 723, 740, 47, 691],⟨areaIndex (1,7,9),true,(61443/500000)⟩⟩,
   .regular ⟨.polynomial 80,[742, 23, 30, 78, 741, 40, 692],⟨areaIndex (1,8,9),true,(158493/1000000)⟩⟩, .regular ⟨.polynomial 81,[612, 734, 10],⟨areaIndex (0,1,3),true,(427667/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(427667/1000000)⟩, ⟨areaIndex (1,8,9),true,(158493/1000000)⟩, ⟨areaIndex (1,7,9),true,(61443/500000)⟩,
   ⟨areaIndex (3,7,8),true,(50611/500000)⟩, ⟨areaIndex (7,8,9),true,(125661/1000000)⟩, ⟨areaIndex (2,7,8),true,(22151/200000)⟩,
   ⟨areaIndex (1,5,7),true,(30483/250000)⟩, ⟨areaIndex (2,3,8),true,(61983/250000)⟩, ⟨areaIndex (2,4,8),true,(188731/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(33303/200000)⟩, ⟨areaIndex (0,2,7),true,(111027/1000000)⟩, ⟨areaIndex (1,3,7),true,(89133/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 27,[699, 730, 9],⟨areaIndex (0,1,8),false,(144017/250000)⟩⟩, .regular ⟨.polynomial 28,[0, 23, 719],⟨areaIndex (0,1,7),false,(373543/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[615, 24, 720],⟨areaIndex (0,1,8),true,(179463/500000)⟩⟩, .regular ⟨.polynomial 60,[1, 729, 61],⟨areaIndex (0,1,9),false,(786157/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[698, 741, 75],⟨areaIndex (0,2,3),false,(35681/40000)⟩⟩, .regular ⟨.polynomial 83,[15, 740, 56],⟨areaIndex (0,2,3),true,(21857/50000)⟩⟩,
   .regular ⟨.polynomial 29,[700, 46, 682],⟨areaIndex (0,2,9),false,(115523/250000)⟩⟩, .regular ⟨.polynomial 84,[66, 71, 719],⟨areaIndex (0,2,5),false,(665269/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 30, 13],⟨areaIndex (0,2,8),true,(331307/1000000)⟩⟩, .regular ⟨.polynomial 85,[744, 73, 54],⟨areaIndex (0,3,5),false,(436619/500000)⟩⟩,
   .regular ⟨.polynomial 68,[744, 31, 716],⟨areaIndex (0,3,5),true,(37819/125000)⟩⟩, .regular ⟨.polynomial 61,[93, 75, 55],⟨areaIndex (0,4,5),false,(665269/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(665269/1000000)⟩, ⟨areaIndex (0,3,5),true,(37819/125000)⟩, ⟨areaIndex (0,3,5),false,(436619/500000)⟩,
   ⟨areaIndex (0,2,8),true,(331307/1000000)⟩, ⟨areaIndex (0,2,5),false,(665269/1000000)⟩, ⟨areaIndex (0,2,9),false,(115523/250000)⟩,
   ⟨areaIndex (0,2,3),true,(21857/50000)⟩, ⟨areaIndex (0,2,3),false,(35681/40000)⟩, ⟨areaIndex (0,1,9),false,(786157/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(179463/500000)⟩, ⟨areaIndex (0,1,7),false,(373543/1000000)⟩, ⟨areaIndex (0,1,8),false,(144017/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 54,[742, 34, 716],⟨areaIndex (0,4,7),true,(11821/40000)⟩⟩, .regular ⟨.polynomial 54,[60, 35, 717],⟨areaIndex (0,4,8),false,(30071/100000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 705, 740],⟨areaIndex (4,7,9),false,(122903/250000)⟩⟩, .regular ⟨.polynomial 30,[37, 741, 19],⟨areaIndex (0,8,9),true,(164093/500000)⟩⟩,
   .regular ⟨.polynomial 65,[86, 30, 68],⟨areaIndex (1,2,4),false,(153711/200000)⟩⟩, .regular ⟨.polynomial 86,[87, 80, 729],⟨areaIndex (1,2,5),false,(374297/500000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 736, 38],⟨areaIndex (1,5,8),true,(317003/1000000)⟩⟩, .regular ⟨.polynomial 66,[655, 26, 725],⟨areaIndex (2,5,8),false,(141517/250000)⟩⟩,
   .regular ⟨.polynomial 32,[732, 25, 40],⟨areaIndex (2,5,8),true,(152913/500000)⟩⟩, .regular ⟨.polynomial 87,[727, 24, 41],⟨areaIndex (3,5,7),true,(296293/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 726, 42],⟨areaIndex (4,5,7),true,(299281/1000000)⟩⟩, .support 55 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [69, 92] ⟨areaIndex (1,3,4),false,(499787/1000000)⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(499787/1000000)⟩, ⟨areaIndex (4,5,7),true,(299281/1000000)⟩, ⟨areaIndex (3,5,7),true,(296293/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(152913/500000)⟩, ⟨areaIndex (2,5,8),false,(141517/250000)⟩, ⟨areaIndex (1,5,8),true,(317003/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(374297/500000)⟩, ⟨areaIndex (1,2,4),false,(153711/200000)⟩, ⟨areaIndex (0,8,9),true,(164093/500000)⟩,
   ⟨areaIndex (4,7,9),false,(122903/250000)⟩, ⟨areaIndex (0,4,8),false,(30071/100000)⟩, ⟨areaIndex (0,4,7),true,(11821/40000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 34,[54],⟨areaIndex (1,2,5),true,(107837/1000000)⟩⟩, .regular ⟨.polynomial 35,[63],⟨areaIndex (3,4,5),false,(281209/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[63],⟨areaIndex (2,3,4),false,(289413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[726, 41, 14, 640, 728, 10],⟨areaIndex (1,2,7),false,(9479/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, true⟩,[727, 42, 15, 641, 728, 4],⟨areaIndex (1,3,7),false,(497819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[728, 43, 16, 642, 728],⟨areaIndex (1,4,7),false,(383657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[729, 39, 760, 27, 774, 724],⟨areaIndex (0,2,8),false,(597427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[730, 40, 761, 28, 730],⟨areaIndex (1,4,8),false,(383657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[731, 41, 762, 29, 774, 715],⟨areaIndex (1,5,8),false,(117849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[32, 751, 55, 646, 731, 87],⟨areaIndex (0,5,7),false,(429997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[33, 752, 56, 647, 776, 1],⟨areaIndex (1,5,7),false,(183537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[34, 753, 57, 648, 76, 67, 43],⟨areaIndex (2,4,7),true,(258177/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(258177/1000000)⟩, ⟨areaIndex (1,5,7),false,(183537/500000)⟩, ⟨areaIndex (0,5,7),false,(429997/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(117849/200000)⟩, ⟨areaIndex (1,4,8),false,(383657/1000000)⟩, ⟨areaIndex (0,2,8),false,(597427/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(383657/1000000)⟩, ⟨areaIndex (1,3,7),false,(497819/1000000)⟩, ⟨areaIndex (1,2,7),false,(9479/20000)⟩,
   ⟨areaIndex (2,3,4),false,(289413/1000000)⟩, ⟨areaIndex (3,4,5),false,(281209/1000000)⟩, ⟨areaIndex (1,2,5),true,(107837/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[35, 754, 58, 649, 773, 759, 744],⟨areaIndex (3,4,7),true,(133019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[36, 755, 59, 650, 767, 5],⟨areaIndex (4,7,8),false,(12659/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[37, 756, 60, 651, 78, 66, 63],⟨areaIndex (4,7,9),true,(17333/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[733, 3, 26, 49, 733],⟨areaIndex (0,2,7),false,(2623/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[734, 4, 27, 50, 58, 731],⟨areaIndex (0,7,9),false,(293711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[735, 5, 28, 51, 37, 765, 723],⟨areaIndex (1,7,9),false,(3159/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[736, 6, 29, 52, 66, 719],⟨areaIndex (2,5,7),false,(298469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[737, 7, 30, 53, 36, 719],⟨areaIndex (2,7,9),false,(28753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[738, 8, 31, 54, 80, 759, 751],⟨areaIndex (3,7,9),true,(170011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[739, 53, 775, 36, 63, 736],⟨areaIndex (0,8,9),false,(147071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[740, 54, 776, 37, 39, 722],⟨areaIndex (2,8,9),false,(88671/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[94, 751, 69, 777, 35, 13],⟨areaIndex (0,5,8),false,(249423/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(249423/500000)⟩, ⟨areaIndex (2,8,9),false,(88671/250000)⟩, ⟨areaIndex (0,8,9),false,(147071/250000)⟩,
   ⟨areaIndex (3,7,9),true,(170011/1000000)⟩, ⟨areaIndex (2,7,9),false,(28753/100000)⟩, ⟨areaIndex (2,5,7),false,(298469/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(3159/6250)⟩, ⟨areaIndex (0,7,9),false,(293711/1000000)⟩, ⟨areaIndex (0,2,7),false,(2623/8000)⟩,
   ⟨areaIndex (4,7,9),true,(17333/62500)⟩, ⟨areaIndex (4,7,8),false,(12659/62500)⟩, ⟨areaIndex (3,4,7),true,(133019/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[95, 752, 70, 778, 661, 18],⟨areaIndex (1,7,8),false,(212951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,7, false⟩,[96, 753, 71, 779, 59, 101],⟨areaIndex (2,7,8),false,(134639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[97, 754, 72, 780, 86, 757, 5],⟨areaIndex (3,8,9),true,(155829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[98, 755, 73, 781, 91, 12],⟨areaIndex (4,8,9),true,(46331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,5,7, true⟩,[99, 756, 74, 782, 780, 96],⟨areaIndex (5,7,8),false,(158607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[744, 14, 779, 40, 797, 85, 777],⟨areaIndex (1,2,7),true,(100357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[745, 15, 780, 41, 49, 27, 769],⟨areaIndex (2,3,7),false,(497607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[746, 16, 781, 42, 749, 72],⟨areaIndex (2,4,7),false,(57457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, false⟩,[747, 17, 782, 43, 748, 730],⟨areaIndex (3,7,9),false,(466719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[748, 5, 41, 787, 801, 89, 781],⟨areaIndex (1,2,8),true,(59481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[749, 6, 42, 788, 752, 75],⟨areaIndex (2,4,8),false,(449393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[750, 7, 43, 789, 750],⟨areaIndex (4,8,9),false,(458951/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(458951/1000000)⟩, ⟨areaIndex (2,4,8),false,(449393/1000000)⟩, ⟨areaIndex (1,2,8),true,(59481/500000)⟩,
   ⟨areaIndex (3,7,9),false,(466719/1000000)⟩, ⟨areaIndex (2,4,7),false,(57457/125000)⟩, ⟨areaIndex (2,3,7),false,(497607/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(100357/1000000)⟩, ⟨areaIndex (5,7,8),false,(158607/500000)⟩, ⟨areaIndex (4,8,9),true,(46331/250000)⟩,
   ⟨areaIndex (3,8,9),true,(155829/1000000)⟩, ⟨areaIndex (2,7,8),false,(134639/500000)⟩, ⟨areaIndex (1,7,8),false,(212951/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 80, 778, 66, 90, 98, 67],⟨areaIndex (2,3,7),true,(233253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[28, 81, 779, 67, 785, 92, 103],⟨areaIndex (2,7,9),true,(9717/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[698, 768, 41, 69, 92, 747],⟨areaIndex (1,3,8),false,(135929/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[699, 769, 42, 70, 699],⟨areaIndex (2,3,8),false,(254087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[700, 770, 43, 71, 742, 737],⟨areaIndex (3,8,9),false,(474209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[701, 771, 44, 72, 102, 775],⟨areaIndex (4,5,8),true,(52109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[743, 43, 778, 30, 61, 803, 55],⟨areaIndex (0,3,7),false,(418649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[744, 44, 779, 31, 761, 799],⟨areaIndex (0,4,7),false,(100633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,8, false⟩,[745, 45, 780, 32, 37, 798, 89],⟨areaIndex (0,7,8),false,(157749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[746, 46, 781, 33, 42, 43],⟨areaIndex (3,4,7),false,(1603/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[747, 47, 782, 34, 706, 780],⟨areaIndex (3,5,7),false,(107177/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[748, 48, 783, 35, 7, 779, 777],⟨areaIndex (3,7,8),false,(33587/125000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(33587/125000)⟩, ⟨areaIndex (3,5,7),false,(107177/200000)⟩, ⟨areaIndex (3,4,7),false,(1603/6250)⟩,
   ⟨areaIndex (0,7,8),false,(157749/500000)⟩, ⟨areaIndex (0,4,7),false,(100633/200000)⟩, ⟨areaIndex (0,3,7),false,(418649/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(52109/500000)⟩, ⟨areaIndex (3,8,9),false,(474209/1000000)⟩, ⟨areaIndex (2,3,8),false,(254087/500000)⟩,
   ⟨areaIndex (1,3,8),false,(135929/250000)⟩, ⟨areaIndex (2,7,9),true,(9717/100000)⟩, ⟨areaIndex (2,3,7),true,(233253/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[749, 49, 784, 36, 749],⟨areaIndex (4,5,7),false,(663/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[750, 7, 52, 81, 46, 47],⟨areaIndex (3,4,8),false,(93629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 94, 778, 8, 797, 113, 85],⟨areaIndex (1,3,8),true,(249381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 95, 779, 9, 92, 106, 13],⟨areaIndex (2,8,9),true,(24907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 96, 780, 10, 786, 5],⟨areaIndex (3,5,8),false,(3209/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[4, 97, 781, 11, 4],⟨areaIndex (4,5,8),false,(335329/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(335329/1000000)⟩, ⟨areaIndex (3,5,8),false,(3209/10000)⟩, ⟨areaIndex (2,8,9),true,(24907/250000)⟩,
   ⟨areaIndex (1,3,8),true,(249381/1000000)⟩, ⟨areaIndex (3,4,8),false,(93629/500000)⟩, ⟨areaIndex (4,5,7),false,(663/1250)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(427667/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(156401/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(373543/1000000)⟩, ⟨areaIndex (0,1,8),true,(179463/500000)⟩, ⟨areaIndex (0,1,8),false,(144017/250000)⟩,
   ⟨areaIndex (0,1,9),true,(19437/125000)⟩, ⟨areaIndex (0,1,9),false,(786157/1000000)⟩, ⟨areaIndex (0,2,3),true,(21857/50000)⟩,
   ⟨areaIndex (0,2,3),false,(35681/40000)⟩, ⟨areaIndex (0,2,4),true,(710587/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(25103/250000)⟩, ⟨areaIndex (0,2,5),false,(665269/1000000)⟩, ⟨areaIndex (0,2,7),true,(111027/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(2623/8000)⟩, ⟨areaIndex (0,2,8),true,(331307/1000000)⟩, ⟨areaIndex (0,2,8),false,(597427/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(100317/1000000)⟩, ⟨areaIndex (0,2,9),false,(115523/250000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),false,(124057/200000)⟩, ⟨areaIndex (0,3,5),true,(37819/125000)⟩, ⟨areaIndex (0,3,5),false,(436619/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(418649/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),false,(86471/250000)⟩, ⟨areaIndex (0,3,9),true,(71193/200000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(665269/1000000)⟩, ⟨areaIndex (0,4,7),true,(11821/40000)⟩,
   ⟨areaIndex (0,4,7),false,(100633/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(30071/100000)⟩,
   ⟨areaIndex (0,4,9),true,(145097/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),false,(429997/1000000)⟩, ⟨areaIndex (0,5,8),true,(14569/125000)⟩, ⟨areaIndex (0,5,8),false,(249423/500000)⟩,
   ⟨areaIndex (0,5,9),true,(24513/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(4381/40000)⟩,
   ⟨areaIndex (0,7,8),false,(157749/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(293711/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(164093/500000)⟩, ⟨areaIndex (0,8,9),false,(147071/250000)⟩, ⟨areaIndex (1,2,3),true,(107837/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(40657/250000)⟩, ⟨areaIndex (1,2,4),false,(153711/200000)⟩,
   ⟨areaIndex (1,2,5),true,(107837/1000000)⟩, ⟨areaIndex (1,2,5),false,(374297/500000)⟩, ⟨areaIndex (1,2,7),true,(100357/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(9479/20000)⟩, ⟨areaIndex (1,2,8),true,(59481/500000)⟩, ⟨areaIndex (1,2,8),false,(610141/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(499787/1000000)⟩, ⟨areaIndex (1,3,5),true,(350527/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(89133/500000)⟩, ⟨areaIndex (1,3,7),false,(497819/1000000)⟩, ⟨areaIndex (1,3,8),true,(249381/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(135929/250000)⟩, ⟨areaIndex (1,3,9),true,(25731/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(82781/500000)⟩,
   ⟨areaIndex (1,4,7),false,(383657/1000000)⟩, ⟨areaIndex (1,4,8),true,(33303/200000)⟩, ⟨areaIndex (1,4,8),false,(383657/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(105317/500000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(30483/250000)⟩,
   ⟨areaIndex (1,5,7),false,(183537/500000)⟩, ⟨areaIndex (1,5,8),true,(317003/1000000)⟩, ⟨areaIndex (1,5,8),false,(117849/200000)⟩,
   ⟨areaIndex (1,5,9),true,(92819/500000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(212951/1000000)⟩, ⟨areaIndex (1,7,9),true,(61443/500000)⟩, ⟨areaIndex (1,7,9),false,(3159/6250)⟩,
   ⟨areaIndex (1,8,9),true,(158493/1000000)⟩, ⟨areaIndex (1,8,9),false,(169473/250000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(289413/1000000)⟩, ⟨areaIndex (2,3,5),true,(718791/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(233253/1000000)⟩, ⟨areaIndex (2,3,7),false,(497607/1000000)⟩, ⟨areaIndex (2,3,8),true,(61983/250000)⟩,
   ⟨areaIndex (2,3,8),false,(254087/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(710587/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(258177/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(57457/125000)⟩, ⟨areaIndex (2,4,8),true,(188731/1000000)⟩, ⟨areaIndex (2,4,8),false,(449393/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3049/31250)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(298469/1000000)⟩, ⟨areaIndex (2,5,8),true,(152913/500000)⟩, ⟨areaIndex (2,5,8),false,(141517/250000)⟩,
   ⟨areaIndex (2,5,9),true,(22151/200000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(22151/200000)⟩,
   ⟨areaIndex (2,7,8),false,(134639/500000)⟩, ⟨areaIndex (2,7,9),true,(9717/100000)⟩, ⟨areaIndex (2,7,9),false,(28753/100000)⟩,
   ⟨areaIndex (2,8,9),true,(24907/250000)⟩, ⟨areaIndex (2,8,9),false,(88671/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(281209/1000000)⟩, ⟨areaIndex (3,4,7),true,(133019/1000000)⟩, ⟨areaIndex (3,4,7),false,(1603/6250)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(93629/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(296293/1000000)⟩, ⟨areaIndex (3,5,7),false,(107177/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(3209/10000)⟩, ⟨areaIndex (3,5,9),true,(260829/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,7,8),true,(50611/500000)⟩, ⟨areaIndex (3,7,8),false,(33587/125000)⟩,
   ⟨areaIndex (3,7,9),true,(170011/1000000)⟩, ⟨areaIndex (3,7,9),false,(466719/1000000)⟩, ⟨areaIndex (3,8,9),true,(155829/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(474209/1000000)⟩, ⟨areaIndex (4,5,7),true,(299281/1000000)⟩, ⟨areaIndex (4,5,7),false,(663/1250)⟩,
   ⟨areaIndex (4,5,8),true,(52109/500000)⟩, ⟨areaIndex (4,5,8),false,(335329/1000000)⟩, ⟨areaIndex (4,5,9),true,(353567/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(12659/62500)⟩,
   ⟨areaIndex (4,7,9),true,(17333/62500)⟩, ⟨areaIndex (4,7,9),false,(122903/250000)⟩, ⟨areaIndex (4,8,9),true,(46331/250000)⟩,
   ⟨areaIndex (4,8,9),false,(458951/1000000)⟩, ⟨areaIndex (5,7,8),true,(102071/1000000)⟩, ⟨areaIndex (5,7,8),false,(158607/500000)⟩,
   ⟨areaIndex (7,8,9),true,(125661/1000000)⟩, ⟨areaIndex (7,8,9),false,(280287/1000000)⟩]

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
  have hsub : exported.all (state62.contains) = true := by decide +kernel
  intro e he
  exact hb63 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmpmStage0
