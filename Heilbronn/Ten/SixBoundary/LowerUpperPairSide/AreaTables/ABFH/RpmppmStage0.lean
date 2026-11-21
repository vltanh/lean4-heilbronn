module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage0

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
   Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩,
   ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩,
   ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩, ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (233959070339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (65355256447/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (50161107281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 1 2 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 0 1 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 1 2 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 1 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,5)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (3,5,9) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 4 1 5 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 7 2 3 5 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 7 0 3 5 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 7 2 3 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 1 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 1 4 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 5 1 4 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 5 7 0 1 2 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 8 0 1 2 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,2,3,4)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,5,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 4 1 2 5 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,1,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,5,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 8 1 2 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 1 2 3 4 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 4 1 3 5 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 4 2 3 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 4 2 3 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 8 2 4 5 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 5 0 3 7 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 3 5 0 1 2 4

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 4 8 2 3 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,3,4,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,3,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,5,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,7,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (4,5,8,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def terms79 : SignedPoly := [((1),[(1,3,4),(1,3,7)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(3,4,7)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 8) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   clause79_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 36],⟨areaIndex (2,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[23, 65, 41],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 49, 70, 58, 18],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 2,[77, 50, 71, 59, 27],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 3,[63, 53, 60, 54, 7],⟨areaIndex (1,2,3),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 4,[56, 49, 54, 53, 12],⟨areaIndex (2,4,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 5,[75, 47, 72, 55, 14],⟨areaIndex (0,3,9),true,(92663/500000)⟩⟩, .regular ⟨.polynomial 6,[70, 45, 0, 46, 29],⟨areaIndex (3,8,9),true,(13503/125000)⟩⟩,
   .regular ⟨.polynomial 7,[81, 58, 73, 67, 21],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 8,[0, 48, 74, 54, 16],⟨areaIndex (0,5,8),true,(43989/200000)⟩⟩,
   .regular ⟨.polynomial 9,[69, 47, 63, 56, 15],⟨areaIndex (1,5,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 10,[59, 50, 56, 54, 18],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,7),true,(25661/250000)⟩, ⟨areaIndex (0,5,8),true,(43989/200000)⟩,
   ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (3,8,9),true,(13503/125000)⟩, ⟨areaIndex (0,3,9),true,(92663/500000)⟩,
   ⟨areaIndex (2,4,9),true,(52157/500000)⟩, ⟨areaIndex (1,2,3),true,(101017/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (2,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[76, 49, 74, 52, 10],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 12,[71, 74, 65, 81, 70, 75, 12],⟨areaIndex (0,1,4),true,(290493/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[64, 75, 53, 82, 59, 80, 34],⟨areaIndex (2,3,8),true,(266687/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 54, 76, 69, 86, 58, 37],⟨areaIndex (1,4,8),true,(133507/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[84, 55, 77, 66, 83, 59, 38],⟨areaIndex (2,4,8),true,(11009/62500)⟩⟩, .regular ⟨.polynomial 16,[91, 53, 13, 77, 85, 69, 47],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 17,[73, 53, 61, 70, 72, 54, 29],⟨areaIndex (3,7,8),true,(98377/1000000)⟩⟩, .regular ⟨.polynomial 18,[48, 84, 32],⟨areaIndex (0,1,3),false,(407663/500000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 82, 7],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 20,[85, 81, 2],⟨areaIndex (0,3,8),true,(284377/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[83, 12, 10],⟨areaIndex (0,4,5),true,(409677/1000000)⟩⟩, .regular ⟨.polynomial 22,[69, 5, 58],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (0,4,5),true,(409677/1000000)⟩, ⟨areaIndex (0,3,8),true,(284377/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (0,1,3),false,(407663/500000)⟩, ⟨areaIndex (3,7,8),true,(98377/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (2,4,8),true,(11009/62500)⟩, ⟨areaIndex (1,4,8),true,(133507/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(266687/1000000)⟩, ⟨areaIndex (0,1,4),true,(290493/1000000)⟩, ⟨areaIndex (3,4,7),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[63, 5, 59],⟨areaIndex (3,5,7),true,(284377/1000000)⟩⟩, .regular ⟨.polynomial 24,[64, 17, 58],⟨areaIndex (3,5,9),true,(36753/125000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 62, 61],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩, .regular ⟨.polynomial 26,[22],⟨areaIndex (1,2,5),true,(101017/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(409677/1000000)⟩⟩, .regular ⟨.polynomial 28,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[58, 82, 90, 102, 9, 85, 72],⟨areaIndex (3,4,7),true,(129117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[54, 0, 93, 95, 105, 26, 27],⟨areaIndex (1,2,7),true,(96229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[54, 71, 22, 10, 12, 61],⟨areaIndex (0,1,8),false,(15837/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[55, 72, 23, 11, 55],⟨areaIndex (0,5,8),false,(12569/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[56, 73, 24, 12, 107, 47],⟨areaIndex (1,5,8),false,(138947/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[57, 74, 25, 13, 6, 5],⟨areaIndex (2,5,8),false,(474817/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(474817/1000000)⟩, ⟨areaIndex (1,5,8),false,(138947/250000)⟩, ⟨areaIndex (0,5,8),false,(12569/25000)⟩,
   ⟨areaIndex (0,1,8),false,(15837/25000)⟩, ⟨areaIndex (1,2,7),true,(96229/1000000)⟩, ⟨areaIndex (3,4,7),true,(129117/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(409677/1000000)⟩, ⟨areaIndex (1,2,5),true,(101017/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,9),true,(36753/125000)⟩, ⟨areaIndex (3,5,7),true,(284377/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[58, 75, 26, 14, 33, 85, 80],⟨areaIndex (2,8,9),true,(76619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,4, false⟩,[2, 72, 89, 26, 90, 21],⟨areaIndex (1,4,7),true,(140783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[3, 73, 90, 27, 3],⟨areaIndex (1,5,7),false,(92447/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[4, 74, 91, 28, 34, 89, 24],⟨areaIndex (2,3,7),true,(230837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[5, 75, 92, 29, 36, 88, 23],⟨areaIndex (2,4,7),true,(43757/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[6, 76, 93, 30, 97, 85, 4],⟨areaIndex (2,7,9),true,(8453/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[12, 17, 88, 2, 27, 6],⟨areaIndex (2,7,8),false,(49983/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[13, 82, 19, 28, 14, 108],⟨areaIndex (0,5,8),true,(52113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 83, 20, 29, 14],⟨areaIndex (2,3,8),false,(264181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 84, 21, 30, 93, 88],⟨areaIndex (4,5,8),true,(100447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[51, 19, 92, 5, 114, 17],⟨areaIndex (0,2,7),true,(174883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[52, 20, 93, 6, 19, 100],⟨areaIndex (1,5,7),true,(105609/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(105609/1000000)⟩, ⟨areaIndex (0,2,7),true,(174883/1000000)⟩, ⟨areaIndex (4,5,8),true,(100447/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(264181/500000)⟩, ⟨areaIndex (0,5,8),true,(52113/200000)⟩, ⟨areaIndex (2,7,8),false,(49983/200000)⟩,
   ⟨areaIndex (2,7,9),true,(8453/62500)⟩, ⟨areaIndex (2,4,7),true,(43757/200000)⟩, ⟨areaIndex (2,3,7),true,(230837/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(92447/250000)⟩, ⟨areaIndex (1,4,7),true,(140783/1000000)⟩, ⟨areaIndex (2,8,9),true,(76619/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[53, 21, 94, 7, 18, 91],⟨areaIndex (3,5,7),false,(576413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[54, 22, 95, 8, 54],⟨areaIndex (4,5,7),false,(8903/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[55, 4, 26, 33, 99, 91, 24],⟨areaIndex (3,8,9),true,(26633/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[15, 86, 33, 97, 125, 124, 122],⟨areaIndex (0,1,7),true,(12943/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 87, 34, 98, 101, 26, 1],⟨areaIndex (3,7,9),true,(2861/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 88, 89, 7, 106, 15],⟨areaIndex (1,4,8),true,(138091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 89, 90, 8, 95, 28, 1],⟨areaIndex (3,8,9),true,(134633/1000000)⟩⟩, .regular ⟨.polynomial 29,[107, 36],⟨areaIndex (1,3,5),true,(698227/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[38, 37],⟨areaIndex (2,3,5),true,(140973/200000)⟩⟩, .regular ⟨.polynomial 0,[39, 93],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 31,[6, 118, 110],⟨areaIndex (0,1,8),true,(31543/100000)⟩⟩, .regular ⟨.polynomial 32,[12, 119, 41],⟨areaIndex (0,2,8),true,(367521/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(367521/1000000)⟩, ⟨areaIndex (0,1,8),true,(31543/100000)⟩, ⟨areaIndex (2,4,5),true,(21859/31250)⟩,
   ⟨areaIndex (2,3,5),true,(140973/200000)⟩, ⟨areaIndex (1,3,5),true,(698227/1000000)⟩, ⟨areaIndex (3,8,9),true,(134633/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(138091/1000000)⟩, ⟨areaIndex (3,7,9),true,(2861/20000)⟩, ⟨areaIndex (0,1,7),true,(12943/100000)⟩,
   ⟨areaIndex (3,8,9),true,(26633/200000)⟩, ⟨areaIndex (4,5,7),false,(8903/15625)⟩, ⟨areaIndex (3,5,7),false,(576413/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[124, 122, 29],⟨areaIndex (0,3,4),true,(315117/1000000)⟩⟩, .regular ⟨.polynomial 34,[122, 17, 15],⟨areaIndex (0,4,5),true,(113503/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 114, 97],⟨areaIndex (1,5,8),true,(291609/1000000)⟩⟩, .regular ⟨.polynomial 36,[109, 21, 97],⟨areaIndex (2,5,9),true,(10039/31250)⟩⟩,
   .regular ⟨.polynomial 37,[103, 9, 97],⟨areaIndex (3,5,9),true,(320633/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 101, 100],⟨areaIndex (4,5,7),true,(286447/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[119, 118, 12, 18, 31],⟨areaIndex (1,4,7),true,(71183/500000)⟩⟩, .regular ⟨.polynomial 40,[141, 9, 38, 63, 93],⟨areaIndex (1,2,5),true,(124083/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[142, 62, 136, 124, 92],⟨areaIndex (1,2,4),true,(109779/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 118, 125, 12, 72],⟨areaIndex (1,2,3),true,(106401/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[121, 6, 119, 12, 40],⟨areaIndex (2,4,9),true,(56833/500000)⟩⟩, .regular ⟨.polynomial 41,[1, 6, 15, 120, 41],⟨areaIndex (1,3,9),true,(109207/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(109207/1000000)⟩, ⟨areaIndex (2,4,9),true,(56833/500000)⟩, ⟨areaIndex (1,2,3),true,(106401/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(109779/1000000)⟩, ⟨areaIndex (1,2,5),true,(124083/1000000)⟩, ⟨areaIndex (1,4,7),true,(71183/500000)⟩,
   ⟨areaIndex (4,5,7),true,(286447/1000000)⟩, ⟨areaIndex (3,5,9),true,(320633/1000000)⟩, ⟨areaIndex (2,5,9),true,(10039/31250)⟩,
   ⟨areaIndex (1,5,8),true,(291609/1000000)⟩, ⟨areaIndex (0,4,5),true,(113503/250000)⟩, ⟨areaIndex (0,3,4),true,(315117/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[125, 108, 5, 26, 22],⟨areaIndex (1,4,8),true,(13837/100000)⟩⟩, .regular ⟨.polynomial 9,[5, 7, 126, 119, 78],⟨areaIndex (1,5,7),true,(113529/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 113, 50, 117, 44],⟨areaIndex (4,5,8),true,(10101/100000)⟩⟩, .regular ⟨.polynomial 43,[1, 136, 127, 13, 12, 137, 105],⟨areaIndex (5,7,8),true,(95623/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 137, 115, 144, 52, 15, 96],⟨areaIndex (2,3,8),true,(35459/125000)⟩⟩, .regular ⟨.polynomial 44,[20, 137, 116, 30, 53, 141, 32],⟨areaIndex (0,5,7),true,(102563/500000)⟩⟩,
   .regular ⟨.polynomial 45,[143, 130, 117, 26, 56, 4, 44],⟨areaIndex (1,3,7),true,(54133/250000)⟩⟩, .regular ⟨.polynomial 46,[14, 47, 15, 0, 128, 5, 49],⟨areaIndex (1,7,9),true,(122351/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[132, 51, 140, 12, 21, 126, 44],⟨areaIndex (0,1,7),true,(83163/500000)⟩⟩, .regular ⟨.polynomial 48,[117, 13, 133, 23, 8, 127, 45],⟨areaIndex (1,4,7),true,(18841/100000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 121, 143, 25, 22, 125, 104],⟨areaIndex (2,4,8),true,(37329/200000)⟩⟩, .regular ⟨.polynomial 49,[1, 122, 119, 27, 135, 126, 34],⟨areaIndex (1,4,8),true,(158057/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(158057/1000000)⟩, ⟨areaIndex (2,4,8),true,(37329/200000)⟩, ⟨areaIndex (1,4,7),true,(18841/100000)⟩,
   ⟨areaIndex (0,1,7),true,(83163/500000)⟩, ⟨areaIndex (1,7,9),true,(122351/1000000)⟩, ⟨areaIndex (1,3,7),true,(54133/250000)⟩,
   ⟨areaIndex (0,5,7),true,(102563/500000)⟩, ⟨areaIndex (2,3,8),true,(35459/125000)⟩, ⟨areaIndex (5,7,8),true,(95623/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(10101/100000)⟩, ⟨areaIndex (1,5,7),true,(113529/1000000)⟩, ⟨areaIndex (1,4,8),true,(13837/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[158, 118, 140, 6, 154, 130, 45],⟨areaIndex (0,2,9),true,(100207/1000000)⟩⟩, .regular ⟨.polynomial 16,[159, 121, 16, 145, 153, 137, 115],⟨areaIndex (2,7,8),true,(99811/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[160, 118, 142, 146, 1, 138, 43],⟨areaIndex (0,1,9),true,(21301/200000)⟩⟩, .regular ⟨.polynomial 17,[142, 11, 130, 139, 31, 123, 98],⟨areaIndex (3,7,8),true,(12407/125000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 148, 140],⟨areaIndex (0,1,8),true,(176163/500000)⟩⟩, .regular ⟨.polynomial 53,[115, 28, 97],⟨areaIndex (0,2,3),false,(43623/50000)⟩⟩,
   .regular ⟨.polynomial 20,[154, 150, 2],⟨areaIndex (0,3,8),true,(35657/125000)⟩⟩, .regular ⟨.polynomial 21,[152, 47, 16],⟨areaIndex (0,4,5),true,(18183/40000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 12, 126],⟨areaIndex (1,5,9),true,(4111/12500)⟩⟩, .regular ⟨.polynomial 22,[139, 7, 17],⟨areaIndex (2,5,8),true,(144217/500000)⟩⟩,
   .regular ⟨.polynomial 23,[133, 6, 18],⟨areaIndex (3,5,7),true,(287879/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 131, 19],⟨areaIndex (4,5,7),true,(289633/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(289633/1000000)⟩, ⟨areaIndex (3,5,7),true,(287879/1000000)⟩, ⟨areaIndex (2,5,8),true,(144217/500000)⟩,
   ⟨areaIndex (1,5,9),true,(4111/12500)⟩, ⟨areaIndex (0,4,5),true,(18183/40000)⟩, ⟨areaIndex (0,3,8),true,(35657/125000)⟩,
   ⟨areaIndex (0,2,3),false,(43623/50000)⟩, ⟨areaIndex (0,1,8),true,(176163/500000)⟩, ⟨areaIndex (3,7,8),true,(12407/125000)⟩,
   ⟨areaIndex (0,1,9),true,(21301/200000)⟩, ⟨areaIndex (2,7,8),true,(99811/1000000)⟩, ⟨areaIndex (0,2,9),true,(100207/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(18183/40000)⟩⟩, .regular ⟨.polynomial 55,[39],⟨areaIndex (2,3,4),false,(9391/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[65, 150, 158, 17, 37, 153, 140],⟨areaIndex (3,4,7),true,(133323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[121, 4, 21, 163, 173, 29, 31],⟨areaIndex (1,2,7),true,(99407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[122, 5, 22, 164, 13, 28, 7],⟨areaIndex (1,7,9),true,(16329/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[123, 140, 57, 10, 81, 130],⟨areaIndex (0,1,8),false,(126637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[124, 141, 58, 11, 176, 32, 34],⟨areaIndex (1,2,8),true,(107041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[125, 142, 59, 12, 176, 116],⟨areaIndex (1,5,8),false,(554799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[126, 143, 60, 13, 7, 74],⟨areaIndex (2,5,8),false,(469167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[127, 144, 61, 14, 20, 154, 41],⟨areaIndex (2,8,9),true,(167737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 30, 158, 32, 2],⟨areaIndex (1,5,7),false,(11443/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 31, 159, 33, 37, 50, 30],⟨areaIndex (2,3,7),true,(48599/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(48599/200000)⟩, ⟨areaIndex (1,5,7),false,(11443/31250)⟩, ⟨areaIndex (2,8,9),true,(167737/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(469167/1000000)⟩, ⟨areaIndex (1,5,8),false,(554799/1000000)⟩, ⟨areaIndex (1,2,8),true,(107041/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(126637/200000)⟩, ⟨areaIndex (1,7,9),true,(16329/125000)⟩, ⟨areaIndex (1,2,7),true,(99407/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(133323/1000000)⟩, ⟨areaIndex (2,3,4),false,(9391/31250)⟩, ⟨areaIndex (0,2,5),true,(18183/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 32, 160, 34, 39, 50, 25],⟨areaIndex (2,4,7),true,(5609/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 33, 161, 35, 165, 45, 3],⟨areaIndex (2,7,9),true,(73277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[80, 15, 156, 2, 33, 5],⟨areaIndex (2,7,8),false,(121531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[81, 150, 17, 34, 14, 176],⟨areaIndex (0,5,8),true,(66827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[82, 151, 18, 35, 54, 155],⟨areaIndex (4,5,8),true,(101297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[118, 17, 159, 4, 181, 16],⟨areaIndex (0,2,7),true,(1889/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[119, 18, 160, 5, 46, 167],⟨areaIndex (1,5,7),true,(56989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[120, 19, 161, 6, 85, 158],⟨areaIndex (3,5,7),false,(285339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[121, 3, 22, 33, 165, 157, 51],⟨areaIndex (3,8,9),true,(141193/1000000)⟩⟩, .regular ⟨.polynomial 56,[177, 41],⟨areaIndex (0,3,5),true,(695473/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[170, 30],⟨areaIndex (1,3,5),true,(349553/500000)⟩⟩, .regular ⟨.polynomial 30,[33, 31],⟨areaIndex (2,3,5),true,(705917/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(705917/1000000)⟩, ⟨areaIndex (1,3,5),true,(349553/500000)⟩, ⟨areaIndex (0,3,5),true,(695473/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(141193/1000000)⟩, ⟨areaIndex (3,5,7),false,(285339/500000)⟩, ⟨areaIndex (1,5,7),true,(56989/500000)⟩,
   ⟨areaIndex (0,2,7),true,(1889/10000)⟩, ⟨areaIndex (4,5,8),true,(101297/1000000)⟩, ⟨areaIndex (0,5,8),true,(66827/250000)⟩,
   ⟨areaIndex (2,7,8),false,(121531/500000)⟩, ⟨areaIndex (2,7,9),true,(73277/500000)⟩, ⟨areaIndex (2,4,7),true,(5609/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[34, 156],⟨areaIndex (2,4,5),true,(699661/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 181, 35],⟨areaIndex (0,2,8),true,(381711/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[186, 184, 23],⟨areaIndex (0,3,4),true,(319323/1000000)⟩⟩, .regular ⟨.polynomial 34,[184, 11, 10],⟨areaIndex (0,4,5),true,(92321/200000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 176, 48],⟨areaIndex (1,5,8),true,(302601/1000000)⟩⟩, .regular ⟨.polynomial 36,[171, 15, 159],⟨areaIndex (2,5,9),true,(166277/500000)⟩⟩,
   .regular ⟨.polynomial 37,[165, 9, 159],⟨areaIndex (3,5,9),true,(327193/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 163, 51],⟨areaIndex (4,5,7),true,(906/3125)⟩⟩,
   .regular ⟨.polynomial 57,[202, 8, 31, 58, 38],⟨areaIndex (1,2,5),true,(26137/200000)⟩⟩, .regular ⟨.polynomial 2,[203, 58, 197, 185, 153],⟨areaIndex (1,2,4),true,(22213/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 179, 186, 10, 133],⟨areaIndex (1,2,3),true,(13423/125000)⟩⟩, .regular ⟨.polynomial 4,[182, 5, 180, 10, 101],⟨areaIndex (2,4,9),true,(2879/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(2879/25000)⟩, ⟨areaIndex (1,2,3),true,(13423/125000)⟩, ⟨areaIndex (1,2,4),true,(22213/200000)⟩,
   ⟨areaIndex (1,2,5),true,(26137/200000)⟩, ⟨areaIndex (4,5,7),true,(906/3125)⟩, ⟨areaIndex (3,5,9),true,(327193/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(166277/500000)⟩, ⟨areaIndex (1,5,8),true,(302601/1000000)⟩, ⟨areaIndex (0,4,5),true,(92321/200000)⟩,
   ⟨areaIndex (0,3,4),true,(319323/1000000)⟩, ⟨areaIndex (0,2,8),true,(381711/1000000)⟩, ⟨areaIndex (2,4,5),true,(699661/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[1, 5, 13, 181, 102],⟨areaIndex (1,3,9),true,(110421/1000000)⟩⟩, .regular ⟨.polynomial 58,[36, 38, 15, 179, 103],⟨areaIndex (0,5,7),true,(215591/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 173, 16, 40, 104],⟨areaIndex (0,5,8),true,(4184/15625)⟩⟩, .regular ⟨.polynomial 9,[6, 7, 188, 181, 140],⟨areaIndex (1,5,7),true,(116189/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 175, 42, 179, 106],⟨areaIndex (4,5,8),true,(20263/200000)⟩⟩, .regular ⟨.polynomial 12,[37, 198, 189, 205, 34, 199, 167],⟨areaIndex (2,7,8),true,(100219/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 199, 190, 14, 13, 200, 168],⟨areaIndex (5,7,8),true,(97987/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 200, 178, 207, 45, 16, 159],⟨areaIndex (2,3,8),true,(286497/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[192, 43, 200, 11, 51, 186, 35],⟨areaIndex (0,1,7),true,(185851/1000000)⟩⟩, .regular ⟨.polynomial 48,[177, 12, 193, 20, 57, 187, 36],⟨areaIndex (1,4,7),true,(48981/250000)⟩⟩,
   .regular ⟨.polynomial 15,[210, 181, 203, 22, 20, 185, 164],⟨areaIndex (2,4,8),true,(5883/31250)⟩⟩, .regular ⟨.polynomial 49,[1, 182, 179, 24, 195, 186, 27],⟨areaIndex (1,4,8),true,(161013/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(161013/1000000)⟩, ⟨areaIndex (2,4,8),true,(5883/31250)⟩, ⟨areaIndex (1,4,7),true,(48981/250000)⟩,
   ⟨areaIndex (0,1,7),true,(185851/1000000)⟩, ⟨areaIndex (2,3,8),true,(286497/1000000)⟩, ⟨areaIndex (5,7,8),true,(97987/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100219/1000000)⟩, ⟨areaIndex (4,5,8),true,(20263/200000)⟩, ⟨areaIndex (1,5,7),true,(116189/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4184/15625)⟩, ⟨areaIndex (0,5,7),true,(215591/1000000)⟩, ⟨areaIndex (1,3,9),true,(110421/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[218, 178, 200, 10, 57, 190, 37],⟨areaIndex (0,2,9),true,(6589/62500)⟩⟩, .regular ⟨.polynomial 51,[219, 177, 201, 205, 0, 197, 34],⟨areaIndex (0,1,9),true,(6969/62500)⟩⟩,
   .regular ⟨.polynomial 17,[201, 7, 189, 198, 27, 182, 157],⟨areaIndex (3,7,8),true,(99739/1000000)⟩⟩, .regular ⟨.polynomial 18,[176, 29, 160],⟨areaIndex (0,1,3),false,(813853/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 210, 6],⟨areaIndex (0,1,4),true,(18991/40000)⟩⟩, .regular ⟨.polynomial 52,[8, 209, 201],⟨areaIndex (0,1,8),true,(371851/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[176, 27, 52],⟨areaIndex (0,2,3),false,(431383/500000)⟩⟩, .regular ⟨.polynomial 20,[215, 211, 4],⟨areaIndex (0,3,8),true,(285739/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[213, 17, 15],⟨areaIndex (0,4,5),true,(462091/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 52, 187],⟨areaIndex (1,5,9),true,(339821/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[200, 16, 15],⟨areaIndex (2,5,8),true,(145603/500000)⟩⟩, .regular ⟨.polynomial 23,[194, 8, 16],⟨areaIndex (3,5,7),true,(145363/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(145363/500000)⟩, ⟨areaIndex (2,5,8),true,(145603/500000)⟩, ⟨areaIndex (1,5,9),true,(339821/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(462091/1000000)⟩, ⟨areaIndex (0,3,8),true,(285739/1000000)⟩, ⟨areaIndex (0,2,3),false,(431383/500000)⟩,
   ⟨areaIndex (0,1,8),true,(371851/1000000)⟩, ⟨areaIndex (0,1,4),true,(18991/40000)⟩, ⟨areaIndex (0,1,3),false,(813853/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(99739/1000000)⟩, ⟨areaIndex (0,1,9),true,(6969/62500)⟩, ⟨areaIndex (0,2,9),true,(6589/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[19, 192, 17],⟨areaIndex (4,5,7),true,(146151/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(462091/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[37],⟨areaIndex (2,3,4),false,(300339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[57, 211, 219, 18, 36, 214, 201],⟨areaIndex (3,4,7),true,(3349/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[182, 4, 26, 224, 234, 29, 31],⟨areaIndex (1,2,7),true,(20101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[183, 5, 27, 225, 15, 28, 7],⟨areaIndex (1,7,9),true,(67509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[184, 201, 27, 10, 14, 191],⟨areaIndex (0,1,8),false,(632183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[185, 202, 28, 11, 237, 32, 34],⟨areaIndex (1,2,8),true,(10961/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[186, 203, 29, 12, 237, 177],⟨areaIndex (1,5,8),false,(34641/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[187, 204, 30, 13, 7, 135],⟨areaIndex (2,5,8),false,(3743/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[188, 205, 31, 14, 21, 215, 40],⟨areaIndex (2,8,9),true,(43021/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 28, 219, 31, 2],⟨areaIndex (1,5,7),false,(363269/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(363269/1000000)⟩, ⟨areaIndex (2,8,9),true,(43021/250000)⟩, ⟨areaIndex (2,5,8),false,(3743/8000)⟩,
   ⟨areaIndex (1,5,8),false,(34641/62500)⟩, ⟨areaIndex (1,2,8),true,(10961/100000)⟩, ⟨areaIndex (0,1,8),false,(632183/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(67509/500000)⟩, ⟨areaIndex (1,2,7),true,(20101/200000)⟩, ⟨areaIndex (3,4,7),true,(3349/25000)⟩,
   ⟨areaIndex (2,3,4),false,(300339/1000000)⟩, ⟨areaIndex (0,2,5),true,(462091/1000000)⟩, ⟨areaIndex (4,5,7),true,(146151/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 29, 220, 32, 37, 48, 28],⟨areaIndex (2,3,7),true,(3067/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 30, 221, 33, 39, 48, 26],⟨areaIndex (2,4,7),true,(28251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 31, 222, 34, 226, 44, 3],⟨areaIndex (2,7,9),true,(149773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[141, 15, 217, 2, 31, 5],⟨areaIndex (2,7,8),false,(48111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[142, 211, 17, 32, 14, 54],⟨areaIndex (0,5,8),true,(16917/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[143, 212, 18, 33, 52, 216],⟨areaIndex (4,5,8),true,(101599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[179, 17, 220, 4, 242, 16],⟨areaIndex (0,2,7),true,(191677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[180, 18, 221, 5, 46, 228],⟨areaIndex (1,5,7),true,(58271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[181, 2, 21, 33, 225, 217, 49],⟨areaIndex (3,8,9),true,(14301/100000)⟩⟩, .regular ⟨.polynomial 56,[237, 38],⟨areaIndex (0,3,5),true,(697837/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[230, 31],⟨areaIndex (1,3,5),true,(699589/1000000)⟩⟩, .regular ⟨.polynomial 30,[41, 32],⟨areaIndex (2,3,5),true,(88351/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(88351/125000)⟩, ⟨areaIndex (1,3,5),true,(699589/1000000)⟩, ⟨areaIndex (0,3,5),true,(697837/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14301/100000)⟩, ⟨areaIndex (1,5,7),true,(58271/500000)⟩, ⟨areaIndex (0,2,7),true,(191677/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(101599/1000000)⟩, ⟨areaIndex (0,5,8),true,(16917/62500)⟩, ⟨areaIndex (2,7,8),false,(48111/200000)⟩,
   ⟨areaIndex (2,7,9),true,(149773/1000000)⟩, ⟨areaIndex (2,4,7),true,(28251/125000)⟩, ⟨areaIndex (2,3,7),true,(3067/12500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 0,[42, 216],⟨areaIndex (2,4,5),true,(700069/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 241, 43],⟨areaIndex (0,2,8),true,(6014/15625)⟩⟩,
   .regular ⟨.polynomial 33,[246, 244, 22],⟨areaIndex (0,3,4),true,(7999/25000)⟩⟩, .regular ⟨.polynomial 34,[244, 10, 9],⟨areaIndex (0,4,5),true,(465271/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 236, 45],⟨areaIndex (1,5,8),true,(307529/1000000)⟩⟩, .regular ⟨.polynomial 36,[231, 14, 219],⟨areaIndex (2,5,9),true,(335773/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[225, 9, 219],⟨areaIndex (3,5,9),true,(32901/100000)⟩⟩, .regular ⟨.polynomial 38,[13, 223, 48],⟨areaIndex (4,5,7),true,(146293/500000)⟩⟩,
   .regular ⟨.polynomial 57,[262, 8, 30, 57, 37],⟨areaIndex (1,2,5),true,(66851/500000)⟩⟩, .regular ⟨.polynomial 2,[263, 57, 257, 245, 213],⟨areaIndex (1,2,4),true,(111271/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 239, 246, 10, 193],⟨areaIndex (1,2,3),true,(53943/500000)⟩⟩, .regular ⟨.polynomial 4,[242, 5, 240, 10, 161],⟨areaIndex (2,4,9),true,(57811/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(57811/500000)⟩, ⟨areaIndex (1,2,3),true,(53943/500000)⟩, ⟨areaIndex (1,2,4),true,(111271/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(66851/500000)⟩, ⟨areaIndex (4,5,7),true,(146293/500000)⟩, ⟨areaIndex (3,5,9),true,(32901/100000)⟩,
   ⟨areaIndex (2,5,9),true,(335773/1000000)⟩, ⟨areaIndex (1,5,8),true,(307529/1000000)⟩, ⟨areaIndex (0,4,5),true,(465271/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(7999/25000)⟩, ⟨areaIndex (0,2,8),true,(6014/15625)⟩, ⟨areaIndex (2,4,5),true,(700069/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[1, 5, 13, 241, 162],⟨areaIndex (1,3,9),true,(27717/250000)⟩⟩, .regular ⟨.polynomial 58,[35, 37, 15, 239, 163],⟨areaIndex (0,5,7),true,(21967/100000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 233, 16, 39, 164],⟨areaIndex (0,5,8),true,(271431/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 7, 248, 241, 200],⟨areaIndex (1,5,7),true,(58793/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 235, 41, 239, 166],⟨areaIndex (4,5,8),true,(101641/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 258, 249, 265, 33, 259, 227],⟨areaIndex (2,7,8),true,(100627/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 259, 250, 14, 13, 260, 228],⟨areaIndex (5,7,8),true,(99099/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 260, 238, 267, 44, 16, 219],⟨areaIndex (2,3,8),true,(17999/62500)⟩⟩,
   .regular ⟨.polynomial 47,[252, 42, 260, 11, 50, 246, 34],⟨areaIndex (0,1,7),true,(192339/1000000)⟩⟩, .regular ⟨.polynomial 48,[237, 12, 253, 20, 57, 247, 35],⟨areaIndex (1,4,7),true,(98867/500000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 241, 263, 23, 52, 245, 224],⟨areaIndex (1,4,8),true,(163381/1000000)⟩⟩, .regular ⟨.polynomial 15,[271, 242, 264, 23, 21, 246, 225],⟨areaIndex (2,4,8),true,(188687/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(188687/1000000)⟩, ⟨areaIndex (1,4,8),true,(163381/1000000)⟩, ⟨areaIndex (1,4,7),true,(98867/500000)⟩,
   ⟨areaIndex (0,1,7),true,(192339/1000000)⟩, ⟨areaIndex (2,3,8),true,(17999/62500)⟩, ⟨areaIndex (5,7,8),true,(99099/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100627/1000000)⟩, ⟨areaIndex (4,5,8),true,(101641/1000000)⟩, ⟨areaIndex (1,5,7),true,(58793/500000)⟩,
   ⟨areaIndex (0,5,8),true,(271431/1000000)⟩, ⟨areaIndex (0,5,7),true,(21967/100000)⟩, ⟨areaIndex (1,3,9),true,(27717/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[278, 238, 260, 10, 58, 250, 36],⟨areaIndex (0,2,9),true,(6787/62500)⟩⟩, .regular ⟨.polynomial 51,[279, 237, 261, 265, 0, 257, 33],⟨areaIndex (0,1,9),true,(113891/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[261, 7, 249, 258, 27, 242, 217],⟨areaIndex (3,7,8),true,(49987/500000)⟩⟩, .regular ⟨.polynomial 18,[236, 29, 220],⟨areaIndex (0,1,3),false,(811489/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 270, 6],⟨areaIndex (0,1,4),true,(483073/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 269, 261],⟨areaIndex (0,1,8),true,(378339/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[236, 27, 51],⟨areaIndex (0,2,3),false,(215489/250000)⟩⟩, .regular ⟨.polynomial 20,[275, 271, 4],⟨areaIndex (0,3,8),true,(142987/500000)⟩⟩,
   .regular ⟨.polynomial 21,[273, 17, 15],⟨areaIndex (0,4,5),true,(58259/125000)⟩⟩, .regular ⟨.polynomial 54,[17, 51, 247],⟨areaIndex (1,5,9),true,(86401/250000)⟩⟩,
   .regular ⟨.polynomial 22,[260, 16, 15],⟨areaIndex (2,5,8),true,(146363/500000)⟩⟩, .regular ⟨.polynomial 23,[254, 8, 16],⟨areaIndex (3,5,7),true,(292073/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(292073/1000000)⟩, ⟨areaIndex (2,5,8),true,(146363/500000)⟩, ⟨areaIndex (1,5,9),true,(86401/250000)⟩,
   ⟨areaIndex (0,4,5),true,(58259/125000)⟩, ⟨areaIndex (0,3,8),true,(142987/500000)⟩, ⟨areaIndex (0,2,3),false,(215489/250000)⟩,
   ⟨areaIndex (0,1,8),true,(378339/1000000)⟩, ⟨areaIndex (0,1,4),true,(483073/1000000)⟩, ⟨areaIndex (0,1,3),false,(811489/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(49987/500000)⟩, ⟨areaIndex (0,1,9),true,(113891/1000000)⟩, ⟨areaIndex (0,2,9),true,(6787/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[19, 252, 17],⟨areaIndex (4,5,7),true,(14687/50000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(58259/125000)⟩⟩,
   .regular ⟨.polynomial 55,[37],⟨areaIndex (2,3,4),false,(299931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[56, 271, 279, 18, 36, 274, 261],⟨areaIndex (3,4,7),true,(67059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[242, 4, 26, 284, 294, 29, 31],⟨areaIndex (1,2,7),true,(12627/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[243, 5, 27, 285, 15, 28, 7],⟨areaIndex (1,7,9),true,(68337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[244, 261, 27, 10, 14, 251],⟨areaIndex (0,1,8),false,(315379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[245, 262, 28, 11, 297, 32, 34],⟨areaIndex (1,2,8),true,(22163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[246, 263, 29, 12, 297, 237],⟨areaIndex (1,5,8),false,(553991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[247, 264, 30, 13, 7, 195],⟨areaIndex (2,5,8),false,(116803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[248, 265, 31, 14, 21, 275, 40],⟨areaIndex (2,8,9),true,(173529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 28, 279, 31, 2],⟨areaIndex (1,5,7),false,(90473/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(90473/250000)⟩, ⟨areaIndex (2,8,9),true,(173529/1000000)⟩, ⟨areaIndex (2,5,8),false,(116803/250000)⟩,
   ⟨areaIndex (1,5,8),false,(553991/1000000)⟩, ⟨areaIndex (1,2,8),true,(22163/200000)⟩, ⟨areaIndex (0,1,8),false,(315379/500000)⟩,
   ⟨areaIndex (1,7,9),true,(68337/500000)⟩, ⟨areaIndex (1,2,7),true,(12627/125000)⟩, ⟨areaIndex (3,4,7),true,(67059/500000)⟩,
   ⟨areaIndex (2,3,4),false,(299931/1000000)⟩, ⟨areaIndex (0,2,5),true,(58259/125000)⟩, ⟨areaIndex (4,5,7),true,(14687/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 29, 280, 32, 37, 48, 28],⟨areaIndex (2,3,7),true,(123327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 30, 281, 33, 39, 48, 25],⟨areaIndex (2,4,7),true,(45309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 31, 282, 34, 286, 44, 3],⟨areaIndex (2,7,9),true,(150847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[201, 15, 277, 2, 31, 5],⟨areaIndex (2,7,8),false,(119663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[202, 271, 17, 32, 14, 54],⟨areaIndex (0,5,8),true,(273009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[203, 272, 18, 33, 52, 276],⟨areaIndex (4,5,8),true,(101797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[239, 17, 280, 4, 302, 16],⟨areaIndex (0,2,7),true,(192981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[240, 18, 281, 5, 46, 288],⟨areaIndex (1,5,7),true,(117761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[241, 2, 21, 32, 285, 277, 49],⟨areaIndex (3,8,9),true,(71757/500000)⟩⟩, .regular ⟨.polynomial 56,[297, 38],⟨areaIndex (0,3,5),true,(698949/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[290, 31],⟨areaIndex (1,3,5),true,(43739/62500)⟩⟩, .regular ⟨.polynomial 30,[41, 32],⟨areaIndex (2,3,5),true,(707451/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(707451/1000000)⟩, ⟨areaIndex (1,3,5),true,(43739/62500)⟩, ⟨areaIndex (0,3,5),true,(698949/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(71757/500000)⟩, ⟨areaIndex (1,5,7),true,(117761/1000000)⟩, ⟨areaIndex (0,2,7),true,(192981/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(101797/1000000)⟩, ⟨areaIndex (0,5,8),true,(273009/1000000)⟩, ⟨areaIndex (2,7,8),false,(119663/500000)⟩,
   ⟨areaIndex (2,7,9),true,(150847/1000000)⟩, ⟨areaIndex (2,4,7),true,(45309/200000)⟩, ⟨areaIndex (2,3,7),true,(123327/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[42, 276],⟨areaIndex (2,4,5),true,(700477/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 301, 43],⟨areaIndex (0,2,8),true,(24163/62500)⟩⟩,
   .regular ⟨.polynomial 33,[306, 304, 22],⟨areaIndex (0,3,4),true,(160059/500000)⟩⟩, .regular ⟨.polynomial 34,[304, 10, 9],⟨areaIndex (0,4,5),true,(233903/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 296, 45],⟨areaIndex (1,5,8),true,(15493/50000)⟩⟩, .regular ⟨.polynomial 36,[291, 14, 279],⟨areaIndex (2,5,9),true,(336847/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[285, 9, 279],⟨areaIndex (3,5,9),true,(164757/500000)⟩⟩, .regular ⟨.polynomial 57,[321, 7, 29, 56, 36],⟨areaIndex (1,2,5),true,(26933/200000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 297, 304, 8, 251],⟨areaIndex (1,2,3),true,(27023/250000)⟩⟩, .regular ⟨.polynomial 60,[1, 57, 305, 8, 252],⟨areaIndex (1,2,4),true,(111401/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[301, 4, 299, 9, 220],⟨areaIndex (2,4,9),true,(28951/250000)⟩⟩, .regular ⟨.polynomial 41,[2, 4, 12, 300, 221],⟨areaIndex (1,3,9),true,(55513/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(55513/500000)⟩, ⟨areaIndex (2,4,9),true,(28951/250000)⟩, ⟨areaIndex (1,2,4),true,(111401/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(27023/250000)⟩, ⟨areaIndex (1,2,5),true,(26933/200000)⟩, ⟨areaIndex (3,5,9),true,(164757/500000)⟩,
   ⟨areaIndex (2,5,9),true,(336847/1000000)⟩, ⟨areaIndex (1,5,8),true,(15493/50000)⟩, ⟨areaIndex (0,4,5),true,(233903/500000)⟩,
   ⟨areaIndex (0,3,4),true,(160059/500000)⟩, ⟨areaIndex (0,2,8),true,(24163/62500)⟩, ⟨areaIndex (2,4,5),true,(700477/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 58,[34, 36, 14, 298, 222],⟨areaIndex (0,5,7),true,(27719/125000)⟩⟩, .regular ⟨.polynomial 8,[35, 292, 15, 38, 223],⟨areaIndex (0,5,8),true,(34171/125000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 293, 39, 297, 224],⟨areaIndex (4,5,8),true,(50919/500000)⟩⟩, .regular ⟨.polynomial 61,[7, 317, 301, 46, 34, 11, 281],⟨areaIndex (1,5,7),true,(11877/100000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 317, 308, 324, 32, 318, 286],⟨areaIndex (2,7,8),true,(50409/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 318, 309, 13, 12, 319, 287],⟨areaIndex (5,7,8),true,(24943/250000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 319, 297, 326, 43, 15, 278],⟨areaIndex (2,3,8),true,(288747/1000000)⟩⟩, .regular ⟨.polynomial 47,[311, 41, 319, 11, 49, 305, 33],⟨areaIndex (0,1,7),true,(24361/125000)⟩⟩,
   .regular ⟨.polynomial 48,[296, 12, 312, 19, 57, 306, 34],⟨areaIndex (1,4,7),true,(198759/1000000)⟩⟩, .regular ⟨.polynomial 14,[52, 300, 322, 22, 51, 304, 283],⟨areaIndex (1,4,8),true,(20621/125000)⟩⟩,
   .regular ⟨.polynomial 15,[330, 301, 323, 22, 20, 305, 284],⟨areaIndex (2,4,8),true,(37787/200000)⟩⟩, .regular ⟨.polynomial 50,[337, 297, 319, 10, 57, 309, 35],⟨areaIndex (0,2,9),true,(110153/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(110153/1000000)⟩, ⟨areaIndex (2,4,8),true,(37787/200000)⟩, ⟨areaIndex (1,4,8),true,(20621/125000)⟩,
   ⟨areaIndex (1,4,7),true,(198759/1000000)⟩, ⟨areaIndex (0,1,7),true,(24361/125000)⟩, ⟨areaIndex (2,3,8),true,(288747/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(24943/250000)⟩, ⟨areaIndex (2,7,8),true,(50409/500000)⟩, ⟨areaIndex (1,5,7),true,(11877/100000)⟩,
   ⟨areaIndex (4,5,8),true,(50919/500000)⟩, ⟨areaIndex (0,5,8),true,(34171/125000)⟩, ⟨areaIndex (0,5,7),true,(27719/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[338, 296, 320, 324, 0, 316, 32],⟨areaIndex (0,1,9),true,(57541/500000)⟩⟩, .regular ⟨.polynomial 17,[320, 7, 308, 317, 26, 301, 276],⟨areaIndex (3,7,8),true,(10011/100000)⟩⟩,
   .regular ⟨.polynomial 18,[295, 28, 279],⟨areaIndex (0,1,3),false,(810377/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 329, 6],⟨areaIndex (0,1,4),true,(486647/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[58, 14, 43],⟨areaIndex (0,1,5),true,(24429/250000)⟩⟩, .regular ⟨.polynomial 52,[9, 329, 321],⟨areaIndex (0,1,8),true,(47611/125000)⟩⟩,
   .regular ⟨.polynomial 53,[296, 27, 51],⟨areaIndex (0,2,3),false,(86139/100000)⟩⟩, .regular ⟨.polynomial 20,[335, 331, 5],⟨areaIndex (0,3,8),true,(28611/100000)⟩⟩,
   .regular ⟨.polynomial 21,[333, 18, 17],⟨areaIndex (0,4,5),true,(234103/500000)⟩⟩, .regular ⟨.polynomial 63,[17, 325, 15],⟨areaIndex (1,5,8),true,(155771/500000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 52, 308],⟨areaIndex (1,5,9),true,(87111/250000)⟩⟩, .regular ⟨.polynomial 22,[321, 18, 17],⟨areaIndex (2,5,8),true,(29359/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(29359/100000)⟩, ⟨areaIndex (1,5,9),true,(87111/250000)⟩, ⟨areaIndex (1,5,8),true,(155771/500000)⟩,
   ⟨areaIndex (0,4,5),true,(234103/500000)⟩, ⟨areaIndex (0,3,8),true,(28611/100000)⟩, ⟨areaIndex (0,2,3),false,(86139/100000)⟩,
   ⟨areaIndex (0,1,8),true,(47611/125000)⟩, ⟨areaIndex (0,1,5),true,(24429/250000)⟩, ⟨areaIndex (0,1,4),true,(486647/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(810377/1000000)⟩, ⟨areaIndex (3,7,8),true,(10011/100000)⟩, ⟨areaIndex (0,1,9),true,(57541/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[315, 10, 18],⟨areaIndex (3,5,7),true,(146441/500000)⟩⟩, .regular ⟨.polynomial 25,[22, 313, 19],⟨areaIndex (4,5,7),true,(29461/100000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(234103/500000)⟩⟩, .regular ⟨.polynomial 55,[38],⟨areaIndex (2,3,4),false,(299523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[57, 332, 340, 20, 37, 335, 322],⟨areaIndex (3,4,7),true,(26847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[303, 4, 28, 345, 355, 32, 33],⟨areaIndex (1,2,7),true,(20241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[304, 5, 29, 346, 17, 30, 7],⟨areaIndex (1,7,9),true,(68731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[305, 322, 29, 11, 16, 312],⟨areaIndex (0,1,8),false,(1969/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[306, 323, 30, 12, 358, 35, 36],⟨areaIndex (1,2,8),true,(111231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[307, 324, 31, 13, 16, 298],⟨areaIndex (1,5,8),false,(27667/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[308, 325, 32, 14, 7, 256],⟨areaIndex (2,5,8),false,(233423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[309, 326, 33, 15, 23, 336, 41],⟨areaIndex (2,8,9),true,(544/3125)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(544/3125)⟩, ⟨areaIndex (2,5,8),false,(233423/500000)⟩, ⟨areaIndex (1,5,8),false,(27667/50000)⟩,
   ⟨areaIndex (1,2,8),true,(111231/1000000)⟩, ⟨areaIndex (0,1,8),false,(1969/3125)⟩, ⟨areaIndex (1,7,9),true,(68731/500000)⟩,
   ⟨areaIndex (1,2,7),true,(20241/200000)⟩, ⟨areaIndex (3,4,7),true,(26847/200000)⟩, ⟨areaIndex (2,3,4),false,(299523/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(234103/500000)⟩, ⟨areaIndex (4,5,7),true,(29461/100000)⟩, ⟨areaIndex (3,5,7),true,(146441/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 30, 340, 32, 2],⟨areaIndex (1,5,7),false,(45071/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 31, 341, 33, 40, 49, 30],⟨areaIndex (2,3,7),true,(123801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 32, 342, 34, 40, 49, 27],⟨areaIndex (2,4,7),true,(227049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 33, 343, 35, 347, 45, 3],⟨areaIndex (2,7,9),true,(75693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[262, 15, 338, 2, 33, 5],⟨areaIndex (2,7,8),false,(238621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[263, 332, 17, 34, 14, 55],⟨areaIndex (0,5,8),true,(274253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[264, 333, 18, 35, 53, 337],⟨areaIndex (4,5,8),true,(101927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[300, 17, 341, 4, 363, 16],⟨areaIndex (0,2,7),true,(193797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[301, 1, 20, 33, 345, 337, 49],⟨areaIndex (3,8,9),true,(17961/125000)⟩⟩, .regular ⟨.polynomial 56,[357, 39],⟨areaIndex (0,3,5),true,(349811/500000)⟩⟩,
   .regular ⟨.polynomial 29,[350, 32],⟨areaIndex (1,3,5),true,(17499/25000)⟩⟩, .regular ⟨.polynomial 30,[42, 33],⟨areaIndex (2,3,5),true,(353889/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(353889/500000)⟩, ⟨areaIndex (1,3,5),true,(17499/25000)⟩, ⟨areaIndex (0,3,5),true,(349811/500000)⟩,
   ⟨areaIndex (3,8,9),true,(17961/125000)⟩, ⟨areaIndex (0,2,7),true,(193797/1000000)⟩, ⟨areaIndex (4,5,8),true,(101927/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(274253/1000000)⟩, ⟨areaIndex (2,7,8),false,(238621/1000000)⟩, ⟨areaIndex (2,7,9),true,(75693/500000)⟩,
   ⟨areaIndex (2,4,7),true,(227049/1000000)⟩, ⟨areaIndex (2,3,7),true,(123801/500000)⟩, ⟨areaIndex (1,5,7),false,(45071/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[43, 336],⟨areaIndex (2,4,5),true,(175167/250000)⟩⟩, .regular ⟨.polynomial 32,[5, 361, 44],⟨areaIndex (0,2,8),true,(77523/200000)⟩⟩,
   .regular ⟨.polynomial 33,[366, 364, 21],⟨areaIndex (0,3,4),true,(64047/200000)⟩⟩, .regular ⟨.polynomial 34,[364, 9, 8],⟨areaIndex (0,4,5),true,(23459/50000)⟩⟩,
   .regular ⟨.polynomial 36,[350, 12, 338],⟨areaIndex (2,5,9),true,(168693/500000)⟩⟩, .regular ⟨.polynomial 37,[344, 8, 338],⟨areaIndex (3,5,9),true,(41211/125000)⟩⟩,
   .regular ⟨.polynomial 57,[380, 6, 27, 57, 35],⟨areaIndex (1,2,5),true,(2112/15625)⟩⟩, .regular ⟨.polynomial 3,[0, 356, 363, 7, 310],⟨areaIndex (1,2,3),true,(54099/500000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 57, 364, 7, 311],⟨areaIndex (1,2,4),true,(5577/50000)⟩⟩, .regular ⟨.polynomial 4,[360, 4, 358, 8, 279],⟨areaIndex (2,4,9),true,(57947/500000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 4, 11, 359, 280],⟨areaIndex (1,3,9),true,(1111/10000)⟩⟩, .regular ⟨.polynomial 58,[32, 34, 13, 357, 281],⟨areaIndex (0,5,7),true,(111463/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(111463/500000)⟩, ⟨areaIndex (1,3,9),true,(1111/10000)⟩, ⟨areaIndex (2,4,9),true,(57947/500000)⟩,
   ⟨areaIndex (1,2,4),true,(5577/50000)⟩, ⟨areaIndex (1,2,3),true,(54099/500000)⟩, ⟨areaIndex (1,2,5),true,(2112/15625)⟩,
   ⟨areaIndex (3,5,9),true,(41211/125000)⟩, ⟨areaIndex (2,5,9),true,(168693/500000)⟩, ⟨areaIndex (0,4,5),true,(23459/50000)⟩,
   ⟨areaIndex (0,3,4),true,(64047/200000)⟩, ⟨areaIndex (0,2,8),true,(77523/200000)⟩, ⟨areaIndex (2,4,5),true,(175167/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 8,[33, 351, 14, 36, 282],⟨areaIndex (0,5,8),true,(27447/100000)⟩⟩, .regular ⟨.polynomial 10,[12, 352, 37, 356, 283],⟨areaIndex (4,5,8),true,(101947/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 376, 360, 46, 32, 10, 340],⟨areaIndex (1,5,7),true,(59729/500000)⟩⟩, .regular ⟨.polynomial 12,[33, 376, 367, 383, 30, 377, 345],⟨areaIndex (2,7,8),true,(20177/200000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 377, 368, 12, 42, 378, 346],⟨areaIndex (5,7,8),true,(100189/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 378, 356, 385, 41, 14, 337],⟨areaIndex (2,3,8),true,(289187/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[370, 39, 378, 11, 48, 364, 31],⟨areaIndex (0,1,7),true,(98037/500000)⟩⟩, .regular ⟨.polynomial 48,[355, 12, 371, 18, 57, 365, 32],⟨areaIndex (1,4,7),true,(199369/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 359, 381, 21, 50, 363, 342],⟨areaIndex (1,4,8),true,(165629/1000000)⟩⟩, .regular ⟨.polynomial 15,[389, 360, 382, 21, 19, 364, 343],⟨areaIndex (2,4,8),true,(47269/250000)⟩⟩,
   .regular ⟨.polynomial 50,[396, 356, 378, 10, 57, 368, 33],⟨areaIndex (0,2,9),true,(1737/15625)⟩⟩, .regular ⟨.polynomial 51,[397, 355, 379, 383, 0, 375, 30],⟨areaIndex (0,1,9),true,(57909/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(57909/500000)⟩, ⟨areaIndex (0,2,9),true,(1737/15625)⟩, ⟨areaIndex (2,4,8),true,(47269/250000)⟩,
   ⟨areaIndex (1,4,8),true,(165629/1000000)⟩, ⟨areaIndex (1,4,7),true,(199369/1000000)⟩, ⟨areaIndex (0,1,7),true,(98037/500000)⟩,
   ⟨areaIndex (2,3,8),true,(289187/1000000)⟩, ⟨areaIndex (5,7,8),true,(100189/1000000)⟩, ⟨areaIndex (2,7,8),true,(20177/200000)⟩,
   ⟨areaIndex (1,5,7),true,(59729/500000)⟩, ⟨areaIndex (4,5,8),true,(101947/1000000)⟩, ⟨areaIndex (0,5,8),true,(27447/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 17,[379, 7, 367, 376, 25, 360, 335],⟨areaIndex (3,7,8),true,(100193/1000000)⟩⟩, .regular ⟨.polynomial 18,[354, 27, 338],⟨areaIndex (0,1,3),false,(101213/125000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 388, 6],⟨areaIndex (0,1,4),true,(488443/1000000)⟩⟩, .regular ⟨.polynomial 62,[57, 14, 41],⟨areaIndex (0,1,5),true,(51009/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 388, 380],⟨areaIndex (0,1,8),true,(191037/500000)⟩⟩, .regular ⟨.polynomial 53,[355, 26, 49],⟨areaIndex (0,2,3),false,(172173/200000)⟩⟩,
   .regular ⟨.polynomial 20,[394, 390, 5],⟨areaIndex (0,3,8),true,(286193/1000000)⟩⟩, .regular ⟨.polynomial 21,[392, 18, 17],⟨areaIndex (0,4,5),true,(469417/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 384, 15],⟨areaIndex (1,5,8),true,(312647/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 50, 367],⟨areaIndex (1,5,9),true,(2187/6250)⟩⟩,
   .regular ⟨.polynomial 22,[380, 18, 17],⟨areaIndex (2,5,8),true,(147037/500000)⟩⟩, .regular ⟨.polynomial 23,[374, 10, 18],⟨areaIndex (3,5,7),true,(146691/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(146691/500000)⟩, ⟨areaIndex (2,5,8),true,(147037/500000)⟩, ⟨areaIndex (1,5,9),true,(2187/6250)⟩,
   ⟨areaIndex (1,5,8),true,(312647/1000000)⟩, ⟨areaIndex (0,4,5),true,(469417/1000000)⟩, ⟨areaIndex (0,3,8),true,(286193/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(172173/200000)⟩, ⟨areaIndex (0,1,8),true,(191037/500000)⟩, ⟨areaIndex (0,1,5),true,(51009/500000)⟩,
   ⟨areaIndex (0,1,4),true,(488443/1000000)⟩, ⟨areaIndex (0,1,3),false,(101213/125000)⟩, ⟨areaIndex (3,7,8),true,(100193/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[22, 372, 19],⟨areaIndex (4,5,7),true,(9223/31250)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(469417/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[37],⟨areaIndex (2,3,4),false,(74833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[55, 391, 399, 20, 36, 394, 381],⟨areaIndex (3,4,7),true,(16787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[362, 4, 28, 404, 414, 32, 33],⟨areaIndex (1,2,7),true,(20261/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[363, 5, 29, 405, 17, 30, 7],⟨areaIndex (1,7,9),true,(137907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[364, 381, 29, 11, 16, 371],⟨areaIndex (0,1,8),false,(629669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[365, 382, 30, 12, 15, 356],⟨areaIndex (1,5,8),false,(69099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[366, 383, 31, 13, 6, 314],⟨areaIndex (2,5,8),false,(466633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[367, 384, 32, 14, 22, 394, 40],⟨areaIndex (2,8,9),true,(87193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 29, 398, 31, 2],⟨areaIndex (1,5,7),false,(359603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 30, 399, 32, 39, 47, 29],⟨areaIndex (2,3,7),true,(248181/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(248181/1000000)⟩, ⟨areaIndex (1,5,7),false,(359603/1000000)⟩, ⟨areaIndex (2,8,9),true,(87193/500000)⟩,
   ⟨areaIndex (2,5,8),false,(466633/1000000)⟩, ⟨areaIndex (1,5,8),false,(69099/125000)⟩, ⟨areaIndex (0,1,8),false,(629669/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(137907/1000000)⟩, ⟨areaIndex (1,2,7),true,(20261/200000)⟩, ⟨areaIndex (3,4,7),true,(16787/125000)⟩,
   ⟨areaIndex (2,3,4),false,(74833/250000)⟩, ⟨areaIndex (0,2,5),true,(469417/1000000)⟩, ⟨areaIndex (4,5,7),true,(9223/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 31, 400, 33, 39, 47, 26],⟨areaIndex (2,4,7),true,(14213/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 32, 401, 34, 405, 44, 3],⟨areaIndex (2,7,9),true,(75851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[320, 14, 396, 2, 32, 5],⟨areaIndex (2,7,8),false,(59549/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[321, 390, 16, 33, 13, 53],⟨areaIndex (0,5,8),true,(34371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[322, 391, 17, 34, 51, 395],⟨areaIndex (4,5,8),true,(25499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[358, 16, 399, 4, 421, 15],⟨areaIndex (0,2,7),true,(1943/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[359, 1, 19, 32, 403, 395, 48],⟨areaIndex (3,8,9),true,(143763/1000000)⟩⟩, .regular ⟨.polynomial 56,[415, 38],⟨areaIndex (0,3,5),true,(700039/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[408, 31],⟨areaIndex (1,3,5),true,(700043/1000000)⟩⟩, .regular ⟨.polynomial 30,[41, 32],⟨areaIndex (2,3,5),true,(88491/125000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 394],⟨areaIndex (2,4,5),true,(140147/200000)⟩⟩, .regular ⟨.polynomial 32,[5, 419, 43],⟨areaIndex (0,2,8),true,(77637/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(77637/200000)⟩, ⟨areaIndex (2,4,5),true,(140147/200000)⟩, ⟨areaIndex (2,3,5),true,(88491/125000)⟩,
   ⟨areaIndex (1,3,5),true,(700043/1000000)⟩, ⟨areaIndex (0,3,5),true,(700039/1000000)⟩, ⟨areaIndex (3,8,9),true,(143763/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1943/10000)⟩, ⟨areaIndex (4,5,8),true,(25499/250000)⟩, ⟨areaIndex (0,5,8),true,(34371/125000)⟩,
   ⟨areaIndex (2,7,8),false,(59549/250000)⟩, ⟨areaIndex (2,7,9),true,(75851/500000)⟩, ⟨areaIndex (2,4,7),true,(14213/62500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 33,[424, 422, 20],⟨areaIndex (0,3,4),true,(40037/125000)⟩⟩, .regular ⟨.polynomial 34,[422, 9, 8],⟨areaIndex (0,4,5),true,(117491/250000)⟩⟩,
   .regular ⟨.polynomial 36,[408, 12, 396],⟨areaIndex (2,5,9),true,(168851/500000)⟩⟩, .regular ⟨.polynomial 37,[402, 8, 396],⟨areaIndex (3,5,9),true,(329763/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[438, 6, 26, 56, 34],⟨areaIndex (1,2,5),true,(33869/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 414, 421, 7, 368],⟨areaIndex (1,2,3),true,(108257/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 56, 422, 7, 369],⟨areaIndex (1,2,4),true,(22323/200000)⟩⟩, .regular ⟨.polynomial 4,[418, 4, 416, 8, 337],⟨areaIndex (2,4,9),true,(57971/500000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 4, 11, 417, 338],⟨areaIndex (1,3,9),true,(111139/1000000)⟩⟩, .regular ⟨.polynomial 58,[31, 33, 13, 415, 339],⟨areaIndex (0,5,7),true,(111809/500000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 409, 14, 35, 340],⟨areaIndex (0,5,8),true,(275103/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 410, 36, 414, 341],⟨areaIndex (4,5,8),true,(102003/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(102003/1000000)⟩, ⟨areaIndex (0,5,8),true,(275103/1000000)⟩, ⟨areaIndex (0,5,7),true,(111809/500000)⟩,
   ⟨areaIndex (1,3,9),true,(111139/1000000)⟩, ⟨areaIndex (2,4,9),true,(57971/500000)⟩, ⟨areaIndex (1,2,4),true,(22323/200000)⟩,
   ⟨areaIndex (1,2,3),true,(108257/1000000)⟩, ⟨areaIndex (1,2,5),true,(33869/250000)⟩, ⟨areaIndex (3,5,9),true,(329763/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(168851/500000)⟩, ⟨areaIndex (0,4,5),true,(117491/250000)⟩, ⟨areaIndex (0,3,4),true,(40037/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[7, 434, 418, 45, 31, 10, 398],⟨areaIndex (1,5,7),true,(7489/62500)⟩⟩, .regular ⟨.polynomial 43,[0, 434, 425, 11, 40, 435, 403],⟨areaIndex (5,7,8),true,(2511/25000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 435, 413, 442, 39, 13, 394],⟨areaIndex (2,3,8),true,(72357/250000)⟩⟩, .regular ⟨.polynomial 47,[427, 37, 435, 10, 46, 421, 30],⟨areaIndex (0,1,7),true,(98351/500000)⟩⟩,
   .regular ⟨.polynomial 48,[412, 11, 428, 17, 55, 422, 31],⟨areaIndex (1,4,7),true,(99833/500000)⟩⟩, .regular ⟨.polynomial 14,[50, 416, 438, 20, 48, 420, 399],⟨areaIndex (1,4,8),true,(165953/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[446, 417, 439, 20, 18, 421, 400],⟨areaIndex (2,4,8),true,(5911/31250)⟩⟩, .regular ⟨.polynomial 50,[453, 413, 435, 9, 55, 425, 32],⟨areaIndex (0,2,9),true,(22367/200000)⟩⟩,
   .regular ⟨.polynomial 51,[454, 412, 436, 440, 0, 432, 29],⟨areaIndex (0,1,9),true,(23257/200000)⟩⟩, .regular ⟨.polynomial 64,[14, 7, 22, 433, 16, 417, 392],⟨areaIndex (2,7,8),true,(10093/100000)⟩⟩,
   .regular ⟨.polynomial 17,[437, 8, 425, 434, 25, 418, 393],⟨areaIndex (3,7,8),true,(100243/1000000)⟩⟩, .regular ⟨.polynomial 18,[412, 27, 396],⟨areaIndex (0,1,3),false,(809287/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(809287/1000000)⟩, ⟨areaIndex (3,7,8),true,(100243/1000000)⟩, ⟨areaIndex (2,7,8),true,(10093/100000)⟩,
   ⟨areaIndex (0,1,9),true,(23257/200000)⟩, ⟨areaIndex (0,2,9),true,(22367/200000)⟩, ⟨areaIndex (2,4,8),true,(5911/31250)⟩,
   ⟨areaIndex (1,4,8),true,(165953/1000000)⟩, ⟨areaIndex (1,4,7),true,(99833/500000)⟩, ⟨areaIndex (0,1,7),true,(98351/500000)⟩,
   ⟨areaIndex (2,3,8),true,(72357/250000)⟩, ⟨areaIndex (5,7,8),true,(2511/25000)⟩, ⟨areaIndex (1,5,7),true,(7489/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 59,[8, 446, 7],⟨areaIndex (0,1,4),true,(61171/125000)⟩⟩, .regular ⟨.polynomial 62,[56, 14, 41],⟨areaIndex (0,1,5),true,(20877/200000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 446, 438],⟨areaIndex (0,1,8),true,(191351/500000)⟩⟩, .regular ⟨.polynomial 53,[413, 26, 48],⟨areaIndex (0,2,3),false,(860613/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[452, 448, 5],⟨areaIndex (0,3,8),true,(286243/1000000)⟩⟩, .regular ⟨.polynomial 21,[450, 18, 17],⟨areaIndex (0,4,5),true,(235053/500000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 442, 16],⟨areaIndex (1,5,8),true,(19579/62500)⟩⟩, .regular ⟨.polynomial 54,[18, 49, 425],⟨areaIndex (1,5,9),true,(350731/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[438, 10, 18],⟨areaIndex (2,5,8),true,(29437/100000)⟩⟩, .regular ⟨.polynomial 23,[432, 10, 19],⟨areaIndex (3,5,7),true,(293683/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 430, 20],⟨areaIndex (4,5,7),true,(295443/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(235053/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(235053/500000)⟩, ⟨areaIndex (4,5,7),true,(295443/1000000)⟩, ⟨areaIndex (3,5,7),true,(293683/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(29437/100000)⟩, ⟨areaIndex (1,5,9),true,(350731/1000000)⟩, ⟨areaIndex (1,5,8),true,(19579/62500)⟩,
   ⟨areaIndex (0,4,5),true,(235053/500000)⟩, ⟨areaIndex (0,3,8),true,(286243/1000000)⟩, ⟨areaIndex (0,2,3),false,(860613/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(191351/500000)⟩, ⟨areaIndex (0,1,5),true,(20877/200000)⟩, ⟨areaIndex (0,1,4),true,(61171/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[37],⟨areaIndex (2,3,4),false,(59853/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[54, 449, 457, 21, 36, 452, 439],⟨areaIndex (3,4,7),true,(33583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[420, 4, 28, 462, 472, 32, 33],⟨areaIndex (1,2,7),true,(25341/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[421, 5, 29, 463, 18, 30, 7],⟨areaIndex (1,7,9),true,(34543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[422, 439, 29, 11, 16, 429],⟨areaIndex (0,1,8),false,(78677/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[423, 440, 30, 12, 15, 414],⟨areaIndex (1,5,8),false,(276243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[424, 441, 31, 13, 6, 372],⟨areaIndex (2,5,8),false,(466509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[425, 442, 32, 14, 23, 452, 40],⟨areaIndex (2,8,9),true,(174573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 30, 456, 31, 2],⟨areaIndex (1,5,7),false,(179523/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 31, 457, 32, 39, 47, 30],⟨areaIndex (2,3,7),true,(62123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 32, 458, 33, 39, 47, 27],⟨areaIndex (2,4,7),true,(227597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 33, 459, 34, 463, 44, 3],⟨areaIndex (2,7,9),true,(75941/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(75941/500000)⟩, ⟨areaIndex (2,4,7),true,(227597/1000000)⟩, ⟨areaIndex (2,3,7),true,(62123/250000)⟩,
   ⟨areaIndex (1,5,7),false,(179523/500000)⟩, ⟨areaIndex (2,8,9),true,(174573/1000000)⟩, ⟨areaIndex (2,5,8),false,(466509/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(276243/500000)⟩, ⟨areaIndex (0,1,8),false,(78677/125000)⟩, ⟨areaIndex (1,7,9),true,(34543/250000)⟩,
   ⟨areaIndex (1,2,7),true,(25341/250000)⟩, ⟨areaIndex (3,4,7),true,(33583/250000)⟩, ⟨areaIndex (2,3,4),false,(59853/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[378, 14, 454, 2, 33, 5],⟨areaIndex (2,7,8),false,(47589/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[379, 448, 16, 34, 13, 53],⟨areaIndex (0,5,8),true,(137701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[380, 449, 17, 35, 51, 453],⟨areaIndex (4,5,8),true,(102033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[416, 16, 457, 4, 479, 15],⟨areaIndex (0,2,7),true,(194579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[417, 1, 19, 33, 461, 453, 48],⟨areaIndex (3,8,9),true,(719/5000)⟩⟩, .regular ⟨.polynomial 56,[473, 39],⟨areaIndex (0,3,5),true,(70029/100000)⟩⟩,
   .regular ⟨.polynomial 29,[466, 31],⟨areaIndex (1,3,5),true,(700093/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 32],⟨areaIndex (2,3,5),true,(708023/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 452],⟨areaIndex (2,4,5),true,(35039/50000)⟩⟩, .regular ⟨.polynomial 32,[5, 477, 35],⟨areaIndex (0,2,8),true,(388509/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[482, 480, 20],⟨areaIndex (0,3,4),true,(80083/250000)⟩⟩, .regular ⟨.polynomial 34,[480, 9, 8],⟨areaIndex (0,4,5),true,(94087/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(94087/200000)⟩, ⟨areaIndex (0,3,4),true,(80083/250000)⟩, ⟨areaIndex (0,2,8),true,(388509/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(35039/50000)⟩, ⟨areaIndex (2,3,5),true,(708023/1000000)⟩, ⟨areaIndex (1,3,5),true,(700093/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(70029/100000)⟩, ⟨areaIndex (3,8,9),true,(719/5000)⟩, ⟨areaIndex (0,2,7),true,(194579/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102033/1000000)⟩, ⟨areaIndex (0,5,8),true,(137701/500000)⟩, ⟨areaIndex (2,7,8),false,(47589/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[466, 12, 454],⟨areaIndex (2,5,9),true,(168941/500000)⟩⟩, .regular ⟨.polynomial 37,[460, 8, 454],⟨areaIndex (3,5,9),true,(1649/5000)⟩⟩,
   .regular ⟨.polynomial 57,[496, 6, 26, 56, 34],⟨areaIndex (1,2,5),true,(27129/200000)⟩⟩, .regular ⟨.polynomial 3,[0, 472, 479, 7, 426],⟨areaIndex (1,2,3),true,(108291/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 56, 480, 7, 427],⟨areaIndex (1,2,4),true,(13957/125000)⟩⟩, .regular ⟨.polynomial 4,[476, 4, 474, 8, 395],⟨areaIndex (2,4,9),true,(11597/100000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 4, 11, 475, 396],⟨areaIndex (1,3,9),true,(2779/25000)⟩⟩, .regular ⟨.polynomial 58,[31, 33, 13, 473, 397],⟨areaIndex (0,5,7),true,(224023/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 467, 14, 35, 398],⟨areaIndex (0,5,8),true,(68871/250000)⟩⟩, .regular ⟨.polynomial 10,[12, 468, 36, 472, 399],⟨areaIndex (4,5,8),true,(51019/500000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 492, 476, 45, 31, 10, 456],⟨areaIndex (1,5,7),true,(4801/40000)⟩⟩, .regular ⟨.polynomial 43,[0, 492, 483, 11, 40, 493, 461],⟨areaIndex (5,7,8),true,(12573/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(12573/125000)⟩, ⟨areaIndex (1,5,7),true,(4801/40000)⟩, ⟨areaIndex (4,5,8),true,(51019/500000)⟩,
   ⟨areaIndex (0,5,8),true,(68871/250000)⟩, ⟨areaIndex (0,5,7),true,(224023/1000000)⟩, ⟨areaIndex (1,3,9),true,(2779/25000)⟩,
   ⟨areaIndex (2,4,9),true,(11597/100000)⟩, ⟨areaIndex (1,2,4),true,(13957/125000)⟩, ⟨areaIndex (1,2,3),true,(108291/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(27129/200000)⟩, ⟨areaIndex (3,5,9),true,(1649/5000)⟩, ⟨areaIndex (2,5,9),true,(168941/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 13,[16, 493, 471, 500, 39, 13, 452],⟨areaIndex (2,3,8),true,(11583/40000)⟩⟩, .regular ⟨.polynomial 47,[485, 37, 493, 10, 46, 479, 30],⟨areaIndex (0,1,7),true,(197051/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[470, 11, 486, 17, 56, 480, 31],⟨areaIndex (1,4,7),true,(199827/1000000)⟩⟩, .regular ⟨.polynomial 14,[50, 474, 496, 20, 48, 478, 457],⟨areaIndex (1,4,8),true,(166123/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[504, 475, 497, 20, 18, 479, 458],⟨areaIndex (2,4,8),true,(189197/1000000)⟩⟩, .regular ⟨.polynomial 50,[511, 471, 493, 9, 56, 483, 32],⟨areaIndex (0,2,9),true,(22447/200000)⟩⟩,
   .regular ⟨.polynomial 51,[512, 470, 494, 498, 0, 490, 29],⟨areaIndex (0,1,9),true,(29141/250000)⟩⟩, .regular ⟨.polynomial 64,[14, 7, 22, 491, 16, 475, 450],⟨areaIndex (2,7,8),true,(6311/62500)⟩⟩,
   .regular ⟨.polynomial 17,[495, 8, 483, 492, 25, 476, 451],⟨areaIndex (3,7,8),true,(6267/62500)⟩⟩, .regular ⟨.polynomial 18,[470, 27, 454],⟨areaIndex (0,1,3),false,(202259/250000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 504, 7],⟨areaIndex (0,1,4),true,(244939/500000)⟩⟩, .regular ⟨.polynomial 62,[56, 14, 41],⟨areaIndex (0,1,5),true,(1057/10000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(1057/10000)⟩, ⟨areaIndex (0,1,4),true,(244939/500000)⟩, ⟨areaIndex (0,1,3),false,(202259/250000)⟩,
   ⟨areaIndex (3,7,8),true,(6267/62500)⟩, ⟨areaIndex (2,7,8),true,(6311/62500)⟩, ⟨areaIndex (0,1,9),true,(29141/250000)⟩,
   ⟨areaIndex (0,2,9),true,(22447/200000)⟩, ⟨areaIndex (2,4,8),true,(189197/1000000)⟩, ⟨areaIndex (1,4,8),true,(166123/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(199827/1000000)⟩, ⟨areaIndex (0,1,7),true,(197051/1000000)⟩, ⟨areaIndex (2,3,8),true,(11583/40000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[10, 504, 496],⟨areaIndex (0,1,8),true,(383051/1000000)⟩⟩, .regular ⟨.polynomial 53,[471, 26, 48],⟨areaIndex (0,2,3),false,(86051/100000)⟩⟩,
   .regular ⟨.polynomial 20,[510, 506, 5],⟨areaIndex (0,3,8),true,(4473/15625)⟩⟩, .regular ⟨.polynomial 21,[508, 18, 17],⟨areaIndex (0,4,5),true,(235261/500000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 500, 16],⟨areaIndex (1,5,8),true,(313609/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 49, 483],⟨areaIndex (1,5,9),true,(351197/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[496, 10, 18],⟨areaIndex (2,5,8),true,(1841/6250)⟩⟩, .regular ⟨.polynomial 23,[490, 10, 19],⟨areaIndex (3,5,7),true,(9183/31250)⟩⟩,
   .regular ⟨.polynomial 25,[22, 488, 20],⟨areaIndex (4,5,7),true,(147811/500000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(235261/500000)⟩⟩,
   .regular ⟨.polynomial 55,[37],⟨areaIndex (2,3,4),false,(14961/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[54, 507, 515, 21, 36, 510, 497],⟨areaIndex (3,4,7),true,(67177/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(67177/500000)⟩, ⟨areaIndex (2,3,4),false,(14961/50000)⟩, ⟨areaIndex (0,2,5),true,(235261/500000)⟩,
   ⟨areaIndex (4,5,7),true,(147811/500000)⟩, ⟨areaIndex (3,5,7),true,(9183/31250)⟩, ⟨areaIndex (2,5,8),true,(1841/6250)⟩,
   ⟨areaIndex (1,5,9),true,(351197/1000000)⟩, ⟨areaIndex (1,5,8),true,(313609/1000000)⟩, ⟨areaIndex (0,4,5),true,(235261/500000)⟩,
   ⟨areaIndex (0,3,8),true,(4473/15625)⟩, ⟨areaIndex (0,2,3),false,(86051/100000)⟩, ⟨areaIndex (0,1,8),true,(383051/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[478, 4, 28, 520, 530, 32, 33],⟨areaIndex (1,2,7),true,(50699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[479, 5, 29, 521, 18, 30, 7],⟨areaIndex (1,7,9),true,(138327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[480, 497, 29, 11, 16, 487],⟨areaIndex (0,1,8),false,(629263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[481, 498, 30, 12, 15, 472],⟨areaIndex (1,5,8),false,(276157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[482, 499, 31, 13, 6, 430],⟨areaIndex (2,5,8),false,(93287/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[483, 500, 32, 14, 23, 510, 40],⟨areaIndex (2,8,9),true,(87341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 30, 514, 31, 2],⟨areaIndex (1,5,7),false,(35873/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 31, 515, 32, 39, 47, 30],⟨areaIndex (2,3,7),true,(24867/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 32, 516, 33, 39, 47, 27],⟨areaIndex (2,4,7),true,(28463/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 33, 517, 34, 521, 44, 3],⟨areaIndex (2,7,9),true,(9499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[436, 14, 512, 2, 33, 5],⟨areaIndex (2,7,8),false,(237799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[437, 506, 16, 34, 13, 53],⟨areaIndex (0,5,8),true,(275673/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(275673/1000000)⟩, ⟨areaIndex (2,7,8),false,(237799/1000000)⟩, ⟨areaIndex (2,7,9),true,(9499/62500)⟩,
   ⟨areaIndex (2,4,7),true,(28463/125000)⟩, ⟨areaIndex (2,3,7),true,(24867/100000)⟩, ⟨areaIndex (1,5,7),false,(35873/100000)⟩,
   ⟨areaIndex (2,8,9),true,(87341/500000)⟩, ⟨areaIndex (2,5,8),false,(93287/200000)⟩, ⟨areaIndex (1,5,8),false,(276157/500000)⟩,
   ⟨areaIndex (0,1,8),false,(629263/1000000)⟩, ⟨areaIndex (1,7,9),true,(138327/1000000)⟩, ⟨areaIndex (1,2,7),true,(50699/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[438, 507, 17, 35, 51, 511],⟨areaIndex (4,5,8),true,(51029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[474, 16, 515, 4, 537, 15],⟨areaIndex (0,2,7),true,(194743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[475, 1, 19, 33, 519, 511, 48],⟨areaIndex (3,8,9),true,(7191/50000)⟩⟩, .regular ⟨.polynomial 56,[531, 39],⟨areaIndex (0,3,5),true,(350217/500000)⟩⟩,
   .regular ⟨.polynomial 29,[524, 31],⟨areaIndex (1,3,5),true,(350061/500000)⟩⟩, .regular ⟨.polynomial 30,[33, 32],⟨areaIndex (2,3,5),true,(354049/500000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 510],⟨areaIndex (2,4,5),true,(350413/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 535, 35],⟨areaIndex (0,2,8),true,(388719/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[540, 538, 20],⟨areaIndex (0,3,4),true,(160177/500000)⟩⟩, .regular ⟨.polynomial 34,[538, 9, 8],⟨areaIndex (0,4,5),true,(470731/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[524, 12, 512],⟨areaIndex (2,5,9),true,(5281/15625)⟩⟩, .regular ⟨.polynomial 37,[518, 8, 512],⟨areaIndex (3,5,9),true,(16491/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(16491/50000)⟩, ⟨areaIndex (2,5,9),true,(5281/15625)⟩, ⟨areaIndex (0,4,5),true,(470731/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(160177/500000)⟩, ⟨areaIndex (0,2,8),true,(388719/1000000)⟩, ⟨areaIndex (2,4,5),true,(350413/500000)⟩,
   ⟨areaIndex (2,3,5),true,(354049/500000)⟩, ⟨areaIndex (1,3,5),true,(350061/500000)⟩, ⟨areaIndex (0,3,5),true,(350217/500000)⟩,
   ⟨areaIndex (3,8,9),true,(7191/50000)⟩, ⟨areaIndex (0,2,7),true,(194743/1000000)⟩, ⟨areaIndex (4,5,8),true,(51029/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 57,[554, 6, 26, 56, 34],⟨areaIndex (1,2,5),true,(6787/50000)⟩⟩, .regular ⟨.polynomial 3,[0, 530, 537, 7, 484],⟨areaIndex (1,2,3),true,(108313/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 56, 538, 7, 485],⟨areaIndex (1,2,4),true,(111683/1000000)⟩⟩, .regular ⟨.polynomial 4,[534, 4, 532, 8, 453],⟨areaIndex (2,4,9),true,(28997/250000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 4, 11, 533, 454],⟨areaIndex (1,3,9),true,(55587/500000)⟩⟩, .regular ⟨.polynomial 58,[31, 33, 13, 531, 455],⟨areaIndex (0,5,7),true,(112131/500000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 525, 14, 35, 456],⟨areaIndex (0,5,8),true,(6893/25000)⟩⟩, .regular ⟨.polynomial 10,[12, 526, 36, 530, 457],⟨areaIndex (4,5,8),true,(51031/500000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 550, 534, 45, 31, 10, 514],⟨areaIndex (1,5,7),true,(120141/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 550, 541, 11, 40, 551, 519],⟨areaIndex (5,7,8),true,(25167/250000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 551, 529, 558, 39, 13, 510],⟨areaIndex (2,3,8),true,(289671/1000000)⟩⟩, .regular ⟨.polynomial 47,[543, 37, 551, 10, 46, 537, 30],⟨areaIndex (0,1,7),true,(197253/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(197253/1000000)⟩, ⟨areaIndex (2,3,8),true,(289671/1000000)⟩, ⟨areaIndex (5,7,8),true,(25167/250000)⟩,
   ⟨areaIndex (1,5,7),true,(120141/1000000)⟩, ⟨areaIndex (4,5,8),true,(51031/500000)⟩, ⟨areaIndex (0,5,8),true,(6893/25000)⟩,
   ⟨areaIndex (0,5,7),true,(112131/500000)⟩, ⟨areaIndex (1,3,9),true,(55587/500000)⟩, ⟨areaIndex (2,4,9),true,(28997/250000)⟩,
   ⟨areaIndex (1,2,4),true,(111683/1000000)⟩, ⟨areaIndex (1,2,3),true,(108313/1000000)⟩, ⟨areaIndex (1,2,5),true,(6787/50000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 48,[528, 11, 544, 17, 56, 538, 31],⟨areaIndex (1,4,7),true,(2499/12500)⟩⟩, .regular ⟨.polynomial 14,[50, 532, 554, 20, 48, 536, 515],⟨areaIndex (1,4,8),true,(166217/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[562, 533, 555, 20, 18, 537, 516],⟨areaIndex (2,4,8),true,(189227/1000000)⟩⟩, .regular ⟨.polynomial 50,[569, 529, 551, 9, 56, 541, 32],⟨areaIndex (0,2,9),true,(28117/250000)⟩⟩,
   .regular ⟨.polynomial 51,[570, 528, 552, 556, 0, 548, 29],⟨areaIndex (0,1,9),true,(58363/500000)⟩⟩, .regular ⟨.polynomial 64,[14, 7, 22, 549, 16, 533, 508],⟨areaIndex (2,7,8),true,(25251/250000)⟩⟩,
   .regular ⟨.polynomial 17,[553, 8, 541, 550, 25, 534, 509],⟨areaIndex (3,7,8),true,(100289/1000000)⟩⟩, .regular ⟨.polynomial 18,[528, 27, 512],⟨areaIndex (0,1,3),false,(202223/250000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 562, 7],⟨areaIndex (0,1,4),true,(490173/1000000)⟩⟩, .regular ⟨.polynomial 62,[56, 14, 41],⟨areaIndex (0,1,5),true,(106457/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 562, 554],⟨areaIndex (0,1,8),true,(383253/1000000)⟩⟩, .regular ⟨.polynomial 53,[529, 26, 48],⟨areaIndex (0,2,3),false,(860443/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(860443/1000000)⟩, ⟨areaIndex (0,1,8),true,(383253/1000000)⟩, ⟨areaIndex (0,1,5),true,(106457/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(490173/1000000)⟩, ⟨areaIndex (0,1,3),false,(202223/250000)⟩, ⟨areaIndex (3,7,8),true,(100289/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25251/250000)⟩, ⟨areaIndex (0,1,9),true,(58363/500000)⟩, ⟨areaIndex (0,2,9),true,(28117/250000)⟩,
   ⟨areaIndex (2,4,8),true,(189227/1000000)⟩, ⟨areaIndex (1,4,8),true,(166217/1000000)⟩, ⟨areaIndex (1,4,7),true,(2499/12500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 20,[568, 564, 5],⟨areaIndex (0,3,8),true,(286289/1000000)⟩⟩, .regular ⟨.polynomial 21,[566, 18, 17],⟨areaIndex (0,4,5),true,(235391/500000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 558, 16],⟨areaIndex (1,5,8),true,(313809/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 49, 541],⟨areaIndex (1,5,9),true,(87867/250000)⟩⟩,
   .regular ⟨.polynomial 22,[554, 10, 18],⟨areaIndex (2,5,8),true,(18417/62500)⟩⟩, .regular ⟨.polynomial 23,[548, 10, 19],⟨areaIndex (3,5,7),true,(293957/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 546, 20],⟨areaIndex (4,5,7),true,(29573/100000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(235391/500000)⟩⟩,
   .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(145951/500000)⟩⟩, .regular ⟨.polynomial 55,[38],⟨areaIndex (2,3,4),false,(149587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[55, 566, 574, 22, 37, 569, 556],⟨areaIndex (3,4,7),true,(134367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[537, 5, 29, 579, 589, 33, 34],⟨areaIndex (1,2,7),true,(101417/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(101417/1000000)⟩, ⟨areaIndex (3,4,7),true,(134367/1000000)⟩, ⟨areaIndex (2,3,4),false,(149587/500000)⟩,
   ⟨areaIndex (3,4,5),false,(145951/500000)⟩, ⟨areaIndex (0,2,5),true,(235391/500000)⟩, ⟨areaIndex (4,5,7),true,(29573/100000)⟩,
   ⟨areaIndex (3,5,7),true,(293957/1000000)⟩, ⟨areaIndex (2,5,8),true,(18417/62500)⟩, ⟨areaIndex (1,5,9),true,(87867/250000)⟩,
   ⟨areaIndex (1,5,8),true,(313809/1000000)⟩, ⟨areaIndex (0,4,5),true,(235391/500000)⟩, ⟨areaIndex (0,3,8),true,(286289/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[538, 6, 30, 580, 19, 31, 8],⟨areaIndex (1,7,9),true,(138419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[539, 556, 30, 12, 17, 546],⟨areaIndex (0,1,8),false,(78647/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[540, 557, 31, 13, 14, 543],⟨areaIndex (0,2,8),false,(742027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[541, 558, 32, 14, 541],⟨areaIndex (0,5,8),false,(31303/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[542, 559, 33, 15, 18, 533],⟨areaIndex (1,5,8),false,(110443/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[543, 560, 34, 16, 9, 491],⟨areaIndex (2,5,8),false,(46639/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[544, 561, 35, 17, 26, 571, 43],⟨areaIndex (2,8,9),true,(21843/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[2, 33, 575, 34, 2],⟨areaIndex (1,5,7),false,(358547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 34, 576, 35, 42, 50, 33],⟨areaIndex (2,3,7),true,(12439/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 35, 577, 36, 42, 50, 30],⟨areaIndex (2,4,7),true,(56943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 36, 578, 37, 582, 47, 3],⟨areaIndex (2,7,9),true,(76021/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[6, 37, 579, 38, 42, 47, 56],⟨areaIndex (3,7,9),true,(155099/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(155099/1000000)⟩, ⟨areaIndex (2,7,9),true,(76021/500000)⟩, ⟨areaIndex (2,4,7),true,(56943/250000)⟩,
   ⟨areaIndex (2,3,7),true,(12439/50000)⟩, ⟨areaIndex (1,5,7),false,(358547/1000000)⟩, ⟨areaIndex (2,8,9),true,(21843/125000)⟩,
   ⟨areaIndex (2,5,8),false,(46639/100000)⟩, ⟨areaIndex (1,5,8),false,(110443/200000)⟩, ⟨areaIndex (0,5,8),false,(31303/62500)⟩,
   ⟨areaIndex (0,2,8),false,(742027/1000000)⟩, ⟨areaIndex (0,1,8),false,(78647/125000)⟩, ⟨areaIndex (1,7,9),true,(138419/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[498, 18, 574, 3, 46, 541],⟨areaIndex (1,3,7),false,(532627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[499, 19, 575, 4, 38, 7],⟨areaIndex (2,7,8),false,(237711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[500, 569, 21, 39, 599, 552],⟨areaIndex (0,3,8),false,(47003/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[501, 570, 22, 40, 599, 54, 551],⟨areaIndex (0,4,8),false,(26903/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[502, 571, 23, 41, 20, 60],⟨areaIndex (0,5,8),true,(275833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[503, 572, 24, 42, 37, 554, 551],⟨areaIndex (0,8,9),false,(149629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[504, 573, 25, 43, 59, 577],⟨areaIndex (4,5,8),true,(51037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[540, 24, 581, 9, 603, 23],⟨areaIndex (0,2,7),true,(194847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[541, 25, 582, 10, 541],⟨areaIndex (2,4,7),false,(492847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[542, 26, 583, 11, 23, 24],⟨areaIndex (3,4,7),false,(53147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[543, 3, 29, 43, 24, 25],⟨areaIndex (3,4,8),false,(197613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[544, 4, 30, 44, 588, 580, 59],⟨areaIndex (3,8,9),true,(17979/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(17979/125000)⟩, ⟨areaIndex (3,4,8),false,(197613/1000000)⟩, ⟨areaIndex (3,4,7),false,(53147/200000)⟩,
   ⟨areaIndex (2,4,7),false,(492847/1000000)⟩, ⟨areaIndex (0,2,7),true,(194847/1000000)⟩, ⟨areaIndex (4,5,8),true,(51037/500000)⟩,
   ⟨areaIndex (0,8,9),false,(149629/200000)⟩, ⟨areaIndex (0,5,8),true,(275833/1000000)⟩, ⟨areaIndex (0,4,8),false,(26903/100000)⟩,
   ⟨areaIndex (0,3,8),false,(47003/100000)⟩, ⟨areaIndex (2,7,8),false,(237711/1000000)⟩, ⟨areaIndex (1,3,7),false,(532627/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 56,[600, 50],⟨areaIndex (0,3,5),true,(350259/500000)⟩⟩, .regular ⟨.polynomial 29,[593, 42],⟨areaIndex (1,3,5),true,(700139/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[44, 43],⟨areaIndex (2,3,5),true,(708143/1000000)⟩⟩, .regular ⟨.polynomial 0,[45, 579],⟨areaIndex (2,4,5),true,(350427/500000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 604, 596],⟨areaIndex (0,1,7),false,(55397/125000)⟩⟩, .regular ⟨.polynomial 32,[9, 605, 47],⟨areaIndex (0,2,8),true,(388851/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[610, 608, 31],⟨areaIndex (0,3,4),true,(320367/1000000)⟩⟩, .regular ⟨.polynomial 34,[608, 14, 12],⟨areaIndex (0,4,5),true,(470907/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[594, 21, 582],⟨areaIndex (2,5,9),true,(169021/500000)⟩⟩, .regular ⟨.polynomial 37,[588, 9, 582],⟨areaIndex (3,5,9),true,(41229/125000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 586, 60],⟨areaIndex (4,5,7),true,(147871/500000)⟩⟩, .regular ⟨.polynomial 57,[625, 8, 39, 69, 47],⟨areaIndex (1,2,5),true,(135801/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(135801/1000000)⟩, ⟨areaIndex (4,5,7),true,(147871/500000)⟩, ⟨areaIndex (3,5,9),true,(41229/125000)⟩,
   ⟨areaIndex (2,5,9),true,(169021/500000)⟩, ⟨areaIndex (0,4,5),true,(470907/1000000)⟩, ⟨areaIndex (0,3,4),true,(320367/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(388851/1000000)⟩, ⟨areaIndex (0,1,7),false,(55397/125000)⟩, ⟨areaIndex (2,4,5),true,(350427/500000)⟩,
   ⟨areaIndex (2,3,5),true,(708143/1000000)⟩, ⟨areaIndex (1,3,5),true,(700139/1000000)⟩, ⟨areaIndex (0,3,5),true,(350259/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 3,[0, 601, 608, 9, 555],⟨areaIndex (1,2,3),true,(54163/500000)⟩⟩, .regular ⟨.polynomial 60,[1, 69, 609, 9, 556],⟨areaIndex (1,2,4),true,(111699/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[605, 5, 603, 10, 524],⟨areaIndex (2,4,9),true,(115999/1000000)⟩⟩, .regular ⟨.polynomial 5,[624, 596, 8, 604, 41],⟨areaIndex (0,3,9),true,(101207/500000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 6, 14, 605, 526],⟨areaIndex (1,3,9),true,(55591/500000)⟩⟩, .regular ⟨.polynomial 58,[45, 47, 16, 603, 527],⟨areaIndex (0,5,7),true,(224407/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 597, 17, 49, 528],⟨areaIndex (0,5,8),true,(13793/50000)⟩⟩, .regular ⟨.polynomial 10,[15, 598, 50, 602, 529],⟨areaIndex (4,5,8),true,(102077/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[603, 634, 17, 59, 46, 589, 565],⟨areaIndex (0,1,3),true,(227369/1000000)⟩⟩, .regular ⟨.polynomial 61,[9, 623, 607, 60, 45, 13, 587],⟨areaIndex (1,5,7),true,(120209/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 623, 601, 61, 55, 15, 582],⟨areaIndex (1,3,8),true,(272239/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 624, 615, 15, 56, 625, 593],⟨areaIndex (5,7,8),true,(100717/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(100717/1000000)⟩, ⟨areaIndex (1,3,8),true,(272239/1000000)⟩, ⟨areaIndex (1,5,7),true,(120209/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(227369/1000000)⟩, ⟨areaIndex (4,5,8),true,(102077/1000000)⟩, ⟨areaIndex (0,5,8),true,(13793/50000)⟩,
   ⟨areaIndex (0,5,7),true,(224407/1000000)⟩, ⟨areaIndex (1,3,9),true,(55591/500000)⟩, ⟨areaIndex (0,3,9),true,(101207/500000)⟩,
   ⟨areaIndex (2,4,9),true,(115999/1000000)⟩, ⟨areaIndex (1,2,4),true,(111699/1000000)⟩, ⟨areaIndex (1,2,3),true,(54163/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 13,[21, 625, 603, 632, 55, 17, 584],⟨areaIndex (2,3,8),true,(4527/15625)⟩⟩, .regular ⟨.polynomial 67,[15, 633, 16, 18, 614, 17, 535],⟨areaIndex (0,4,9),true,(21003/50000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 12, 17, 621, 615, 619, 536],⟨areaIndex (1,4,9),true,(166027/1000000)⟩⟩, .regular ⟨.polynomial 45,[26, 619, 606, 75, 62, 5, 47],⟨areaIndex (1,3,7),true,(47083/200000)⟩⟩,
   .regular ⟨.polynomial 69,[31, 47, 24, 620, 614, 74, 17],⟨areaIndex (1,2,8),false,(80949/125000)⟩⟩, .regular ⟨.polynomial 47,[621, 57, 629, 17, 66, 615, 47],⟨areaIndex (0,1,7),true,(197377/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[634, 21, 42, 58, 14, 616, 540],⟨areaIndex (0,7,9),true,(1699/12500)⟩⟩, .regular ⟨.polynomial 48,[607, 19, 623, 27, 77, 617, 49],⟨areaIndex (1,4,7),true,(24997/125000)⟩⟩,
   .regular ⟨.polynomial 71,[598, 585, 646, 615, 71, 29, 31],⟨areaIndex (1,2,4),false,(2307/3125)⟩⟩, .regular ⟨.polynomial 14,[72, 612, 634, 31, 70, 616, 595],⟨areaIndex (1,4,8),true,(166271/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[642, 613, 635, 31, 28, 617, 596],⟨areaIndex (2,4,8),true,(94623/500000)⟩⟩, .regular ⟨.polynomial 72,[25, 0, 26, 617, 624, 15, 545],⟨areaIndex (4,8,9),true,(113947/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(113947/1000000)⟩, ⟨areaIndex (2,4,8),true,(94623/500000)⟩, ⟨areaIndex (1,4,8),true,(166271/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(2307/3125)⟩, ⟨areaIndex (1,4,7),true,(24997/125000)⟩, ⟨areaIndex (0,7,9),true,(1699/12500)⟩,
   ⟨areaIndex (0,1,7),true,(197377/1000000)⟩, ⟨areaIndex (1,2,8),false,(80949/125000)⟩, ⟨areaIndex (1,3,7),true,(47083/200000)⟩,
   ⟨areaIndex (1,4,9),true,(166027/1000000)⟩, ⟨areaIndex (0,4,9),true,(21003/50000)⟩, ⟨areaIndex (2,3,8),true,(4527/15625)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 50,[650, 610, 632, 18, 79, 622, 52],⟨areaIndex (0,2,9),true,(22521/200000)⟩⟩, .regular ⟨.polynomial 51,[651, 609, 633, 637, 0, 629, 47],⟨areaIndex (0,1,9),true,(116823/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 14, 34, 630, 26, 614, 589],⟨areaIndex (2,7,8),true,(50511/500000)⟩⟩, .regular ⟨.polynomial 17,[634, 15, 622, 631, 37, 615, 590],⟨areaIndex (3,7,8),true,(100299/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[609, 39, 593],⟨areaIndex (0,1,3),false,(101101/125000)⟩⟩, .regular ⟨.polynomial 59,[11, 643, 9],⟨areaIndex (0,1,4),true,(490353/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[79, 23, 61],⟨areaIndex (0,1,5),true,(53449/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 643, 635],⟨areaIndex (0,1,8),true,(383377/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[610, 37, 70],⟨areaIndex (0,2,3),false,(26887/31250)⟩⟩, .regular ⟨.polynomial 73,[49, 645, 6],⟨areaIndex (0,2,8),true,(388869/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[55, 647, 47],⟨areaIndex (0,3,4),false,(574643/1000000)⟩⟩, .regular ⟨.polynomial 75,[609, 651, 29],⟨areaIndex (3,5,7),false,(56273/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(56273/100000)⟩, ⟨areaIndex (0,3,4),false,(574643/1000000)⟩, ⟨areaIndex (0,2,8),true,(388869/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(26887/31250)⟩, ⟨areaIndex (0,1,8),true,(383377/1000000)⟩, ⟨areaIndex (0,1,5),true,(53449/500000)⟩,
   ⟨areaIndex (0,1,4),true,(490353/1000000)⟩, ⟨areaIndex (0,1,3),false,(101101/125000)⟩, ⟨areaIndex (3,7,8),true,(100299/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50511/500000)⟩, ⟨areaIndex (0,1,9),true,(116823/1000000)⟩, ⟨areaIndex (0,2,9),true,(22521/200000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 20,[57, 648, 8],⟨areaIndex (0,3,7),false,(276731/1000000)⟩⟩, .regular ⟨.polynomial 20,[653, 649, 9],⟨areaIndex (0,3,8),true,(286299/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[651, 31, 30],⟨areaIndex (0,4,5),true,(470937/1000000)⟩⟩, .regular ⟨.polynomial 76,[33, 20, 625],⟨areaIndex (0,5,9),true,(453327/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[652, 21, 624],⟨areaIndex (0,8,9),true,(1006/3125)⟩⟩, .regular ⟨.polynomial 63,[31, 645, 29],⟨areaIndex (1,5,8),true,(156963/500000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 77, 628],⟨areaIndex (1,5,9),true,(87907/250000)⟩⟩, .regular ⟨.polynomial 22,[641, 16, 31],⟨areaIndex (2,5,8),true,(294739/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[635, 16, 32],⟨areaIndex (3,5,7),true,(4594/15625)⟩⟩, .regular ⟨.polynomial 25,[37, 633, 33],⟨areaIndex (4,5,7),true,(147897/500000)⟩⟩,
   .regular ⟨.polynomial 78,[38, 22, 631],⟨areaIndex (4,5,9),true,(9657/31250)⟩⟩, .support 79 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [61, 70] ⟨areaIndex (1,3,4),false,(8662/15625)⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(8662/15625)⟩, ⟨areaIndex (4,5,9),true,(9657/31250)⟩, ⟨areaIndex (4,5,7),true,(147897/500000)⟩,
   ⟨areaIndex (3,5,7),true,(4594/15625)⟩, ⟨areaIndex (2,5,8),true,(294739/1000000)⟩, ⟨areaIndex (1,5,9),true,(87907/250000)⟩,
   ⟨areaIndex (1,5,8),true,(156963/500000)⟩, ⟨areaIndex (0,8,9),true,(1006/3125)⟩, ⟨areaIndex (0,5,9),true,(453327/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(470937/1000000)⟩, ⟨areaIndex (0,3,8),true,(286299/1000000)⟩, ⟨areaIndex (0,3,7),false,(276731/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 27,[9],⟨areaIndex (0,2,5),true,(470937/1000000)⟩⟩, .regular ⟨.polynomial 28,[58],⟨areaIndex (3,4,5),false,(291857/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[58],⟨areaIndex (2,3,4),false,(149573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[85, 655, 663, 33, 677, 84],⟨areaIndex (0,2,7),false,(508919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[86, 656, 664, 34, 26, 70],⟨areaIndex (0,7,9),false,(509707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[87, 657, 665, 35, 4, 53, 83],⟨areaIndex (2,5,7),false,(238831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[88, 658, 666, 36, 59, 661, 648],⟨areaIndex (3,4,7),true,(43/320)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[89, 659, 667, 37, 41, 40, 31],⟨areaIndex (4,7,9),true,(41723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[630, 11, 50, 672, 21, 17],⟨areaIndex (0,4,7),false,(136099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[631, 12, 51, 673, 683, 56, 57],⟨areaIndex (1,2,7),true,(10143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[632, 13, 52, 674, 32, 53, 15],⟨areaIndex (1,7,9),true,(138473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[633, 650, 52, 21, 30, 640],⟨areaIndex (0,1,8),false,(5033/8000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(5033/8000)⟩, ⟨areaIndex (1,7,9),true,(138473/1000000)⟩, ⟨areaIndex (1,2,7),true,(10143/100000)⟩,
   ⟨areaIndex (0,4,7),false,(136099/500000)⟩, ⟨areaIndex (4,7,9),true,(41723/250000)⟩, ⟨areaIndex (3,4,7),true,(43/320)⟩,
   ⟨areaIndex (2,5,7),false,(238831/1000000)⟩, ⟨areaIndex (0,7,9),false,(509707/1000000)⟩, ⟨areaIndex (0,2,7),false,(508919/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(149573/500000)⟩, ⟨areaIndex (3,4,5),false,(291857/1000000)⟩, ⟨areaIndex (0,2,5),true,(470937/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[634, 651, 53, 22, 27, 637],⟨areaIndex (0,2,8),false,(741993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[635, 652, 54, 23, 635],⟨areaIndex (0,5,8),false,(250419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[636, 653, 55, 24, 688, 61, 62],⟨areaIndex (1,2,8),true,(55863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[637, 654, 56, 25, 32, 628],⟨areaIndex (1,5,8),false,(552157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[638, 655, 57, 26, 46, 87, 54],⟨areaIndex (1,7,8),false,(243131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[639, 656, 58, 27, 39, 60, 22],⟨areaIndex (1,8,9),true,(23749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[640, 657, 59, 28, 17, 588],⟨areaIndex (2,5,8),false,(466363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[641, 658, 60, 29, 42, 668, 70],⟨areaIndex (2,8,9),true,(174781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[642, 659, 61, 30, 642],⟨areaIndex (3,5,8),false,(158989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[643, 660, 62, 31, 29, 622],⟨areaIndex (5,8,9),false,(102161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,8, true⟩,[91, 42, 682, 686, 90, 83],⟨areaIndex (4,7,8),false,(20167/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,2, true⟩,[634, 25, 61, 51, 50, 638],⟨areaIndex (1,2,7),false,(510419/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(510419/1000000)⟩, ⟨areaIndex (4,7,8),false,(20167/100000)⟩, ⟨areaIndex (5,8,9),false,(102161/250000)⟩,
   ⟨areaIndex (3,5,8),false,(158989/500000)⟩, ⟨areaIndex (2,8,9),true,(174781/1000000)⟩, ⟨areaIndex (2,5,8),false,(466363/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(23749/125000)⟩, ⟨areaIndex (1,7,8),false,(243131/1000000)⟩, ⟨areaIndex (1,5,8),false,(552157/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(55863/500000)⟩, ⟨areaIndex (0,5,8),false,(250419/500000)⟩, ⟨areaIndex (0,2,8),false,(741993/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 60, 676, 62, 653, 10],⟨areaIndex (0,5,7),false,(213863/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[9, 61, 677, 63, 9],⟨areaIndex (1,5,7),false,(8961/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[10, 62, 678, 64, 73, 83, 61],⟨areaIndex (2,3,7),true,(124423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[11, 63, 679, 65, 73, 83, 52],⟨areaIndex (2,4,7),true,(227813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 64, 680, 66, 684, 79, 8],⟨areaIndex (2,7,9),true,(38019/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[13, 65, 681, 67, 72, 79, 89],⟨areaIndex (3,7,9),true,(155117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, true⟩,[600, 33, 676, 3, 29, 89],⟨areaIndex (0,5,7),true,(28061/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[601, 34, 677, 4, 78, 644],⟨areaIndex (1,3,7),false,(532551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[602, 35, 678, 5, 78, 687, 643],⟨areaIndex (1,4,7),false,(113569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[603, 36, 679, 6, 603],⟨areaIndex (2,3,7),false,(32499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[604, 37, 680, 7, 69, 15],⟨areaIndex (2,7,8),false,(237659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[605, 38, 681, 8, 641, 636],⟨areaIndex (3,7,9),false,(269019/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(269019/500000)⟩, ⟨areaIndex (2,7,8),false,(237659/1000000)⟩, ⟨areaIndex (2,3,7),false,(32499/62500)⟩,
   ⟨areaIndex (1,4,7),false,(113569/250000)⟩, ⟨areaIndex (1,3,7),false,(532551/1000000)⟩, ⟨areaIndex (0,5,7),true,(28061/125000)⟩,
   ⟨areaIndex (3,7,9),true,(155117/1000000)⟩, ⟨areaIndex (2,7,9),true,(38019/250000)⟩, ⟨areaIndex (2,4,7),true,(227813/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(124423/500000)⟩, ⟨areaIndex (1,5,7),false,(8961/25000)⟩, ⟨areaIndex (0,5,7),false,(213863/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[606, 39, 682, 9, 640, 677, 636],⟨areaIndex (4,7,9),false,(71701/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[607, 676, 41, 72, 706, 659],⟨areaIndex (0,3,8),false,(93993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[608, 677, 42, 73, 706, 91, 658],⟨areaIndex (0,4,8),false,(53789/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[609, 678, 43, 74, 38, 98],⟨areaIndex (0,5,8),true,(34491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[610, 679, 44, 75, 104, 704, 15],⟨areaIndex (0,7,8),false,(7787/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[611, 680, 45, 76, 64, 662, 659],⟨areaIndex (0,8,9),false,(1197/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[612, 681, 46, 77, 89, 655],⟨areaIndex (1,3,8),false,(55577/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[613, 682, 47, 78, 89, 698, 654],⟨areaIndex (1,4,8),false,(89191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[614, 683, 48, 79, 700, 656, 653],⟨areaIndex (1,8,9),false,(767703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[615, 684, 49, 80, 615],⟨areaIndex (2,3,8),false,(519261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[616, 685, 50, 81, 697, 651],⟨areaIndex (2,4,8),false,(29139/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[617, 686, 51, 82, 653, 650],⟨areaIndex (2,8,9),false,(30817/62500)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(30817/62500)⟩, ⟨areaIndex (2,4,8),false,(29139/62500)⟩, ⟨areaIndex (2,3,8),false,(519261/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(767703/1000000)⟩, ⟨areaIndex (1,4,8),false,(89191/200000)⟩, ⟨areaIndex (1,3,8),false,(55577/100000)⟩,
   ⟨areaIndex (0,8,9),false,(1197/1600)⟩, ⟨areaIndex (0,7,8),false,(7787/40000)⟩, ⟨areaIndex (0,5,8),true,(34491/125000)⟩,
   ⟨areaIndex (0,4,8),false,(53789/200000)⟩, ⟨areaIndex (0,3,8),false,(93993/200000)⟩, ⟨areaIndex (4,7,9),false,(71701/125000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[618, 687, 52, 83, 654, 649],⟨areaIndex (3,8,9),false,(484017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[619, 688, 53, 84, 105, 692],⟨areaIndex (4,5,8),true,(102083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[620, 689, 54, 85, 654, 691, 650],⟨areaIndex (4,8,9),false,(30277/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[656, 53, 697, 23, 719, 50],⟨areaIndex (0,2,7),true,(194909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[657, 54, 698, 24, 708, 662, 661],⟨areaIndex (1,7,9),false,(591229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[658, 55, 699, 25, 658],⟨areaIndex (2,4,7),false,(492783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[659, 56, 700, 26, 658, 657],⟨areaIndex (2,7,9),false,(218641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[660, 57, 701, 27, 52, 53],⟨areaIndex (3,4,7),false,(53141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[661, 58, 702, 28, 661],⟨areaIndex (4,5,7),false,(140191/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[662, 7, 61, 82, 54, 55],⟨areaIndex (3,4,8),false,(3087/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[663, 8, 62, 83, 707, 699, 108],⟨areaIndex (3,8,9),true,(899/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[40, 95, 80, 705, 13, 698],⟨areaIndex (3,7,8),false,(283087/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(283087/1000000)⟩, ⟨areaIndex (3,8,9),true,(899/6250)⟩, ⟨areaIndex (3,4,8),false,(3087/15625)⟩,
   ⟨areaIndex (4,5,7),false,(140191/250000)⟩, ⟨areaIndex (3,4,7),false,(53141/200000)⟩, ⟨areaIndex (2,7,9),false,(218641/500000)⟩,
   ⟨areaIndex (2,4,7),false,(492783/1000000)⟩, ⟨areaIndex (1,7,9),false,(591229/1000000)⟩, ⟨areaIndex (0,2,7),true,(194909/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(30277/62500)⟩, ⟨areaIndex (4,5,8),true,(102083/1000000)⟩, ⟨areaIndex (3,8,9),false,(484017/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[41, 96, 81, 706, 41],⟨areaIndex (5,7,8),false,(272341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[42, 97, 82, 707, 664, 694],⟨areaIndex (5,7,9),false,(404561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[43, 98, 83, 708, 14, 40],⟨areaIndex (7,8,9),false,(188229/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[6, 99, 699, 13, 6],⟨areaIndex (4,5,8),false,(367047/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(367047/1000000)⟩, ⟨areaIndex (7,8,9),false,(188229/500000)⟩, ⟨areaIndex (5,7,9),false,(404561/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(272341/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(227369/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(101101/125000)⟩, ⟨areaIndex (0,1,4),true,(490353/1000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(53449/500000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(197377/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(55397/125000)⟩, ⟨areaIndex (0,1,8),true,(383377/1000000)⟩, ⟨areaIndex (0,1,8),false,(5033/8000)⟩,
   ⟨areaIndex (0,1,9),true,(116823/1000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,2,3),false,(26887/31250)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(470937/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(194909/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(508919/1000000)⟩, ⟨areaIndex (0,2,8),true,(388869/1000000)⟩, ⟨areaIndex (0,2,8),false,(741993/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(22521/200000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(320367/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(574643/1000000)⟩, ⟨areaIndex (0,3,5),true,(350259/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(276731/1000000)⟩, ⟨areaIndex (0,3,8),true,(286299/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(93993/200000)⟩, ⟨areaIndex (0,3,9),true,(101207/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(470937/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(136099/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(53789/200000)⟩,
   ⟨areaIndex (0,4,9),true,(21003/50000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(28061/125000)⟩,
   ⟨areaIndex (0,5,7),false,(213863/500000)⟩, ⟨areaIndex (0,5,8),true,(34491/125000)⟩, ⟨areaIndex (0,5,8),false,(250419/500000)⟩,
   ⟨areaIndex (0,5,9),true,(453327/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(7787/40000)⟩, ⟨areaIndex (0,7,9),true,(1699/12500)⟩, ⟨areaIndex (0,7,9),false,(509707/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1006/3125)⟩, ⟨areaIndex (0,8,9),false,(1197/1600)⟩, ⟨areaIndex (1,2,3),true,(54163/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(111699/1000000)⟩, ⟨areaIndex (1,2,4),false,(2307/3125)⟩,
   ⟨areaIndex (1,2,5),true,(135801/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(10143/100000)⟩,
   ⟨areaIndex (1,2,7),false,(510419/1000000)⟩, ⟨areaIndex (1,2,8),true,(55863/500000)⟩, ⟨areaIndex (1,2,8),false,(80949/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(8662/15625)⟩, ⟨areaIndex (1,3,5),true,(700139/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(47083/200000)⟩, ⟨areaIndex (1,3,7),false,(532551/1000000)⟩, ⟨areaIndex (1,3,8),true,(272239/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(55577/100000)⟩, ⟨areaIndex (1,3,9),true,(55591/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(24997/125000)⟩,
   ⟨areaIndex (1,4,7),false,(113569/250000)⟩, ⟨areaIndex (1,4,8),true,(166271/1000000)⟩, ⟨areaIndex (1,4,8),false,(89191/200000)⟩,
   ⟨areaIndex (1,4,9),true,(166027/1000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(120209/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(8961/25000)⟩, ⟨areaIndex (1,5,8),true,(156963/500000)⟩, ⟨areaIndex (1,5,8),false,(552157/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(87907/250000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(243131/1000000)⟩, ⟨areaIndex (1,7,9),true,(138473/1000000)⟩, ⟨areaIndex (1,7,9),false,(591229/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(23749/125000)⟩, ⟨areaIndex (1,8,9),false,(767703/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(149573/500000)⟩, ⟨areaIndex (2,3,5),true,(708143/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(124423/500000)⟩, ⟨areaIndex (2,3,7),false,(32499/62500)⟩, ⟨areaIndex (2,3,8),true,(4527/15625)⟩,
   ⟨areaIndex (2,3,8),false,(519261/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(350427/500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(227813/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(492783/1000000)⟩, ⟨areaIndex (2,4,8),true,(94623/500000)⟩, ⟨areaIndex (2,4,8),false,(29139/62500)⟩,
   ⟨areaIndex (2,4,9),true,(115999/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(238831/1000000)⟩, ⟨areaIndex (2,5,8),true,(294739/1000000)⟩, ⟨areaIndex (2,5,8),false,(466363/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(169021/500000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(50511/500000)⟩,
   ⟨areaIndex (2,7,8),false,(237659/1000000)⟩, ⟨areaIndex (2,7,9),true,(38019/250000)⟩, ⟨areaIndex (2,7,9),false,(218641/500000)⟩,
   ⟨areaIndex (2,8,9),true,(174781/1000000)⟩, ⟨areaIndex (2,8,9),false,(30817/62500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(291857/1000000)⟩, ⟨areaIndex (3,4,7),true,(43/320)⟩, ⟨areaIndex (3,4,7),false,(53141/200000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(3087/15625)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(4594/15625)⟩, ⟨areaIndex (3,5,7),false,(56273/100000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(158989/500000)⟩, ⟨areaIndex (3,5,9),true,(41229/125000)⟩,
   ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,7,8),true,(100299/1000000)⟩, ⟨areaIndex (3,7,8),false,(283087/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(155117/1000000)⟩, ⟨areaIndex (3,7,9),false,(269019/500000)⟩, ⟨areaIndex (3,8,9),true,(899/6250)⟩,
   ⟨areaIndex (3,8,9),false,(484017/1000000)⟩, ⟨areaIndex (4,5,7),true,(147897/500000)⟩, ⟨areaIndex (4,5,7),false,(140191/250000)⟩,
   ⟨areaIndex (4,5,8),true,(102083/1000000)⟩, ⟨areaIndex (4,5,8),false,(367047/1000000)⟩, ⟨areaIndex (4,5,9),true,(9657/31250)⟩,
   ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(20167/100000)⟩,
   ⟨areaIndex (4,7,9),true,(41723/250000)⟩, ⟨areaIndex (4,7,9),false,(71701/125000)⟩, ⟨areaIndex (4,8,9),true,(113947/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(30277/62500)⟩, ⟨areaIndex (5,7,8),true,(100717/1000000)⟩, ⟨areaIndex (5,7,8),false,(272341/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(404561/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(102161/250000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(188229/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage0
