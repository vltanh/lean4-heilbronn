module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage0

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩,
   ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩,
   ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(29800516971/100000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (137731587/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (29800516971/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 1 2 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 1 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 4 2 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 8 2 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 3 1 4 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 0 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 3 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 0 1 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 5 0 2 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 1 2 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 1 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 5 1 4 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,4,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (0,4,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,5,8) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 4 1 5 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 0 1 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 0 3 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,1,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 9 0 2 4 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,2,4,7)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,5,7,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,4,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,1,4,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,3,4,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((1),[(1,3,7),(3,7,9)]), ((-1023/1000),[(1,3,7)]), ((-1023/1000),[(1,7,9)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms75 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms76 : SignedPoly := [((1),[(7,8,9),(2,8,9)]), ((1023/1000),[(7,8,9)]), ((-1023/1000),[(2,7,8)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms77 : SignedPoly := [((1),[(1,3,4),(1,3,7)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(3,4,7)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 8) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hs,
   clause75_holds S hs,
   clause76_holds S hs,
   clause77_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 35],⟨areaIndex (2,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 57, 38],⟨areaIndex (1,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[12, 59, 39],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 49, 43],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 50, 41],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 54, 42],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[87, 76, 85, 81, 35],⟨areaIndex (0,2,5),true,(54147/500000)⟩⟩, .regular ⟨.polynomial 5,[88, 55, 82, 68, 22],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 5,[89, 56, 83, 69, 30],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 6,[73, 60, 70, 61, 12],⟨areaIndex (1,2,3),true,(101017/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[90, 47, 78, 68, 29],⟨areaIndex (1,4,8),true,(116623/1000000)⟩⟩, .regular ⟨.polynomial 8,[86, 54, 79, 64, 6],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(14827/100000)⟩, ⟨areaIndex (1,4,8),true,(116623/1000000)⟩, ⟨areaIndex (1,2,3),true,(101017/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(54147/500000)⟩,
   ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩,
   ⟨areaIndex (1,5,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 9,[76, 50, 70, 59, 17],⟨areaIndex (1,5,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 10,[63, 53, 59, 58, 20],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩,
   .regular ⟨.polynomial 11,[91, 0, 82, 70, 12],⟨areaIndex (0,5,8),true,(2597/25000)⟩⟩, .regular ⟨.polynomial 12,[78, 83, 69, 90, 77, 84, 14],⟨areaIndex (0,1,4),true,(290493/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[75, 84, 56, 0, 72, 4, 35],⟨areaIndex (1,3,8),true,(34263/200000)⟩⟩, .regular ⟨.polynomial 14,[69, 85, 57, 92, 63, 5, 36],⟨areaIndex (2,3,8),true,(219679/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 86, 58, 93, 64, 6, 14],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 15,[71, 73, 60, 81, 66, 2, 16],⟨areaIndex (2,3,7),true,(152997/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 71, 56, 10, 75, 73, 27],⟨areaIndex (1,4,9),true,(120949/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 68, 65, 14, 93, 71, 28],⟨areaIndex (0,4,7),true,(94501/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 68, 65, 15, 90, 74, 27],⟨areaIndex (0,3,8),true,(3289/25000)⟩⟩, .regular ⟨.polynomial 19,[62, 87, 77, 75, 6, 70, 17],⟨areaIndex (1,3,7),true,(2002/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2002/15625)⟩, ⟨areaIndex (0,3,8),true,(3289/25000)⟩, ⟨areaIndex (0,4,7),true,(94501/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(120949/1000000)⟩, ⟨areaIndex (2,3,7),true,(152997/1000000)⟩, ⟨areaIndex (0,4,5),true,(302509/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(219679/1000000)⟩, ⟨areaIndex (1,3,8),true,(34263/200000)⟩, ⟨areaIndex (0,1,4),true,(290493/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2597/25000)⟩, ⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,7),true,(25661/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[59, 88, 78, 74, 13, 71, 18],⟨areaIndex (1,4,7),true,(7551/62500)⟩⟩, .regular ⟨.polynomial 21,[9, 65, 93, 84, 102, 70, 46],⟨areaIndex (1,4,8),true,(133507/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[101, 66, 94, 78, 99, 71, 47],⟨areaIndex (2,4,8),true,(11009/62500)⟩⟩, .regular ⟨.polynomial 23,[108, 62, 18, 93, 102, 81, 56],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 61, 73, 82, 87, 63, 38],⟨areaIndex (3,7,8),true,(98377/1000000)⟩⟩, .regular ⟨.polynomial 25,[107, 101, 5],⟨areaIndex (0,1,3),true,(19633/62500)⟩⟩,
   .regular ⟨.polynomial 26,[104, 102, 10],⟨areaIndex (0,2,3),true,(338997/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 16, 71],⟨areaIndex (0,3,5),true,(8211/25000)⟩⟩,
   .regular ⟨.polynomial 28,[42, 6, 18],⟨areaIndex (1,5,8),false,(325669/500000)⟩⟩, .regular ⟨.polynomial 29,[80, 5, 66],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩,
   .regular ⟨.polynomial 30,[74, 5, 67],⟨areaIndex (3,5,7),true,(284377/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 70, 68],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,7),true,(284377/1000000)⟩, ⟨areaIndex (2,5,8),true,(142819/500000)⟩,
   ⟨areaIndex (1,5,8),false,(325669/500000)⟩, ⟨areaIndex (0,3,5),true,(8211/25000)⟩, ⟨areaIndex (0,2,3),true,(338997/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(19633/62500)⟩, ⟨areaIndex (3,7,8),true,(98377/1000000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩,
   ⟨areaIndex (2,4,8),true,(11009/62500)⟩, ⟨areaIndex (1,4,8),true,(133507/1000000)⟩, ⟨areaIndex (1,4,7),true,(7551/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[26],⟨areaIndex (1,2,5),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 33,[18],⟨areaIndex (0,2,5),true,(302509/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[83],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[66, 93, 105, 117, 8, 29, 21],⟨areaIndex (2,3,7),true,(153023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[67, 94, 106, 118, 115, 31, 13],⟨areaIndex (2,4,7),true,(50887/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[68, 95, 107, 119, 29, 101, 84],⟨areaIndex (3,4,7),true,(108723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[69, 96, 108, 120, 109, 21, 76],⟨areaIndex (4,7,9),true,(12697/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[68, 3, 115, 117, 111, 16, 86],⟨areaIndex (4,7,8),true,(101597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[68, 3, 22, 118, 115, 95, 86],⟨areaIndex (3,7,9),true,(27189/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[64, 31, 30, 113, 15, 105, 104],⟨areaIndex (1,3,8),true,(46461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[65, 32, 31, 114, 118, 4, 11],⟨areaIndex (3,7,8),true,(118043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,3, false⟩,[14, 80, 101, 34, 106, 1],⟨areaIndex (1,3,7),true,(1357/10000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(1357/10000)⟩, ⟨areaIndex (3,7,8),true,(118043/1000000)⟩, ⟨areaIndex (1,3,8),true,(46461/200000)⟩,
   ⟨areaIndex (3,7,9),true,(27189/200000)⟩, ⟨areaIndex (4,7,8),true,(101597/1000000)⟩, ⟨areaIndex (4,7,9),true,(12697/100000)⟩,
   ⟨areaIndex (3,4,7),true,(108723/1000000)⟩, ⟨areaIndex (2,4,7),true,(50887/250000)⟩, ⟨areaIndex (2,3,7),true,(153023/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(302509/1000000)⟩, ⟨areaIndex (1,2,5),true,(101017/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 81, 102, 35, 38, 100, 30],⟨areaIndex (2,3,7),true,(6387/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 89, 15, 31, 11, 17],⟨areaIndex (0,5,8),true,(33613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 90, 16, 32, 103, 55],⟨areaIndex (2,4,8),false,(238129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[12, 91, 17, 33, 12],⟨areaIndex (2,5,8),false,(594321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[13, 92, 18, 34, 58, 55],⟨areaIndex (2,8,9),false,(19917/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 93, 19, 35, 103, 98],⟨areaIndex (4,5,8),true,(100447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[59, 18, 101, 13, 129, 16],⟨areaIndex (0,2,7),true,(71529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[60, 19, 102, 14, 18, 113],⟨areaIndex (1,5,7),true,(105609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[61, 20, 103, 15, 17, 101],⟨areaIndex (3,5,7),false,(59209/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[62, 21, 104, 16, 62],⟨areaIndex (4,5,7),false,(585029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 91, 30, 105, 139, 137, 135],⟨areaIndex (0,1,7),true,(24421/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 92, 15, 5, 119, 118, 11],⟨areaIndex (1,3,8),true,(234221/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(234221/1000000)⟩, ⟨areaIndex (0,1,7),true,(24421/200000)⟩, ⟨areaIndex (4,5,7),false,(585029/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(59209/100000)⟩, ⟨areaIndex (1,5,7),true,(105609/1000000)⟩, ⟨areaIndex (0,2,7),true,(71529/500000)⟩,
   ⟨areaIndex (4,5,8),true,(100447/1000000)⟩, ⟨areaIndex (2,8,9),false,(19917/40000)⟩, ⟨areaIndex (2,5,8),false,(594321/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(238129/500000)⟩, ⟨areaIndex (0,5,8),true,(33613/250000)⟩, ⟨areaIndex (2,3,7),true,(6387/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 93, 16, 6, 118, 35],⟨areaIndex (1,4,8),true,(8829/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 94, 17, 7, 114, 113, 12],⟨areaIndex (2,3,8),true,(233137/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 15],⟨areaIndex (1,3,5),true,(717893/1000000)⟩⟩, .regular ⟨.polynomial 36,[117, 19],⟨areaIndex (1,4,5),true,(701447/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 17],⟨areaIndex (2,3,5),true,(724531/1000000)⟩⟩, .regular ⟨.polynomial 0,[37, 21],⟨areaIndex (2,4,5),true,(141617/200000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 132, 120],⟨areaIndex (0,1,8),true,(61621/200000)⟩⟩, .regular ⟨.polynomial 39,[12, 139, 18],⟨areaIndex (0,2,3),true,(220221/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 134, 40],⟨areaIndex (0,2,8),true,(20981/62500)⟩⟩, .regular ⟨.polynomial 41,[46, 19, 109],⟨areaIndex (0,3,5),true,(89753/250000)⟩⟩,
   .regular ⟨.polynomial 42,[142, 135, 25],⟨areaIndex (0,3,9),true,(64389/200000)⟩⟩, .regular ⟨.polynomial 1,[81, 10, 17],⟨areaIndex (1,5,8),false,(319933/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(319933/500000)⟩, ⟨areaIndex (0,3,9),true,(64389/200000)⟩, ⟨areaIndex (0,3,5),true,(89753/250000)⟩,
   ⟨areaIndex (0,2,8),true,(20981/62500)⟩, ⟨areaIndex (0,2,3),true,(220221/500000)⟩, ⟨areaIndex (0,1,8),true,(61621/200000)⟩,
   ⟨areaIndex (2,4,5),true,(141617/200000)⟩, ⟨areaIndex (2,3,5),true,(724531/1000000)⟩, ⟨areaIndex (1,4,5),true,(701447/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(717893/1000000)⟩, ⟨areaIndex (2,3,8),true,(233137/1000000)⟩, ⟨areaIndex (1,4,8),true,(8829/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[33, 10, 112],⟨areaIndex (2,5,8),false,(580863/1000000)⟩⟩, .regular ⟨.polynomial 43,[113, 26, 106],⟨areaIndex (3,5,7),true,(304043/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 30, 107],⟨areaIndex (4,5,7),true,(73761/250000)⟩⟩, .regular ⟨.polynomial 45,[11, 129, 14, 19, 3],⟨areaIndex (1,4,7),true,(25053/200000)⟩⟩,
   .regular ⟨.polynomial 46,[157, 10, 38, 67, 100],⟨areaIndex (1,2,5),true,(55917/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 128, 138, 12, 80],⟨areaIndex (1,2,3),true,(53677/500000)⟩⟩,
   .regular ⟨.polynomial 8,[153, 121, 146, 131, 27],⟨areaIndex (0,3,4),true,(158643/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 35, 3, 25, 21],⟨areaIndex (1,4,8),true,(143321/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 120, 10, 46, 41],⟨areaIndex (0,5,8),true,(1801/12500)⟩⟩, .regular ⟨.polynomial 9,[4, 6, 17, 128, 86],⟨areaIndex (1,5,7),true,(4457/40000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 122, 48, 127, 43],⟨areaIndex (4,5,8),true,(25473/250000)⟩⟩, .regular ⟨.polynomial 16,[19, 134, 119, 5, 138, 136, 44],⟨areaIndex (1,4,9),true,(15929/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(15929/125000)⟩, ⟨areaIndex (4,5,8),true,(25473/250000)⟩, ⟨areaIndex (1,5,7),true,(4457/40000)⟩,
   ⟨areaIndex (0,5,8),true,(1801/12500)⟩, ⟨areaIndex (1,4,8),true,(143321/1000000)⟩, ⟨areaIndex (0,3,4),true,(158643/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(53677/500000)⟩, ⟨areaIndex (1,2,5),true,(55917/500000)⟩, ⟨areaIndex (1,4,7),true,(25053/200000)⟩,
   ⟨areaIndex (4,5,7),true,(73761/250000)⟩, ⟨areaIndex (3,5,7),true,(304043/1000000)⟩, ⟨areaIndex (2,5,8),false,(580863/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[5, 131, 42, 46, 156, 18, 45],⟨areaIndex (0,4,7),true,(31283/250000)⟩⟩, .regular ⟨.polynomial 18,[6, 51, 128, 47, 153, 20, 90],⟨areaIndex (0,3,8),true,(79873/500000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 9, 140, 21, 26, 133, 13],⟨areaIndex (1,3,7),true,(176229/1000000)⟩⟩, .regular ⟨.polynomial 20,[43, 10, 141, 21, 7, 134, 14],⟨areaIndex (1,4,7),true,(38969/250000)⟩⟩,
   .regular ⟨.polynomial 22,[163, 128, 156, 23, 19, 133, 109],⟨areaIndex (2,4,8),true,(185361/1000000)⟩⟩, .regular ⟨.polynomial 49,[1, 129, 45, 26, 143, 134, 32],⟨areaIndex (1,4,8),true,(81137/500000)⟩⟩,
   .regular ⟨.polynomial 23,[171, 46, 81, 156, 165, 144, 119],⟨areaIndex (2,7,8),true,(50297/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 10, 131],⟨areaIndex (0,3,5),true,(198413/500000)⟩⟩,
   .regular ⟨.polynomial 50,[160, 11, 9],⟨areaIndex (0,4,5),true,(84743/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 158, 50],⟨areaIndex (0,4,9),true,(172551/500000)⟩⟩,
   .regular ⟨.polynomial 28,[104, 4, 11],⟨areaIndex (1,5,8),false,(617411/1000000)⟩⟩, .regular ⟨.polynomial 29,[142, 4, 128],⟨areaIndex (2,5,8),true,(143297/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(143297/500000)⟩, ⟨areaIndex (1,5,8),false,(617411/1000000)⟩, ⟨areaIndex (0,4,9),true,(172551/500000)⟩,
   ⟨areaIndex (0,4,5),true,(84743/250000)⟩, ⟨areaIndex (0,3,5),true,(198413/500000)⟩, ⟨areaIndex (2,7,8),true,(50297/500000)⟩,
   ⟨areaIndex (1,4,8),true,(81137/500000)⟩, ⟨areaIndex (2,4,8),true,(185361/1000000)⟩, ⟨areaIndex (1,4,7),true,(38969/250000)⟩,
   ⟨areaIndex (1,3,7),true,(176229/1000000)⟩, ⟨areaIndex (0,3,8),true,(79873/500000)⟩, ⟨areaIndex (0,4,7),true,(31283/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[13, 52, 129],⟨areaIndex (4,5,7),true,(296489/1000000)⟩⟩, .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [8, 44] ⟨areaIndex (4,8,9),true,(4757/50000)⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (0,2,5),true,(84743/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[126, 153, 165, 40, 174, 90, 10],⟨areaIndex (2,4,7),true,(52103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[127, 154, 166, 41, 21, 160, 143],⟨areaIndex (3,4,7),true,(22047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[128, 155, 167, 42, 7, 17, 3],⟨areaIndex (4,7,9),true,(136299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[127, 53, 174, 47, 170, 13, 145],⟨areaIndex (4,7,8),true,(2051/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[127, 3, 18, 48, 32, 154, 145],⟨areaIndex (3,7,9),true,(36781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[124, 0, 169, 176, 185, 26, 165],⟨areaIndex (1,2,7),true,(18939/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[124, 22, 24, 173, 37, 158, 40],⟨areaIndex (2,3,8),true,(116679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[125, 23, 25, 174, 178, 5, 32],⟨areaIndex (3,7,8),true,(24299/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 140, 161, 25, 29, 42, 1],⟨areaIndex (2,3,7),true,(111529/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(111529/500000)⟩, ⟨areaIndex (3,7,8),true,(24299/200000)⟩, ⟨areaIndex (2,3,8),true,(116679/500000)⟩,
   ⟨areaIndex (1,2,7),true,(18939/200000)⟩, ⟨areaIndex (3,7,9),true,(36781/250000)⟩, ⟨areaIndex (4,7,8),true,(2051/20000)⟩,
   ⟨areaIndex (4,7,9),true,(136299/1000000)⟩, ⟨areaIndex (3,4,7),true,(22047/200000)⟩, ⟨areaIndex (2,4,7),true,(52103/250000)⟩,
   ⟨areaIndex (0,2,5),true,(84743/250000)⟩, ⟨areaIndex (4,8,9),true,(4757/50000)⟩, ⟨areaIndex (4,5,7),true,(296489/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[13, 141, 162, 26, 99, 42, 19],⟨areaIndex (2,4,7),true,(212501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[70, 149, 13, 3, 10, 17],⟨areaIndex (0,5,8),true,(32029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[71, 150, 14, 4, 163, 115],⟨areaIndex (2,4,8),false,(118801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[72, 151, 15, 5, 72],⟨areaIndex (2,5,8),false,(290321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[73, 152, 16, 6, 118, 115],⟨areaIndex (2,8,9),false,(99483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[74, 153, 17, 7, 47, 158],⟨areaIndex (4,5,8),true,(10199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[119, 17, 161, 5, 189, 15],⟨areaIndex (0,2,7),true,(154919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[120, 18, 162, 6, 38, 51],⟨areaIndex (1,5,7),true,(111609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[121, 19, 163, 7, 77, 161],⟨areaIndex (3,5,7),false,(582879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[122, 20, 164, 8, 122],⟨areaIndex (4,5,7),false,(144019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 151, 27, 165, 199, 197, 51],⟨areaIndex (0,1,7),true,(31863/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 152, 12, 159, 41, 42, 14],⟨areaIndex (1,2,8),true,(100287/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(100287/1000000)⟩, ⟨areaIndex (0,1,7),true,(31863/250000)⟩, ⟨areaIndex (4,5,7),false,(144019/250000)⟩,
   ⟨areaIndex (3,5,7),false,(582879/1000000)⟩, ⟨areaIndex (1,5,7),true,(111609/1000000)⟩, ⟨areaIndex (0,2,7),true,(154919/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(10199/100000)⟩, ⟨areaIndex (2,8,9),false,(99483/200000)⟩, ⟨areaIndex (2,5,8),false,(290321/500000)⟩,
   ⟨areaIndex (2,4,8),false,(118801/250000)⟩, ⟨areaIndex (0,5,8),true,(32029/200000)⟩, ⟨areaIndex (2,4,7),true,(212501/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 153, 17, 6, 180, 57, 33],⟨areaIndex (1,3,8),true,(63217/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 154, 18, 7, 174, 56, 13],⟨areaIndex (2,3,8),true,(244843/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[176, 15],⟨areaIndex (1,3,5),true,(144269/200000)⟩⟩, .regular ⟨.polynomial 36,[177, 20],⟨areaIndex (1,4,5),true,(439/625)⟩⟩,
   .regular ⟨.polynomial 37,[33, 17],⟨areaIndex (2,3,5),true,(728939/1000000)⟩⟩, .regular ⟨.polynomial 0,[34, 22],⟨areaIndex (2,4,5),true,(354997/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 192, 180],⟨areaIndex (0,1,8),true,(78363/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 193, 36],⟨areaIndex (0,2,8),true,(348513/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[42, 18, 168],⟨areaIndex (0,3,5),true,(412891/1000000)⟩⟩, .regular ⟨.polynomial 42,[201, 194, 25],⟨areaIndex (0,3,9),true,(83281/250000)⟩⟩,
   .regular ⟨.polynomial 53,[198, 20, 16],⟨areaIndex (0,4,5),true,(71027/200000)⟩⟩, .regular ⟨.polynomial 54,[15, 185, 164],⟨areaIndex (1,5,8),true,(297609/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(297609/1000000)⟩, ⟨areaIndex (0,4,5),true,(71027/200000)⟩, ⟨areaIndex (0,3,9),true,(83281/250000)⟩,
   ⟨areaIndex (0,3,5),true,(412891/1000000)⟩, ⟨areaIndex (0,2,8),true,(348513/1000000)⟩, ⟨areaIndex (0,1,8),true,(78363/250000)⟩,
   ⟨areaIndex (2,4,5),true,(354997/500000)⟩, ⟨areaIndex (2,3,5),true,(728939/1000000)⟩, ⟨areaIndex (1,4,5),true,(439/625)⟩,
   ⟨areaIndex (1,3,5),true,(144269/200000)⟩, ⟨areaIndex (2,3,8),true,(244843/1000000)⟩, ⟨areaIndex (1,3,8),true,(63217/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[93, 10, 172],⟨areaIndex (2,5,8),false,(569157/1000000)⟩⟩, .regular ⟨.polynomial 43,[173, 26, 166],⟨areaIndex (3,5,7),true,(61499/200000)⟩⟩,
   .regular ⟨.polynomial 46,[215, 8, 35, 125, 158],⟨areaIndex (1,2,5),true,(3641/31250)⟩⟩, .regular ⟨.polynomial 6,[0, 186, 196, 10, 138],⟨areaIndex (1,2,3),true,(2713/25000)⟩⟩,
   .regular ⟨.polynomial 8,[211, 179, 204, 189, 25],⟨areaIndex (0,3,4),true,(31799/200000)⟩⟩, .regular ⟨.polynomial 48,[38, 177, 8, 41, 98],⟨areaIndex (0,5,8),true,(82611/500000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 4, 15, 185, 99],⟨areaIndex (1,5,7),true,(14183/125000)⟩⟩, .regular ⟨.polynomial 10,[13, 179, 43, 184, 100],⟨areaIndex (4,5,8),true,(20437/200000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 208, 194, 215, 20, 55, 169],⟨areaIndex (2,7,8),true,(102799/1000000)⟩⟩, .regular ⟨.polynomial 56,[2, 209, 195, 10, 9, 56, 170],⟨areaIndex (5,7,8),true,(96723/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 193, 178, 6, 197, 195, 103],⟨areaIndex (1,4,9),true,(31971/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 190, 42, 44, 215, 17, 104],⟨areaIndex (0,4,7),true,(1303/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(1303/10000)⟩, ⟨areaIndex (1,4,9),true,(31971/250000)⟩, ⟨areaIndex (5,7,8),true,(96723/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(102799/1000000)⟩, ⟨areaIndex (4,5,8),true,(20437/200000)⟩, ⟨areaIndex (1,5,7),true,(14183/125000)⟩,
   ⟨areaIndex (0,5,8),true,(82611/500000)⟩, ⟨areaIndex (0,3,4),true,(31799/200000)⟩, ⟨areaIndex (1,2,3),true,(2713/25000)⟩,
   ⟨areaIndex (1,2,5),true,(3641/31250)⟩, ⟨areaIndex (3,5,7),true,(61499/200000)⟩, ⟨areaIndex (2,5,8),false,(569157/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[7, 48, 187, 45, 212, 19, 149],⟨areaIndex (0,3,8),true,(20543/125000)⟩⟩, .regular ⟨.polynomial 19,[38, 10, 199, 20, 24, 192, 12],⟨areaIndex (1,3,7),true,(92649/500000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 11, 200, 20, 56, 193, 13],⟨areaIndex (1,4,7),true,(163521/1000000)⟩⟩, .regular ⟨.polynomial 22,[222, 187, 215, 22, 19, 192, 168],⟨areaIndex (2,4,8),true,(187181/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 188, 45, 25, 202, 193, 31],⟨areaIndex (1,4,8),true,(167839/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 11, 189],⟨areaIndex (0,3,5),true,(211283/500000)⟩⟩,
   .regular ⟨.polynomial 50,[218, 12, 10],⟨areaIndex (0,4,5),true,(360407/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 216, 49],⟨areaIndex (0,4,9),true,(359599/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[162, 3, 12],⟨areaIndex (1,5,8),false,(611553/1000000)⟩⟩, .regular ⟨.polynomial 29,[200, 12, 11],⟨areaIndex (2,5,8),true,(146261/500000)⟩⟩,
   .regular ⟨.polynomial 30,[194, 47, 12],⟨areaIndex (3,5,7),true,(155609/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 52, 13],⟨areaIndex (4,5,7),true,(150729/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(150729/500000)⟩, ⟨areaIndex (3,5,7),true,(155609/500000)⟩, ⟨areaIndex (2,5,8),true,(146261/500000)⟩,
   ⟨areaIndex (1,5,8),false,(611553/1000000)⟩, ⟨areaIndex (0,4,9),true,(359599/1000000)⟩, ⟨areaIndex (0,4,5),true,(360407/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(211283/500000)⟩, ⟨areaIndex (1,4,8),true,(167839/1000000)⟩, ⟨areaIndex (2,4,8),true,(187181/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(163521/1000000)⟩, ⟨areaIndex (1,3,7),true,(92649/500000)⟩, ⟨areaIndex (0,3,8),true,(20543/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [8, 43] ⟨areaIndex (4,8,9),true,(96167/1000000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,2,5),true,(360407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[185, 212, 224, 39, 21, 218, 201],⟨areaIndex (3,4,7),true,(110287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[186, 213, 225, 40, 7, 16, 2],⟨areaIndex (4,7,9),true,(69603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[185, 52, 232, 45, 228, 12, 203],⟨areaIndex (4,7,8),true,(102739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[185, 52, 17, 46, 31, 212, 203],⟨areaIndex (3,7,9),true,(150881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[182, 0, 227, 234, 243, 26, 223],⟨areaIndex (1,2,7),true,(94833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[182, 23, 25, 231, 235, 4, 8],⟨areaIndex (3,7,8),true,(30709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 22, 218, 25, 28, 39, 42],⟨areaIndex (2,3,7),true,(713/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[12, 23, 219, 26, 156, 39, 17],⟨areaIndex (2,4,7),true,(42877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[127, 11, 213, 1, 31, 43],⟨areaIndex (1,5,7),true,(56971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[128, 207, 13, 45, 9, 17],⟨areaIndex (0,5,8),true,(86619/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(86619/500000)⟩, ⟨areaIndex (1,5,7),true,(56971/500000)⟩, ⟨areaIndex (2,4,7),true,(42877/200000)⟩,
   ⟨areaIndex (2,3,7),true,(713/3125)⟩, ⟨areaIndex (3,7,8),true,(30709/250000)⟩, ⟨areaIndex (1,2,7),true,(94833/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(150881/1000000)⟩, ⟨areaIndex (4,7,8),true,(102739/1000000)⟩, ⟨areaIndex (4,7,9),true,(69603/500000)⟩,
   ⟨areaIndex (3,4,7),true,(110287/1000000)⟩, ⟨areaIndex (0,2,5),true,(360407/1000000)⟩, ⟨areaIndex (4,8,9),true,(96167/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[129, 208, 14, 46, 221, 173],⟨areaIndex (2,4,8),false,(117167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[130, 209, 15, 47, 175, 172],⟨areaIndex (2,8,9),false,(247127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[131, 210, 16, 48, 44, 215],⟨areaIndex (4,5,8),true,(102793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[176, 15, 218, 5, 246, 13],⟨areaIndex (0,2,7),true,(160857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[177, 16, 219, 6, 133, 217],⟨areaIndex (3,5,7),false,(29047/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[178, 17, 220, 7, 178],⟨areaIndex (4,5,7),false,(35887/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[41, 32, 33, 221, 255, 253, 47],⟨areaIndex (0,1,7),true,(129021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 33, 11, 215, 39, 40, 12],⟨areaIndex (1,2,8),true,(20339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 34, 15, 5, 236, 53, 30],⟨areaIndex (1,3,8),true,(255693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 35, 16, 6, 230, 52, 12],⟨areaIndex (2,3,8),true,(123653/500000)⟩⟩,
   .regular ⟨.polynomial 35,[232, 14],⟨areaIndex (1,3,5),true,(361343/500000)⟩⟩, .regular ⟨.polynomial 36,[233, 18],⟨areaIndex (1,4,5),true,(702589/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(702589/1000000)⟩, ⟨areaIndex (1,3,5),true,(361343/500000)⟩, ⟨areaIndex (2,3,8),true,(123653/500000)⟩,
   ⟨areaIndex (1,3,8),true,(255693/1000000)⟩, ⟨areaIndex (1,2,8),true,(20339/200000)⟩, ⟨areaIndex (0,1,7),true,(129021/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(35887/62500)⟩, ⟨areaIndex (3,5,7),false,(29047/50000)⟩, ⟨areaIndex (0,2,7),true,(160857/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102793/1000000)⟩, ⟨areaIndex (2,8,9),false,(247127/500000)⟩, ⟨areaIndex (2,4,8),false,(117167/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[39, 16],⟨areaIndex (2,3,5),true,(146497/200000)⟩⟩, .regular ⟨.polynomial 0,[40, 20],⟨areaIndex (2,4,5),true,(178097/250000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 248, 236],⟨areaIndex (0,1,8),true,(315021/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 249, 42],⟨areaIndex (0,2,8),true,(22291/62500)⟩⟩,
   .regular ⟨.polynomial 41,[39, 16, 224],⟨areaIndex (0,3,5),true,(215291/500000)⟩⟩, .regular ⟨.polynomial 42,[257, 250, 23],⟨areaIndex (0,3,9),true,(336881/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[254, 18, 15],⟨areaIndex (0,4,5),true,(369031/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 241, 45],⟨areaIndex (1,5,8),true,(60733/200000)⟩⟩,
   .regular ⟨.polynomial 2,[149, 10, 228],⟨areaIndex (2,5,8),false,(283347/500000)⟩⟩, .regular ⟨.polynomial 43,[229, 25, 47],⟨areaIndex (3,5,7),true,(312559/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[271, 8, 32, 181, 214],⟨areaIndex (1,2,5),true,(29849/250000)⟩⟩, .regular ⟨.polynomial 6,[0, 242, 252, 10, 194],⟨areaIndex (1,2,3),true,(21869/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21869/200000)⟩, ⟨areaIndex (1,2,5),true,(29849/250000)⟩, ⟨areaIndex (3,5,7),true,(312559/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(283347/500000)⟩, ⟨areaIndex (1,5,8),true,(60733/200000)⟩, ⟨areaIndex (0,4,5),true,(369031/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(336881/1000000)⟩, ⟨areaIndex (0,3,5),true,(215291/500000)⟩, ⟨areaIndex (0,2,8),true,(22291/62500)⟩,
   ⟨areaIndex (0,1,8),true,(315021/1000000)⟩, ⟨areaIndex (2,4,5),true,(178097/250000)⟩, ⟨areaIndex (2,3,5),true,(146497/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[267, 235, 260, 245, 23],⟨areaIndex (0,3,4),true,(40303/250000)⟩⟩, .regular ⟨.polynomial 48,[35, 233, 8, 39, 154],⟨areaIndex (0,5,8),true,(10989/62500)⟩⟩,
   .regular ⟨.polynomial 55,[3, 4, 15, 241, 155],⟨areaIndex (1,5,7),true,(23049/200000)⟩⟩, .regular ⟨.polynomial 10,[13, 235, 41, 240, 156],⟨areaIndex (4,5,8),true,(103039/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[33, 264, 250, 271, 20, 52, 225],⟨areaIndex (2,7,8),true,(51827/500000)⟩⟩, .regular ⟨.polynomial 56,[2, 265, 251, 10, 9, 53, 226],⟨areaIndex (5,7,8),true,(25313/250000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 249, 234, 6, 253, 251, 159],⟨areaIndex (1,4,9),true,(64077/500000)⟩⟩, .regular ⟨.polynomial 57,[253, 41, 265, 8, 16, 246, 10],⟨areaIndex (0,1,7),true,(65219/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 247, 41, 42, 272, 18, 161],⟨areaIndex (0,4,7),true,(133399/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 47, 244, 43, 269, 20, 206],⟨areaIndex (0,3,8),true,(33757/200000)⟩⟩,
   .regular ⟨.polynomial 58,[274, 48, 38, 44, 0, 249, 163],⟨areaIndex (0,7,8),true,(9611/100000)⟩⟩, .regular ⟨.polynomial 19,[39, 12, 257, 22, 26, 250, 14],⟨areaIndex (1,3,7),true,(188049/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(188049/1000000)⟩, ⟨areaIndex (0,7,8),true,(9611/100000)⟩, ⟨areaIndex (0,3,8),true,(33757/200000)⟩,
   ⟨areaIndex (0,4,7),true,(133399/1000000)⟩, ⟨areaIndex (0,1,7),true,(65219/500000)⟩, ⟨areaIndex (1,4,9),true,(64077/500000)⟩,
   ⟨areaIndex (5,7,8),true,(25313/250000)⟩, ⟨areaIndex (2,7,8),true,(51827/500000)⟩, ⟨areaIndex (4,5,8),true,(103039/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(23049/200000)⟩, ⟨areaIndex (0,5,8),true,(10989/62500)⟩, ⟨areaIndex (0,3,4),true,(40303/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[43, 13, 258, 22, 55, 251, 15],⟨areaIndex (1,4,7),true,(166099/1000000)⟩⟩, .regular ⟨.polynomial 22,[280, 245, 273, 24, 21, 250, 226],⟨areaIndex (2,4,8),true,(2944/15625)⟩⟩,
   .regular ⟨.polynomial 49,[1, 246, 45, 27, 260, 251, 33],⟨areaIndex (1,4,8),true,(42321/250000)⟩⟩, .regular ⟨.polynomial 59,[7, 4, 261],⟨areaIndex (0,1,8),true,(79887/250000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 14, 248],⟨areaIndex (0,3,5),true,(437609/1000000)⟩⟩, .regular ⟨.polynomial 50,[277, 15, 13],⟨areaIndex (0,4,5),true,(371863/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 275, 50],⟨areaIndex (0,4,9),true,(73121/200000)⟩⟩, .regular ⟨.polynomial 28,[221, 4, 15],⟨areaIndex (1,5,8),false,(304627/500000)⟩⟩,
   .regular ⟨.polynomial 29,[259, 15, 14],⟨areaIndex (2,5,8),true,(148953/500000)⟩⟩, .regular ⟨.polynomial 30,[253, 49, 15],⟨areaIndex (3,5,7),true,(9909/31250)⟩⟩,
   .regular ⟨.polynomial 31,[18, 53, 16],⟨areaIndex (4,5,7),true,(30703/100000)⟩⟩, .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [9, 45] ⟨areaIndex (4,8,9),true,(12173/125000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(12173/125000)⟩, ⟨areaIndex (4,5,7),true,(30703/100000)⟩, ⟨areaIndex (3,5,7),true,(9909/31250)⟩,
   ⟨areaIndex (2,5,8),true,(148953/500000)⟩, ⟨areaIndex (1,5,8),false,(304627/500000)⟩, ⟨areaIndex (0,4,9),true,(73121/200000)⟩,
   ⟨areaIndex (0,4,5),true,(371863/1000000)⟩, ⟨areaIndex (0,3,5),true,(437609/1000000)⟩, ⟨areaIndex (0,1,8),true,(79887/250000)⟩,
   ⟨areaIndex (1,4,8),true,(42321/250000)⟩, ⟨areaIndex (2,4,8),true,(2944/15625)⟩, ⟨areaIndex (1,4,7),true,(166099/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[6],⟨areaIndex (0,2,5),true,(371863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[244, 271, 14, 17, 24, 277, 260],⟨areaIndex (3,4,7),true,(55433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[245, 272, 15, 18, 7, 19, 2],⟨areaIndex (4,7,9),true,(141133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[244, 54, 291, 47, 287, 13, 262],⟨areaIndex (4,7,8),true,(51433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[244, 54, 19, 48, 34, 271, 262],⟨areaIndex (3,7,9),true,(152307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[241, 0, 286, 293, 302, 29, 282],⟨areaIndex (1,2,7),true,(94931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[241, 26, 28, 290, 294, 4, 8],⟨areaIndex (3,7,8),true,(123907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 25, 277, 28, 31, 42, 45],⟨areaIndex (2,3,7),true,(230561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[12, 26, 278, 29, 215, 42, 18],⟨areaIndex (2,4,7),true,(43123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[186, 11, 272, 1, 34, 46],⟨areaIndex (1,5,7),true,(57921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[187, 266, 13, 48, 9, 17],⟨areaIndex (0,5,8),true,(90931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[188, 267, 14, 49, 280, 232],⟨areaIndex (2,4,8),false,(115683/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(115683/250000)⟩, ⟨areaIndex (0,5,8),true,(90931/500000)⟩, ⟨areaIndex (1,5,7),true,(57921/500000)⟩,
   ⟨areaIndex (2,4,7),true,(43123/200000)⟩, ⟨areaIndex (2,3,7),true,(230561/1000000)⟩, ⟨areaIndex (3,7,8),true,(123907/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(94931/1000000)⟩, ⟨areaIndex (3,7,9),true,(152307/1000000)⟩, ⟨areaIndex (4,7,8),true,(51433/500000)⟩,
   ⟨areaIndex (4,7,9),true,(141133/1000000)⟩, ⟨areaIndex (3,4,7),true,(55433/500000)⟩, ⟨areaIndex (0,2,5),true,(371863/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[189, 268, 15, 50, 234, 231],⟨areaIndex (2,8,9),false,(491383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[190, 269, 16, 51, 47, 274],⟨areaIndex (4,5,8),true,(103591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[235, 15, 277, 5, 305, 13],⟨areaIndex (0,2,7),true,(164161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[236, 16, 278, 6, 192, 276],⟨areaIndex (3,5,7),false,(23187/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[237, 17, 279, 7, 237],⟨areaIndex (4,5,7),false,(286481/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 35, 10, 273, 41, 42, 11],⟨areaIndex (1,2,8),true,(51339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 36, 14, 4, 294, 55, 30],⟨areaIndex (1,3,8),true,(256851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 37, 15, 5, 288, 54, 11],⟨areaIndex (2,3,8),true,(124471/500000)⟩⟩,
   .regular ⟨.polynomial 35,[290, 13],⟨areaIndex (1,3,5),true,(723757/1000000)⟩⟩, .regular ⟨.polynomial 36,[291, 17],⟨areaIndex (1,4,5),true,(175679/250000)⟩⟩,
   .regular ⟨.polynomial 37,[41, 15],⟨areaIndex (2,3,5),true,(734411/1000000)⟩⟩, .regular ⟨.polynomial 0,[42, 19],⟨areaIndex (2,4,5),true,(71337/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(71337/100000)⟩, ⟨areaIndex (2,3,5),true,(734411/1000000)⟩, ⟨areaIndex (1,4,5),true,(175679/250000)⟩,
   ⟨areaIndex (1,3,5),true,(723757/1000000)⟩, ⟨areaIndex (2,3,8),true,(124471/500000)⟩, ⟨areaIndex (1,3,8),true,(256851/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(51339/500000)⟩, ⟨areaIndex (4,5,7),false,(286481/500000)⟩, ⟨areaIndex (3,5,7),false,(23187/40000)⟩,
   ⟨areaIndex (0,2,7),true,(164161/1000000)⟩, ⟨areaIndex (4,5,8),true,(103591/1000000)⟩, ⟨areaIndex (2,8,9),false,(491383/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[9, 37, 43],⟨areaIndex (0,2,8),true,(14557/40000)⟩⟩, .regular ⟨.polynomial 41,[39, 14, 281],⟨areaIndex (0,3,5),true,(443647/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[314, 307, 21],⟨areaIndex (0,3,9),true,(338307/1000000)⟩⟩, .regular ⟨.polynomial 53,[311, 16, 13],⟨areaIndex (0,4,5),true,(378453/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 298, 46],⟨areaIndex (1,5,8),true,(155047/500000)⟩⟩, .regular ⟨.polynomial 2,[206, 9, 285],⟨areaIndex (2,5,8),false,(282529/500000)⟩⟩,
   .regular ⟨.polynomial 43,[286, 23, 48],⟨areaIndex (3,5,7),true,(318159/1000000)⟩⟩, .regular ⟨.polynomial 60,[328, 8, 30, 55, 272],⟨areaIndex (1,2,5),true,(30289/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 299, 309, 9, 251],⟨areaIndex (1,2,3),true,(54909/500000)⟩⟩, .regular ⟨.polynomial 8,[324, 292, 317, 302, 21],⟨areaIndex (0,3,4),true,(2041/12500)⟩⟩,
   .regular ⟨.polynomial 48,[33, 290, 8, 37, 211],⟨areaIndex (0,5,8),true,(91923/500000)⟩⟩, .regular ⟨.polynomial 55,[3, 4, 14, 298, 212],⟨areaIndex (1,5,7),true,(11671/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(11671/100000)⟩, ⟨areaIndex (0,5,8),true,(91923/500000)⟩, ⟨areaIndex (0,3,4),true,(2041/12500)⟩,
   ⟨areaIndex (1,2,3),true,(54909/500000)⟩, ⟨areaIndex (1,2,5),true,(30289/250000)⟩, ⟨areaIndex (3,5,7),true,(318159/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(282529/500000)⟩, ⟨areaIndex (1,5,8),true,(155047/500000)⟩, ⟨areaIndex (0,4,5),true,(378453/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(338307/1000000)⟩, ⟨areaIndex (0,3,5),true,(443647/1000000)⟩, ⟨areaIndex (0,2,8),true,(14557/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[12, 292, 39, 297, 213],⟨areaIndex (4,5,8),true,(25923/250000)⟩⟩, .regular ⟨.polynomial 12,[31, 321, 307, 328, 19, 52, 282],⟨areaIndex (2,7,8),true,(104199/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 322, 308, 10, 9, 53, 283],⟨areaIndex (5,7,8),true,(104617/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 306, 291, 6, 310, 308, 216],⟨areaIndex (1,4,9),true,(12831/100000)⟩⟩,
   .regular ⟨.polynomial 57,[310, 39, 53, 8, 48, 303, 10],⟨areaIndex (0,1,7),true,(134403/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 304, 39, 40, 329, 17, 218],⟨areaIndex (0,4,7),true,(67671/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 45, 301, 41, 326, 19, 263],⟨areaIndex (0,3,8),true,(4297/25000)⟩⟩, .regular ⟨.polynomial 58,[331, 46, 36, 42, 0, 306, 220],⟨areaIndex (0,7,8),true,(9897/100000)⟩⟩,
   .regular ⟨.polynomial 19,[37, 12, 314, 21, 25, 307, 14],⟨areaIndex (1,3,7),true,(94857/500000)⟩⟩, .regular ⟨.polynomial 20,[41, 13, 315, 21, 54, 308, 15],⟨areaIndex (1,4,7),true,(167327/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[337, 302, 330, 23, 21, 307, 283],⟨areaIndex (2,4,8),true,(189387/1000000)⟩⟩, .regular ⟨.polynomial 49,[1, 303, 43, 26, 317, 308, 31],⟨areaIndex (1,4,8),true,(170199/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(170199/1000000)⟩, ⟨areaIndex (2,4,8),true,(189387/1000000)⟩, ⟨areaIndex (1,4,7),true,(167327/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(94857/500000)⟩, ⟨areaIndex (0,7,8),true,(9897/100000)⟩, ⟨areaIndex (0,3,8),true,(4297/25000)⟩,
   ⟨areaIndex (0,4,7),true,(67671/500000)⟩, ⟨areaIndex (0,1,7),true,(134403/1000000)⟩, ⟨areaIndex (1,4,9),true,(12831/100000)⟩,
   ⟨areaIndex (5,7,8),true,(104617/1000000)⟩, ⟨areaIndex (2,7,8),true,(104199/1000000)⟩, ⟨areaIndex (4,5,8),true,(25923/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 59,[7, 4, 318],⟨areaIndex (0,1,8),true,(326373/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 14, 305],⟨areaIndex (0,3,5),true,(224363/500000)⟩⟩,
   .regular ⟨.polynomial 50,[334, 15, 13],⟨areaIndex (0,4,5),true,(190269/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 332, 48],⟨areaIndex (0,4,9),true,(14779/40000)⟩⟩,
   .regular ⟨.polynomial 28,[278, 4, 15],⟨areaIndex (1,5,8),false,(303843/500000)⟩⟩, .regular ⟨.polynomial 29,[316, 15, 14],⟨areaIndex (2,5,8),true,(37727/125000)⟩⟩,
   .regular ⟨.polynomial 30,[310, 47, 15],⟨areaIndex (3,5,7),true,(80381/250000)⟩⟩, .regular ⟨.polynomial 31,[18, 51, 16],⟨areaIndex (4,5,7),true,(12447/40000)⟩⟩,
   .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [9, 43] ⟨areaIndex (4,8,9),true,(98417/1000000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,2,5),true,(190269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[301, 328, 14, 17, 24, 334, 317],⟨areaIndex (3,4,7),true,(111403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[302, 329, 15, 18, 7, 19, 2],⟨areaIndex (4,7,9),true,(71291/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(71291/500000)⟩, ⟨areaIndex (3,4,7),true,(111403/1000000)⟩, ⟨areaIndex (0,2,5),true,(190269/500000)⟩,
   ⟨areaIndex (4,8,9),true,(98417/1000000)⟩, ⟨areaIndex (4,5,7),true,(12447/40000)⟩, ⟨areaIndex (3,5,7),true,(80381/250000)⟩,
   ⟨areaIndex (2,5,8),true,(37727/125000)⟩, ⟨areaIndex (1,5,8),false,(303843/500000)⟩, ⟨areaIndex (0,4,9),true,(14779/40000)⟩,
   ⟨areaIndex (0,4,5),true,(190269/500000)⟩, ⟨areaIndex (0,3,5),true,(224363/500000)⟩, ⟨areaIndex (0,1,8),true,(326373/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[301, 52, 348, 45, 344, 13, 319],⟨areaIndex (4,7,8),true,(102967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[301, 52, 19, 46, 34, 328, 319],⟨areaIndex (3,7,9),true,(38249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[298, 0, 343, 350, 359, 29, 339],⟨areaIndex (1,2,7),true,(94987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[298, 26, 28, 347, 351, 4, 8],⟨areaIndex (3,7,8),true,(124751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 25, 334, 28, 31, 41, 44],⟨areaIndex (2,3,7),true,(1857/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[12, 26, 335, 29, 272, 41, 18],⟨areaIndex (2,4,7),true,(216423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[243, 11, 329, 1, 34, 45],⟨areaIndex (1,5,7),true,(117159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[244, 323, 13, 47, 9, 17],⟨areaIndex (0,5,8),true,(94169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[245, 324, 14, 48, 337, 289],⟨areaIndex (2,4,8),false,(458421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[246, 325, 15, 49, 291, 288],⟨areaIndex (2,8,9),false,(244649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[247, 326, 16, 50, 46, 331],⟨areaIndex (4,5,8),true,(26023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[292, 15, 334, 5, 362, 13],⟨areaIndex (0,2,7),true,(20829/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20829/125000)⟩, ⟨areaIndex (4,5,8),true,(26023/250000)⟩, ⟨areaIndex (2,8,9),false,(244649/500000)⟩,
   ⟨areaIndex (2,4,8),false,(458421/1000000)⟩, ⟨areaIndex (0,5,8),true,(94169/500000)⟩, ⟨areaIndex (1,5,7),true,(117159/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(216423/1000000)⟩, ⟨areaIndex (2,3,7),true,(1857/8000)⟩, ⟨areaIndex (3,7,8),true,(124751/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(94987/1000000)⟩, ⟨areaIndex (3,7,9),true,(38249/250000)⟩, ⟨areaIndex (4,7,8),true,(102967/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[293, 16, 335, 6, 249, 333],⟨areaIndex (3,5,7),false,(144711/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[294, 17, 336, 7, 294],⟨areaIndex (4,5,7),false,(286077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 35, 10, 330, 41, 42, 11],⟨areaIndex (1,2,8),true,(103307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 36, 14, 4, 351, 54, 30],⟨areaIndex (1,3,8),true,(128821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 37, 15, 5, 345, 53, 11],⟨areaIndex (2,3,8),true,(62491/250000)⟩⟩, .regular ⟨.polynomial 35,[347, 13],⟨areaIndex (1,3,5),true,(724601/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[348, 17],⟨areaIndex (1,4,5),true,(702817/1000000)⟩⟩, .regular ⟨.polynomial 37,[41, 15],⟨areaIndex (2,3,5),true,(3679/5000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 19],⟨areaIndex (2,4,5),true,(22313/31250)⟩⟩, .regular ⟨.polynomial 40,[9, 37, 43],⟨areaIndex (0,2,8),true,(369801/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 14, 338],⟨areaIndex (0,3,5),true,(226609/500000)⟩⟩, .regular ⟨.polynomial 42,[371, 364, 21],⟨areaIndex (0,3,9),true,(84749/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(84749/250000)⟩, ⟨areaIndex (0,3,5),true,(226609/500000)⟩, ⟨areaIndex (0,2,8),true,(369801/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(22313/31250)⟩, ⟨areaIndex (2,3,5),true,(3679/5000)⟩, ⟨areaIndex (1,4,5),true,(702817/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(724601/1000000)⟩, ⟨areaIndex (2,3,8),true,(62491/250000)⟩, ⟨areaIndex (1,3,8),true,(128821/500000)⟩,
   ⟨areaIndex (1,2,8),true,(103307/1000000)⟩, ⟨areaIndex (4,5,7),false,(286077/500000)⟩, ⟨areaIndex (3,5,7),false,(144711/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[368, 16, 13],⟨areaIndex (0,4,5),true,(38543/100000)⟩⟩, .regular ⟨.polynomial 54,[18, 355, 46],⟨areaIndex (1,5,8),true,(39347/125000)⟩⟩,
   .regular ⟨.polynomial 2,[263, 9, 342],⟨areaIndex (2,5,8),false,(141009/250000)⟩⟩, .regular ⟨.polynomial 43,[343, 23, 48],⟨areaIndex (3,5,7),true,(5037/15625)⟩⟩,
   .regular ⟨.polynomial 60,[385, 8, 30, 55, 329],⟨areaIndex (1,2,5),true,(24511/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 356, 366, 9, 308],⟨areaIndex (1,2,3),true,(3443/31250)⟩⟩,
   .regular ⟨.polynomial 8,[381, 349, 374, 359, 21],⟨areaIndex (0,3,4),true,(10301/62500)⟩⟩, .regular ⟨.polynomial 48,[33, 347, 8, 37, 268],⟨areaIndex (0,5,8),true,(23729/125000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 4, 14, 355, 269],⟨areaIndex (1,5,7),true,(3683/31250)⟩⟩, .regular ⟨.polynomial 10,[12, 349, 39, 354, 270],⟨areaIndex (4,5,8),true,(104159/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 378, 364, 385, 19, 52, 339],⟨areaIndex (2,7,8),true,(52273/500000)⟩⟩, .regular ⟨.polynomial 56,[2, 379, 365, 10, 9, 53, 340],⟨areaIndex (5,7,8),true,(107/1000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(107/1000)⟩, ⟨areaIndex (2,7,8),true,(52273/500000)⟩, ⟨areaIndex (4,5,8),true,(104159/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(3683/31250)⟩, ⟨areaIndex (0,5,8),true,(23729/125000)⟩, ⟨areaIndex (0,3,4),true,(10301/62500)⟩,
   ⟨areaIndex (1,2,3),true,(3443/31250)⟩, ⟨areaIndex (1,2,5),true,(24511/200000)⟩, ⟨areaIndex (3,5,7),true,(5037/15625)⟩,
   ⟨areaIndex (2,5,8),false,(141009/250000)⟩, ⟨areaIndex (1,5,8),true,(39347/125000)⟩, ⟨areaIndex (0,4,5),true,(38543/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[15, 388, 11, 373, 38, 56, 336],⟨areaIndex (1,5,9),true,(177299/1000000)⟩⟩, .regular ⟨.polynomial 16,[18, 364, 349, 7, 0, 366, 274],⟨areaIndex (1,4,9),true,(64337/500000)⟩⟩,
   .regular ⟨.polynomial 57,[368, 40, 54, 9, 49, 361, 11],⟨areaIndex (0,1,7),true,(69031/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 362, 40, 41, 387, 18, 276],⟨areaIndex (0,4,7),true,(136851/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 46, 359, 42, 384, 20, 321],⟨areaIndex (0,3,8),true,(174191/1000000)⟩⟩, .regular ⟨.polynomial 58,[389, 47, 37, 43, 0, 364, 278],⟨areaIndex (0,7,8),true,(101147/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 13, 372, 22, 26, 365, 15],⟨areaIndex (1,3,7),true,(190907/1000000)⟩⟩, .regular ⟨.polynomial 20,[42, 14, 373, 22, 55, 366, 16],⟨areaIndex (1,4,7),true,(33633/200000)⟩⟩,
   .regular ⟨.polynomial 22,[395, 360, 388, 24, 22, 365, 341],⟨areaIndex (2,4,8),true,(38031/200000)⟩⟩, .regular ⟨.polynomial 49,[1, 361, 44, 27, 375, 366, 32],⟨areaIndex (1,4,8),true,(85427/500000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 4, 376],⟨areaIndex (0,1,8),true,(332209/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 15, 363],⟨areaIndex (0,3,5),true,(457023/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(457023/1000000)⟩, ⟨areaIndex (0,1,8),true,(332209/1000000)⟩, ⟨areaIndex (1,4,8),true,(85427/500000)⟩,
   ⟨areaIndex (2,4,8),true,(38031/200000)⟩, ⟨areaIndex (1,4,7),true,(33633/200000)⟩, ⟨areaIndex (1,3,7),true,(190907/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101147/1000000)⟩, ⟨areaIndex (0,3,8),true,(174191/1000000)⟩, ⟨areaIndex (0,4,7),true,(136851/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(69031/500000)⟩, ⟨areaIndex (1,4,9),true,(64337/500000)⟩, ⟨areaIndex (1,5,9),true,(177299/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[392, 16, 14],⟨areaIndex (0,4,5),true,(386991/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 390, 49],⟨areaIndex (0,4,9),true,(372433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[336, 4, 16],⟨areaIndex (1,5,8),false,(151641/250000)⟩⟩, .regular ⟨.polynomial 29,[374, 16, 15],⟨areaIndex (2,5,8),true,(152273/500000)⟩⟩,
   .regular ⟨.polynomial 30,[368, 48, 16],⟨areaIndex (3,5,7),true,(324751/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 52, 17],⟨areaIndex (4,5,7),true,(157063/500000)⟩⟩,
   .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [9, 44] ⟨areaIndex (4,8,9),true,(24801/250000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,2,5),true,(386991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[359, 386, 14, 17, 25, 392, 375],⟨areaIndex (3,4,7),true,(111807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[360, 387, 15, 18, 7, 19, 2],⟨areaIndex (4,7,9),true,(143721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[359, 53, 406, 46, 402, 13, 377],⟨areaIndex (4,7,8),true,(51523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[359, 53, 19, 47, 35, 386, 377],⟨areaIndex (3,7,9),true,(15339/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15339/100000)⟩, ⟨areaIndex (4,7,8),true,(51523/500000)⟩, ⟨areaIndex (4,7,9),true,(143721/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(111807/1000000)⟩, ⟨areaIndex (0,2,5),true,(386991/1000000)⟩, ⟨areaIndex (4,8,9),true,(24801/250000)⟩,
   ⟨areaIndex (4,5,7),true,(157063/500000)⟩, ⟨areaIndex (3,5,7),true,(324751/1000000)⟩, ⟨areaIndex (2,5,8),true,(152273/500000)⟩,
   ⟨areaIndex (1,5,8),false,(151641/250000)⟩, ⟨areaIndex (0,4,9),true,(372433/1000000)⟩, ⟨areaIndex (0,4,5),true,(386991/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[356, 0, 401, 408, 417, 30, 397],⟨areaIndex (1,2,7),true,(95029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[356, 27, 29, 405, 409, 4, 8],⟨areaIndex (3,7,8),true,(62689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 26, 392, 29, 32, 42, 45],⟨areaIndex (2,3,7),true,(233259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[12, 27, 393, 30, 330, 42, 18],⟨areaIndex (2,4,7),true,(3391/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[301, 11, 387, 1, 35, 46],⟨areaIndex (1,5,7),true,(59089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[302, 381, 13, 48, 9, 17],⟨areaIndex (0,5,8),true,(12071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[303, 382, 14, 49, 395, 347],⟨areaIndex (2,4,8),false,(455411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[304, 383, 15, 50, 349, 346],⟨areaIndex (2,8,9),false,(243921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[305, 384, 16, 51, 47, 389],⟨areaIndex (4,5,8),true,(104439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[350, 15, 392, 5, 420, 13],⟨areaIndex (0,2,7),true,(1053/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[351, 16, 393, 6, 307, 391],⟨areaIndex (3,5,7),false,(23129/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[352, 17, 394, 7, 352],⟨areaIndex (4,5,7),false,(571553/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(571553/1000000)⟩, ⟨areaIndex (3,5,7),false,(23129/40000)⟩, ⟨areaIndex (0,2,7),true,(1053/6250)⟩,
   ⟨areaIndex (4,5,8),true,(104439/1000000)⟩, ⟨areaIndex (2,8,9),false,(243921/500000)⟩, ⟨areaIndex (2,4,8),false,(455411/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(12071/62500)⟩, ⟨areaIndex (1,5,7),true,(59089/500000)⟩, ⟨areaIndex (2,4,7),true,(3391/15625)⟩,
   ⟨areaIndex (2,3,7),true,(233259/1000000)⟩, ⟨areaIndex (3,7,8),true,(62689/500000)⟩, ⟨areaIndex (1,2,7),true,(95029/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 36, 10, 388, 42, 43, 11],⟨areaIndex (1,2,8),true,(519/5000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 37, 14, 4, 409, 55, 30],⟨areaIndex (1,3,8),true,(258237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 38, 15, 5, 403, 54, 11],⟨areaIndex (2,3,8),true,(125357/500000)⟩⟩, .regular ⟨.polynomial 35,[405, 13],⟨areaIndex (1,3,5),true,(181307/250000)⟩⟩,
   .regular ⟨.polynomial 36,[406, 17],⟨areaIndex (1,4,5),true,(43931/62500)⟩⟩, .regular ⟨.polynomial 37,[42, 15],⟨areaIndex (2,3,5),true,(368387/500000)⟩⟩,
   .regular ⟨.polynomial 0,[43, 19],⟨areaIndex (2,4,5),true,(357221/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 37, 44],⟨areaIndex (0,2,8),true,(374173/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 14, 396],⟨areaIndex (0,3,5),true,(460327/1000000)⟩⟩, .regular ⟨.polynomial 42,[429, 422, 21],⟨areaIndex (0,3,9),true,(33939/100000)⟩⟩,
   .regular ⟨.polynomial 53,[426, 16, 13],⟨areaIndex (0,4,5),true,(15623/40000)⟩⟩, .regular ⟨.polynomial 54,[18, 413, 47],⟨areaIndex (1,5,8),true,(159089/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(159089/500000)⟩, ⟨areaIndex (0,4,5),true,(15623/40000)⟩, ⟨areaIndex (0,3,9),true,(33939/100000)⟩,
   ⟨areaIndex (0,3,5),true,(460327/1000000)⟩, ⟨areaIndex (0,2,8),true,(374173/1000000)⟩, ⟨areaIndex (2,4,5),true,(357221/500000)⟩,
   ⟨areaIndex (2,3,5),true,(368387/500000)⟩, ⟨areaIndex (1,4,5),true,(43931/62500)⟩, ⟨areaIndex (1,3,5),true,(181307/250000)⟩,
   ⟨areaIndex (2,3,8),true,(125357/500000)⟩, ⟨areaIndex (1,3,8),true,(258237/1000000)⟩, ⟨areaIndex (1,2,8),true,(519/5000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 2,[321, 9, 400],⟨areaIndex (2,5,8),false,(281643/500000)⟩⟩, .regular ⟨.polynomial 43,[401, 23, 49],⟨areaIndex (3,5,7),true,(162689/500000)⟩⟩,
   .regular ⟨.polynomial 60,[443, 8, 30, 56, 387],⟨areaIndex (1,2,5),true,(61799/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 414, 424, 9, 366],⟨areaIndex (1,2,3),true,(22087/200000)⟩⟩,
   .regular ⟨.polynomial 8,[439, 407, 432, 417, 21],⟨areaIndex (0,3,4),true,(33181/200000)⟩⟩, .regular ⟨.polynomial 48,[33, 405, 8, 37, 326],⟨areaIndex (0,5,8),true,(38849/200000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 4, 14, 413, 327],⟨areaIndex (1,5,7),true,(118701/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 407, 39, 412, 328],⟨areaIndex (4,5,8),true,(52241/500000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 436, 422, 443, 19, 52, 397],⟨areaIndex (2,7,8),true,(52409/500000)⟩⟩, .regular ⟨.polynomial 56,[2, 437, 423, 10, 9, 53, 398],⟨areaIndex (5,7,8),true,(108793/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 446, 11, 431, 38, 56, 394],⟨areaIndex (1,5,9),true,(17899/100000)⟩⟩, .regular ⟨.polynomial 16,[18, 422, 407, 7, 0, 424, 332],⟨areaIndex (1,4,9),true,(128981/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(128981/1000000)⟩, ⟨areaIndex (1,5,9),true,(17899/100000)⟩, ⟨areaIndex (5,7,8),true,(108793/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52409/500000)⟩, ⟨areaIndex (4,5,8),true,(52241/500000)⟩, ⟨areaIndex (1,5,7),true,(118701/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(38849/200000)⟩, ⟨areaIndex (0,3,4),true,(33181/200000)⟩, ⟨areaIndex (1,2,3),true,(22087/200000)⟩,
   ⟨areaIndex (1,2,5),true,(61799/500000)⟩, ⟨areaIndex (3,5,7),true,(162689/500000)⟩, ⟨areaIndex (2,5,8),false,(281643/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[426, 40, 54, 9, 49, 419, 11],⟨areaIndex (0,1,7),true,(28187/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 420, 40, 41, 445, 18, 334],⟨areaIndex (0,4,7),true,(137971/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 46, 417, 42, 442, 20, 379],⟨areaIndex (0,3,8),true,(175861/1000000)⟩⟩, .regular ⟨.polynomial 58,[447, 47, 37, 43, 0, 422, 336],⟨areaIndex (0,7,8),true,(51377/500000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 13, 430, 22, 26, 423, 15],⟨areaIndex (1,3,7),true,(191789/1000000)⟩⟩, .regular ⟨.polynomial 20,[42, 14, 431, 22, 55, 424, 16],⟨areaIndex (1,4,7),true,(6751/40000)⟩⟩,
   .regular ⟨.polynomial 22,[453, 418, 446, 24, 22, 423, 399],⟨areaIndex (2,4,8),true,(596/3125)⟩⟩, .regular ⟨.polynomial 49,[1, 419, 44, 27, 433, 424, 32],⟨areaIndex (1,4,8),true,(85673/500000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 4, 434],⟨areaIndex (0,1,8),true,(336689/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 15, 421],⟨areaIndex (0,3,5),true,(231553/500000)⟩⟩,
   .regular ⟨.polynomial 50,[450, 16, 14],⟨areaIndex (0,4,5),true,(391727/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 448, 49],⟨areaIndex (0,4,9),true,(93673/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(93673/250000)⟩, ⟨areaIndex (0,4,5),true,(391727/1000000)⟩, ⟨areaIndex (0,3,5),true,(231553/500000)⟩,
   ⟨areaIndex (0,1,8),true,(336689/1000000)⟩, ⟨areaIndex (1,4,8),true,(85673/500000)⟩, ⟨areaIndex (2,4,8),true,(596/3125)⟩,
   ⟨areaIndex (1,4,7),true,(6751/40000)⟩, ⟨areaIndex (1,3,7),true,(191789/1000000)⟩, ⟨areaIndex (0,7,8),true,(51377/500000)⟩,
   ⟨areaIndex (0,3,8),true,(175861/1000000)⟩, ⟨areaIndex (0,4,7),true,(137971/1000000)⟩, ⟨areaIndex (0,1,7),true,(28187/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 28,[394, 4, 16],⟨areaIndex (1,5,8),false,(605749/1000000)⟩⟩, .regular ⟨.polynomial 29,[432, 16, 15],⟨areaIndex (2,5,8),true,(306611/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[426, 48, 16],⟨areaIndex (3,5,7),true,(327171/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 52, 17],⟨areaIndex (4,5,7),true,(316321/1000000)⟩⟩,
   .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [9, 44] ⟨areaIndex (4,8,9),true,(9977/100000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,2,5),true,(391727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[417, 444, 14, 17, 25, 450, 433],⟨areaIndex (3,4,7),true,(56049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[418, 445, 15, 18, 7, 19, 2],⟨areaIndex (4,7,9),true,(72283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[417, 53, 464, 46, 460, 13, 435],⟨areaIndex (4,7,8),true,(20621/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[417, 53, 19, 47, 35, 444, 435],⟨areaIndex (3,7,9),true,(30731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[414, 0, 459, 466, 475, 30, 455],⟨areaIndex (1,2,7),true,(95059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[414, 27, 29, 463, 467, 4, 8],⟨areaIndex (3,7,8),true,(15731/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15731/125000)⟩, ⟨areaIndex (1,2,7),true,(95059/1000000)⟩, ⟨areaIndex (3,7,9),true,(30731/200000)⟩,
   ⟨areaIndex (4,7,8),true,(20621/200000)⟩, ⟨areaIndex (4,7,9),true,(72283/500000)⟩, ⟨areaIndex (3,4,7),true,(56049/500000)⟩,
   ⟨areaIndex (0,2,5),true,(391727/1000000)⟩, ⟨areaIndex (4,8,9),true,(9977/100000)⟩, ⟨areaIndex (4,5,7),true,(316321/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(327171/1000000)⟩, ⟨areaIndex (2,5,8),true,(306611/1000000)⟩, ⟨areaIndex (1,5,8),false,(605749/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 26, 450, 29, 32, 42, 45],⟨areaIndex (2,3,7),true,(58521/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[12, 27, 451, 30, 388, 42, 18],⟨areaIndex (2,4,7),true,(217461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[359, 11, 445, 1, 35, 46],⟨areaIndex (1,5,7),true,(23789/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[360, 439, 13, 48, 9, 17],⟨areaIndex (0,5,8),true,(98359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[361, 440, 14, 49, 453, 405],⟨areaIndex (2,4,8),false,(90627/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[362, 441, 15, 50, 407, 404],⟨areaIndex (2,8,9),false,(486741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[363, 442, 16, 51, 47, 447],⟨areaIndex (4,5,8),true,(52347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[408, 15, 450, 5, 478, 13],⟨areaIndex (0,2,7),true,(2123/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[409, 16, 451, 6, 365, 449],⟨areaIndex (3,5,7),false,(36111/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[410, 17, 452, 7, 410],⟨areaIndex (4,5,7),false,(142779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 36, 10, 446, 42, 43, 11],⟨areaIndex (1,2,8),true,(10417/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 37, 14, 4, 467, 55, 30],⟨areaIndex (1,3,8),true,(129339/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(129339/500000)⟩, ⟨areaIndex (1,2,8),true,(10417/100000)⟩, ⟨areaIndex (4,5,7),false,(142779/250000)⟩,
   ⟨areaIndex (3,5,7),false,(36111/62500)⟩, ⟨areaIndex (0,2,7),true,(2123/12500)⟩, ⟨areaIndex (4,5,8),true,(52347/500000)⟩,
   ⟨areaIndex (2,8,9),false,(486741/1000000)⟩, ⟨areaIndex (2,4,8),false,(90627/200000)⟩, ⟨areaIndex (0,5,8),true,(98359/500000)⟩,
   ⟨areaIndex (1,5,7),true,(23789/200000)⟩, ⟨areaIndex (2,4,7),true,(217461/1000000)⟩, ⟨areaIndex (2,3,7),true,(58521/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 38, 15, 5, 461, 54, 11],⟨areaIndex (2,3,8),true,(251257/1000000)⟩⟩, .regular ⟨.polynomial 35,[463, 13],⟨areaIndex (1,3,5),true,(362849/500000)⟩⟩,
   .regular ⟨.polynomial 36,[464, 17],⟨areaIndex (1,4,5),true,(140591/200000)⟩⟩, .regular ⟨.polynomial 37,[42, 15],⟨areaIndex (2,3,5),true,(184379/250000)⟩⟩,
   .regular ⟨.polynomial 0,[43, 19],⟨areaIndex (2,4,5),true,(714773/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 37, 44],⟨areaIndex (0,2,8),true,(94353/250000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 14, 454],⟨areaIndex (0,3,5),true,(465579/1000000)⟩⟩, .regular ⟨.polynomial 42,[487, 480, 21],⟨areaIndex (0,3,9),true,(67931/200000)⟩⟩,
   .regular ⟨.polynomial 53,[484, 16, 13],⟨areaIndex (0,4,5),true,(98603/250000)⟩⟩, .regular ⟨.polynomial 54,[18, 471, 47],⟨areaIndex (1,5,8),true,(160369/500000)⟩⟩,
   .regular ⟨.polynomial 2,[379, 9, 458],⟨areaIndex (2,5,8),false,(562743/1000000)⟩⟩, .regular ⟨.polynomial 43,[459, 23, 49],⟨areaIndex (3,5,7),true,(327641/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(327641/1000000)⟩, ⟨areaIndex (2,5,8),false,(562743/1000000)⟩, ⟨areaIndex (1,5,8),true,(160369/500000)⟩,
   ⟨areaIndex (0,4,5),true,(98603/250000)⟩, ⟨areaIndex (0,3,9),true,(67931/200000)⟩, ⟨areaIndex (0,3,5),true,(465579/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(94353/250000)⟩, ⟨areaIndex (2,4,5),true,(714773/1000000)⟩, ⟨areaIndex (2,3,5),true,(184379/250000)⟩,
   ⟨areaIndex (1,4,5),true,(140591/200000)⟩, ⟨areaIndex (1,3,5),true,(362849/500000)⟩, ⟨areaIndex (2,3,8),true,(251257/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[501, 8, 30, 56, 445],⟨areaIndex (1,2,5),true,(124367/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 472, 482, 9, 424],⟨areaIndex (1,2,3),true,(110629/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[497, 465, 490, 475, 21],⟨areaIndex (0,3,4),true,(166739/1000000)⟩⟩, .regular ⟨.polynomial 48,[33, 463, 8, 37, 384],⟨areaIndex (0,5,8),true,(98777/500000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 4, 14, 471, 385],⟨areaIndex (1,5,7),true,(23867/200000)⟩⟩, .regular ⟨.polynomial 10,[12, 465, 39, 470, 386],⟨areaIndex (4,5,8),true,(13091/125000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 494, 480, 501, 19, 52, 455],⟨areaIndex (2,7,8),true,(52511/500000)⟩⟩, .regular ⟨.polynomial 56,[2, 495, 481, 10, 9, 53, 456],⟨areaIndex (5,7,8),true,(110139/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 504, 11, 489, 38, 56, 452],⟨areaIndex (1,5,9),true,(9013/50000)⟩⟩, .regular ⟨.polynomial 16,[18, 480, 465, 7, 0, 482, 390],⟨areaIndex (1,4,9),true,(32303/250000)⟩⟩,
   .regular ⟨.polynomial 57,[484, 40, 54, 9, 49, 477, 11],⟨areaIndex (0,1,7),true,(8943/62500)⟩⟩, .regular ⟨.polynomial 17,[8, 478, 40, 41, 503, 18, 392],⟨areaIndex (0,4,7),true,(347/2500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(347/2500)⟩, ⟨areaIndex (0,1,7),true,(8943/62500)⟩, ⟨areaIndex (1,4,9),true,(32303/250000)⟩,
   ⟨areaIndex (1,5,9),true,(9013/50000)⟩, ⟨areaIndex (5,7,8),true,(110139/1000000)⟩, ⟨areaIndex (2,7,8),true,(52511/500000)⟩,
   ⟨areaIndex (4,5,8),true,(13091/125000)⟩, ⟨areaIndex (1,5,7),true,(23867/200000)⟩, ⟨areaIndex (0,5,8),true,(98777/500000)⟩,
   ⟨areaIndex (0,3,4),true,(166739/1000000)⟩, ⟨areaIndex (1,2,3),true,(110629/1000000)⟩, ⟨areaIndex (1,2,5),true,(124367/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 18,[9, 46, 475, 42, 500, 20, 437],⟨areaIndex (0,3,8),true,(88559/500000)⟩⟩, .regular ⟨.polynomial 58,[505, 47, 37, 43, 0, 480, 394],⟨areaIndex (0,7,8),true,(6497/62500)⟩⟩,
   .regular ⟨.polynomial 19,[38, 13, 488, 22, 26, 481, 15],⟨areaIndex (1,3,7),true,(38489/200000)⟩⟩, .regular ⟨.polynomial 20,[42, 14, 489, 22, 55, 482, 16],⟨areaIndex (1,4,7),true,(42307/250000)⟩⟩,
   .regular ⟨.polynomial 22,[511, 476, 504, 24, 22, 481, 457],⟨areaIndex (2,4,8),true,(191141/1000000)⟩⟩, .regular ⟨.polynomial 49,[1, 477, 44, 27, 491, 482, 32],⟨areaIndex (1,4,8),true,(17171/100000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 4, 492],⟨areaIndex (0,1,8),true,(8501/25000)⟩⟩, .regular ⟨.polynomial 27,[6, 15, 479],⟨areaIndex (0,3,5),true,(58459/125000)⟩⟩,
   .regular ⟨.polynomial 50,[508, 16, 14],⟨areaIndex (0,4,5),true,(197641/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 506, 49],⟨areaIndex (0,4,9),true,(188183/500000)⟩⟩,
   .regular ⟨.polynomial 28,[452, 4, 16],⟨areaIndex (1,5,8),false,(605139/1000000)⟩⟩, .regular ⟨.polynomial 29,[490, 16, 15],⟨areaIndex (2,5,8),true,(308161/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(308161/1000000)⟩, ⟨areaIndex (1,5,8),false,(605139/1000000)⟩, ⟨areaIndex (0,4,9),true,(188183/500000)⟩,
   ⟨areaIndex (0,4,5),true,(197641/500000)⟩, ⟨areaIndex (0,3,5),true,(58459/125000)⟩, ⟨areaIndex (0,1,8),true,(8501/25000)⟩,
   ⟨areaIndex (1,4,8),true,(17171/100000)⟩, ⟨areaIndex (2,4,8),true,(191141/1000000)⟩, ⟨areaIndex (1,4,7),true,(42307/250000)⟩,
   ⟨areaIndex (1,3,7),true,(38489/200000)⟩, ⟨areaIndex (0,7,8),true,(6497/62500)⟩, ⟨areaIndex (0,3,8),true,(88559/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 30,[484, 48, 16],⟨areaIndex (3,5,7),true,(328987/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 52, 17],⟨areaIndex (4,5,7),true,(79493/250000)⟩⟩,
   .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [9, 44] ⟨areaIndex (4,8,9),true,(25049/250000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,2,5),true,(197641/500000)⟩⟩,
   .regular ⟨.polynomial 62,[35],⟨areaIndex (2,3,4),false,(285227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[476, 503, 15, 18, 26, 509, 492],⟨areaIndex (3,4,7),true,(56159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[477, 504, 16, 19, 8, 20, 3],⟨areaIndex (4,7,9),true,(145197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[476, 54, 523, 47, 519, 14, 494],⟨areaIndex (4,7,8),true,(25787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[476, 54, 20, 48, 36, 503, 494],⟨areaIndex (3,7,9),true,(153843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[473, 0, 518, 525, 534, 31, 514],⟨areaIndex (1,2,7),true,(47541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[473, 28, 30, 522, 526, 4, 9],⟨areaIndex (3,7,8),true,(126203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 27, 509, 30, 33, 43, 46],⟨areaIndex (2,3,7),true,(234703/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(234703/1000000)⟩, ⟨areaIndex (3,7,8),true,(126203/1000000)⟩, ⟨areaIndex (1,2,7),true,(47541/500000)⟩,
   ⟨areaIndex (3,7,9),true,(153843/1000000)⟩, ⟨areaIndex (4,7,8),true,(25787/250000)⟩, ⟨areaIndex (4,7,9),true,(145197/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(56159/500000)⟩, ⟨areaIndex (2,3,4),false,(285227/1000000)⟩, ⟨areaIndex (0,2,5),true,(197641/500000)⟩,
   ⟨areaIndex (4,8,9),true,(25049/250000)⟩, ⟨areaIndex (4,5,7),true,(79493/250000)⟩, ⟨areaIndex (3,5,7),true,(328987/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[13, 28, 510, 31, 447, 43, 19],⟨areaIndex (2,4,7),true,(3403/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[418, 12, 504, 1, 473, 471],⟨areaIndex (1,2,7),false,(486059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[419, 13, 505, 2, 37, 48],⟨areaIndex (1,5,7),true,(747/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[420, 14, 506, 3, 512, 464],⟨areaIndex (2,4,7),false,(114819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[421, 500, 16, 51, 12, 20],⟨areaIndex (0,5,8),true,(99713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[422, 501, 17, 52, 514, 466],⟨areaIndex (2,4,8),false,(225713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[423, 502, 18, 53, 468, 465],⟨areaIndex (2,8,9),false,(242957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[424, 503, 19, 54, 50, 508],⟨areaIndex (4,5,8),true,(104887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[469, 18, 511, 7, 539, 16],⟨areaIndex (0,2,7),true,(34173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[470, 19, 512, 8, 426, 510],⟨areaIndex (3,5,7),false,(115487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[471, 20, 513, 9, 471],⟨areaIndex (4,5,7),false,(114157/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 39, 12, 507, 45, 46, 13],⟨areaIndex (1,2,8),true,(104447/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(104447/1000000)⟩, ⟨areaIndex (4,5,7),false,(114157/200000)⟩, ⟨areaIndex (3,5,7),false,(115487/200000)⟩,
   ⟨areaIndex (0,2,7),true,(34173/200000)⟩, ⟨areaIndex (4,5,8),true,(104887/1000000)⟩, ⟨areaIndex (2,8,9),false,(242957/500000)⟩,
   ⟨areaIndex (2,4,8),false,(225713/500000)⟩, ⟨areaIndex (0,5,8),true,(99713/500000)⟩, ⟨areaIndex (2,4,7),false,(114819/250000)⟩,
   ⟨areaIndex (1,5,7),true,(747/6250)⟩, ⟨areaIndex (1,2,7),false,(486059/1000000)⟩, ⟨areaIndex (2,4,7),true,(3403/15625)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 40, 16, 4, 528, 58, 33],⟨areaIndex (1,3,8),true,(259009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 41, 17, 5, 522, 57, 13],⟨areaIndex (2,3,8),true,(62917/250000)⟩⟩,
   .regular ⟨.polynomial 35,[524, 15],⟨areaIndex (1,3,5),true,(726053/1000000)⟩⟩, .regular ⟨.polynomial 36,[525, 19],⟨areaIndex (1,4,5),true,(351499/500000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 17],⟨areaIndex (2,3,5),true,(29523/40000)⟩⟩, .regular ⟨.polynomial 0,[46, 21],⟨areaIndex (2,4,5),true,(35751/50000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 546, 18],⟨areaIndex (0,2,3),true,(62321/125000)⟩⟩, .regular ⟨.polynomial 40,[10, 41, 48],⟨areaIndex (0,2,8),true,(379839/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[43, 15, 516],⟨areaIndex (0,3,5),true,(58693/125000)⟩⟩, .regular ⟨.polynomial 42,[549, 542, 24],⟨areaIndex (0,3,9),true,(339843/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[546, 17, 14],⟨areaIndex (0,4,5),true,(397313/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 533, 51],⟨areaIndex (1,5,8),true,(322659/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(322659/1000000)⟩, ⟨areaIndex (0,4,5),true,(397313/1000000)⟩, ⟨areaIndex (0,3,9),true,(339843/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(58693/125000)⟩, ⟨areaIndex (0,2,8),true,(379839/1000000)⟩, ⟨areaIndex (0,2,3),true,(62321/125000)⟩,
   ⟨areaIndex (2,4,5),true,(35751/50000)⟩, ⟨areaIndex (2,3,5),true,(29523/40000)⟩, ⟨areaIndex (1,4,5),true,(351499/500000)⟩,
   ⟨areaIndex (1,3,5),true,(726053/1000000)⟩, ⟨areaIndex (2,3,8),true,(62917/250000)⟩, ⟨areaIndex (1,3,8),true,(259009/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 2,[441, 10, 520],⟨areaIndex (2,5,8),false,(140583/250000)⟩⟩, .regular ⟨.polynomial 43,[521, 26, 53],⟨areaIndex (3,5,7),true,(164671/500000)⟩⟩,
   .regular ⟨.polynomial 60,[563, 9, 34, 60, 507],⟨areaIndex (1,2,5),true,(124947/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 534, 544, 10, 486],⟨areaIndex (1,2,3),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 526, 535, 529, 35],⟨areaIndex (3,5,9),true,(270977/1000000)⟩⟩, .regular ⟨.polynomial 8,[560, 528, 553, 538, 23],⟨areaIndex (0,3,4),true,(16737/100000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 526, 9, 42, 447],⟨areaIndex (0,5,8),true,(100031/500000)⟩⟩, .regular ⟨.polynomial 55,[4, 5, 16, 534, 448],⟨areaIndex (1,5,7),true,(14977/125000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 528, 44, 533, 449],⟨areaIndex (4,5,8),true,(6557/62500)⟩⟩, .regular ⟨.polynomial 12,[35, 557, 543, 564, 21, 57, 518],⟨areaIndex (2,7,8),true,(52587/500000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 558, 544, 11, 10, 58, 519],⟨areaIndex (5,7,8),true,(111153/1000000)⟩⟩, .regular ⟨.polynomial 61,[17, 567, 12, 552, 43, 61, 515],⟨areaIndex (1,5,9),true,(90609/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(90609/500000)⟩, ⟨areaIndex (5,7,8),true,(111153/1000000)⟩, ⟨areaIndex (2,7,8),true,(52587/500000)⟩,
   ⟨areaIndex (4,5,8),true,(6557/62500)⟩, ⟨areaIndex (1,5,7),true,(14977/125000)⟩, ⟨areaIndex (0,5,8),true,(100031/500000)⟩,
   ⟨areaIndex (0,3,4),true,(16737/100000)⟩, ⟨areaIndex (3,5,9),true,(270977/1000000)⟩, ⟨areaIndex (1,2,3),true,(4431/40000)⟩,
   ⟨areaIndex (1,2,5),true,(124947/1000000)⟩, ⟨areaIndex (3,5,7),true,(164671/500000)⟩, ⟨areaIndex (2,5,8),false,(140583/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 16,[20, 543, 528, 8, 0, 545, 453],⟨areaIndex (1,4,9),true,(64693/500000)⟩⟩, .regular ⟨.polynomial 57,[547, 45, 59, 10, 54, 540, 12],⟨areaIndex (0,1,7),true,(144707/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 541, 44, 46, 566, 20, 455],⟨areaIndex (0,4,7),true,(69713/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 51, 538, 47, 563, 22, 500],⟨areaIndex (0,3,8),true,(89033/500000)⟩⟩,
   .regular ⟨.polynomial 58,[568, 52, 41, 48, 0, 543, 457],⟨areaIndex (0,7,8),true,(13107/125000)⟩⟩, .regular ⟨.polynomial 19,[42, 14, 551, 24, 28, 544, 16],⟨areaIndex (1,3,7),true,(96471/500000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 15, 552, 24, 60, 545, 17],⟨areaIndex (1,4,7),true,(5299/31250)⟩⟩, .regular ⟨.polynomial 22,[574, 539, 567, 26, 23, 544, 520],⟨areaIndex (2,4,8),true,(5983/31250)⟩⟩,
   .regular ⟨.polynomial 49,[1, 540, 48, 29, 554, 545, 34],⟨areaIndex (1,4,8),true,(10749/62500)⟩⟩, .regular ⟨.polynomial 59,[7, 4, 555],⟨areaIndex (0,1,8),true,(342563/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 15, 542],⟨areaIndex (0,3,5),true,(58891/125000)⟩⟩, .regular ⟨.polynomial 50,[571, 16, 14],⟨areaIndex (0,4,5),true,(198987/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(198987/500000)⟩, ⟨areaIndex (0,3,5),true,(58891/125000)⟩, ⟨areaIndex (0,1,8),true,(342563/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(10749/62500)⟩, ⟨areaIndex (2,4,8),true,(5983/31250)⟩, ⟨areaIndex (1,4,7),true,(5299/31250)⟩,
   ⟨areaIndex (1,3,7),true,(96471/500000)⟩, ⟨areaIndex (0,7,8),true,(13107/125000)⟩, ⟨areaIndex (0,3,8),true,(89033/500000)⟩,
   ⟨areaIndex (0,4,7),true,(69713/500000)⟩, ⟨areaIndex (0,1,7),true,(144707/1000000)⟩, ⟨areaIndex (1,4,9),true,(64693/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 51,[9, 569, 53],⟨areaIndex (0,4,9),true,(377623/1000000)⟩⟩, .regular ⟨.polynomial 64,[47, 6, 45],⟨areaIndex (1,2,4),false,(775767/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[516, 5, 17],⟨areaIndex (1,5,8),false,(604681/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 561, 16],⟨areaIndex (1,5,8),true,(323969/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[555, 18, 17],⟨areaIndex (2,5,8),true,(309327/1000000)⟩⟩, .regular ⟨.polynomial 30,[549, 54, 18],⟨areaIndex (3,5,7),true,(82589/250000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 58, 19],⟨areaIndex (4,5,7),true,(319213/1000000)⟩⟩, .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [11, 48] ⟨areaIndex (4,8,9),true,(25129/250000)⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (0,2,5),true,(198987/500000)⟩⟩, .regular ⟨.polynomial 34,[40],⟨areaIndex (3,4,5),false,(10477/40000)⟩⟩,
   .regular ⟨.polynomial 62,[40],⟨areaIndex (2,3,4),false,(14249/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[542, 569, 18, 21, 29, 575, 558],⟨areaIndex (3,4,7),true,(22497/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(22497/200000)⟩, ⟨areaIndex (2,3,4),false,(14249/50000)⟩, ⟨areaIndex (3,4,5),false,(10477/40000)⟩,
   ⟨areaIndex (0,2,5),true,(198987/500000)⟩, ⟨areaIndex (4,8,9),true,(25129/250000)⟩, ⟨areaIndex (4,5,7),true,(319213/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(82589/250000)⟩, ⟨areaIndex (2,5,8),true,(309327/1000000)⟩, ⟨areaIndex (1,5,8),true,(323969/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(604681/1000000)⟩, ⟨areaIndex (1,2,4),false,(775767/1000000)⟩, ⟨areaIndex (0,4,9),true,(377623/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[543, 570, 19, 22, 11, 23, 4],⟨areaIndex (4,7,9),true,(145671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[542, 61, 589, 52, 585, 17, 560],⟨areaIndex (4,7,8),true,(103181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[542, 61, 23, 53, 40, 569, 560],⟨areaIndex (3,7,9),true,(76991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[539, 0, 584, 591, 600, 35, 580],⟨areaIndex (1,2,7),true,(951/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[539, 31, 33, 588, 592, 4, 10],⟨areaIndex (3,7,8),true,(126473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[531, 32, 13, 20, 602, 545, 544],⟨areaIndex (0,2,8),false,(93123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 31, 576, 34, 38, 49, 52],⟨areaIndex (2,3,7),true,(235171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[16, 32, 577, 35, 514, 49, 23],⟨areaIndex (2,4,7),true,(218041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[485, 14, 571, 1, 540, 538],⟨areaIndex (1,2,7),false,(60611/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[486, 15, 572, 2, 41, 537],⟨areaIndex (1,3,7),false,(243823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[487, 16, 573, 3, 43, 55],⟨areaIndex (1,5,7),true,(23991/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[488, 17, 574, 4, 488],⟨areaIndex (2,3,7),false,(120911/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(120911/250000)⟩, ⟨areaIndex (1,5,7),true,(23991/200000)⟩, ⟨areaIndex (1,3,7),false,(243823/500000)⟩,
   ⟨areaIndex (1,2,7),false,(60611/125000)⟩, ⟨areaIndex (2,4,7),true,(218041/1000000)⟩, ⟨areaIndex (2,3,7),true,(235171/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(93123/125000)⟩, ⟨areaIndex (3,7,8),true,(126473/1000000)⟩, ⟨areaIndex (1,2,7),true,(951/10000)⟩,
   ⟨areaIndex (3,7,9),true,(76991/500000)⟩, ⟨areaIndex (4,7,8),true,(103181/1000000)⟩, ⟨areaIndex (4,7,9),true,(145671/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[489, 18, 575, 5, 581, 533],⟨areaIndex (2,4,7),false,(91589/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[490, 19, 576, 6, 535, 530],⟨areaIndex (3,7,9),false,(64443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[491, 570, 21, 60, 55, 551],⟨areaIndex (0,3,8),false,(87721/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[492, 571, 22, 61, 18, 28],⟨areaIndex (0,5,8),true,(100741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[493, 572, 23, 62, 585, 537],⟨areaIndex (2,4,8),false,(22507/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[494, 573, 24, 63, 539, 536],⟨areaIndex (2,8,9),false,(485293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[495, 574, 25, 64, 540, 535],⟨areaIndex (3,8,9),false,(471113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[496, 575, 26, 65, 61, 580],⟨areaIndex (4,5,8),true,(13129/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[541, 25, 583, 12, 611, 23],⟨areaIndex (0,2,7),true,(171643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[542, 26, 584, 13, 22, 23],⟨areaIndex (3,4,7),false,(49843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[543, 27, 585, 14, 499, 583],⟨areaIndex (3,5,7),false,(577179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[544, 28, 586, 15, 544],⟨areaIndex (4,5,7),false,(71317/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(71317/125000)⟩, ⟨areaIndex (3,5,7),false,(577179/1000000)⟩, ⟨areaIndex (3,4,7),false,(49843/200000)⟩,
   ⟨areaIndex (0,2,7),true,(171643/1000000)⟩, ⟨areaIndex (4,5,8),true,(13129/125000)⟩, ⟨areaIndex (3,8,9),false,(471113/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(485293/1000000)⟩, ⟨areaIndex (2,4,8),false,(22507/50000)⟩, ⟨areaIndex (0,5,8),true,(100741/500000)⟩,
   ⟨areaIndex (0,3,8),false,(87721/200000)⟩, ⟨areaIndex (3,7,9),false,(64443/125000)⟩, ⟨areaIndex (2,4,7),false,(91589/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[545, 4, 31, 40, 25, 26],⟨areaIndex (3,4,8),false,(8999/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 50, 20, 581, 57, 58, 21],⟨areaIndex (1,2,8),true,(52329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 51, 24, 6, 602, 71, 44],⟨areaIndex (1,3,8),true,(259259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 52, 25, 7, 596, 70, 20],⟨areaIndex (2,3,8),true,(251979/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[598, 23],⟨areaIndex (1,3,5),true,(726323/1000000)⟩⟩, .regular ⟨.polynomial 36,[599, 27],⟨areaIndex (1,4,5),true,(703031/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[56, 25],⟨areaIndex (2,3,5),true,(738497/1000000)⟩⟩, .regular ⟨.polynomial 0,[57, 29],⟨areaIndex (2,4,5),true,(143041/200000)⟩⟩,
   .regular ⟨.polynomial 0,[553, 30],⟨areaIndex (2,7,8),false,(135773/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 621, 26],⟨areaIndex (0,2,3),true,(249907/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 53, 60],⟨areaIndex (0,2,8),true,(381673/1000000)⟩⟩, .regular ⟨.polynomial 41,[55, 19, 591],⟨areaIndex (0,3,5),true,(118137/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(118137/250000)⟩, ⟨areaIndex (0,2,8),true,(381673/1000000)⟩, ⟨areaIndex (0,2,3),true,(249907/500000)⟩,
   ⟨areaIndex (2,7,8),false,(135773/500000)⟩, ⟨areaIndex (2,4,5),true,(143041/200000)⟩, ⟨areaIndex (2,3,5),true,(738497/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(703031/1000000)⟩, ⟨areaIndex (1,3,5),true,(726323/1000000)⟩, ⟨areaIndex (2,3,8),true,(251979/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(259259/1000000)⟩, ⟨areaIndex (1,2,8),true,(52329/500000)⟩, ⟨areaIndex (3,4,8),false,(8999/50000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 42,[624, 617, 33],⟨areaIndex (0,3,9),true,(169991/500000)⟩⟩, .regular ⟨.polynomial 53,[621, 21, 17],⟨areaIndex (0,4,5),true,(199757/500000)⟩⟩,
   .regular ⟨.polynomial 66,[59, 619, 37],⟨areaIndex (0,4,9),true,(378097/1000000)⟩⟩, .regular ⟨.polynomial 1,[565, 54, 19],⟨areaIndex (1,5,8),false,(604561/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 610, 65],⟨areaIndex (1,5,8),true,(81027/250000)⟩⟩, .regular ⟨.polynomial 2,[518, 13, 597],⟨areaIndex (2,5,8),false,(562021/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[598, 37, 67],⟨areaIndex (3,5,7),true,(165313/500000)⟩⟩, .regular ⟨.polynomial 67,[46, 4, 551, 5, 583],⟨areaIndex (0,5,9),true,(42687/200000)⟩⟩,
   .regular ⟨.polynomial 60,[641, 13, 47, 76, 585],⟨areaIndex (1,2,5),true,(62693/500000)⟩⟩, .regular ⟨.polynomial 5,[642, 609, 636, 622, 55],⟨areaIndex (0,2,9),true,(47173/500000)⟩⟩,
   .regular ⟨.polynomial 68,[49, 613, 0, 15, 587],⟨areaIndex (2,5,9),true,(59313/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 614, 624, 16, 566],⟨areaIndex (1,2,3),true,(55443/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(55443/500000)⟩, ⟨areaIndex (2,5,9),true,(59313/500000)⟩, ⟨areaIndex (0,2,9),true,(47173/500000)⟩,
   ⟨areaIndex (1,2,5),true,(62693/500000)⟩, ⟨areaIndex (0,5,9),true,(42687/200000)⟩, ⟨areaIndex (3,5,7),true,(165313/500000)⟩,
   ⟨areaIndex (2,5,8),false,(562021/1000000)⟩, ⟨areaIndex (1,5,8),true,(81027/250000)⟩, ⟨areaIndex (1,5,8),false,(604561/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(378097/1000000)⟩, ⟨areaIndex (0,4,5),true,(199757/500000)⟩, ⟨areaIndex (0,3,9),true,(169991/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 69,[0, 79, 19, 615, 525],⟨areaIndex (1,3,9),true,(53801/500000)⟩⟩, .regular ⟨.polynomial 63,[18, 607, 616, 610, 50],⟨areaIndex (3,5,9),true,(271349/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[641, 609, 634, 619, 33],⟨areaIndex (0,3,4),true,(20981/125000)⟩⟩, .regular ⟨.polynomial 48,[54, 607, 15, 58, 528],⟨areaIndex (0,5,8),true,(100983/500000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 9, 23, 615, 529],⟨areaIndex (1,5,7),true,(6009/50000)⟩⟩, .regular ⟨.polynomial 10,[21, 609, 60, 614, 530],⟨areaIndex (4,5,8),true,(105051/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[50, 638, 624, 645, 28, 75, 599],⟨areaIndex (2,7,8),true,(105289/1000000)⟩⟩, .regular ⟨.polynomial 56,[2, 639, 625, 17, 14, 76, 600],⟨areaIndex (5,7,8),true,(55961/500000)⟩⟩,
   .regular ⟨.polynomial 15,[44, 16, 25, 626, 619, 29, 13],⟨areaIndex (1,2,8),false,(603707/1000000)⟩⟩, .regular ⟨.polynomial 61,[25, 649, 19, 634, 60, 80, 597],⟨areaIndex (1,5,9),true,(22743/125000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 625, 610, 10, 0, 627, 535],⟨areaIndex (1,4,9),true,(64759/500000)⟩⟩, .regular ⟨.polynomial 57,[629, 62, 78, 14, 73, 622, 17],⟨areaIndex (0,1,7),true,(145933/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(145933/1000000)⟩, ⟨areaIndex (1,4,9),true,(64759/500000)⟩, ⟨areaIndex (1,5,9),true,(22743/125000)⟩,
   ⟨areaIndex (1,2,8),false,(603707/1000000)⟩, ⟨areaIndex (5,7,8),true,(55961/500000)⟩, ⟨areaIndex (2,7,8),true,(105289/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(105051/1000000)⟩, ⟨areaIndex (1,5,7),true,(6009/50000)⟩, ⟨areaIndex (0,5,8),true,(100983/500000)⟩,
   ⟨areaIndex (0,3,4),true,(20981/125000)⟩, ⟨areaIndex (3,5,9),true,(271349/1000000)⟩, ⟨areaIndex (1,3,9),true,(53801/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 17,[9, 623, 60, 63, 648, 28, 537],⟨areaIndex (0,4,7),true,(1399/10000)⟩⟩, .regular ⟨.polynomial 18,[10, 68, 620, 64, 645, 30, 582],⟨areaIndex (0,3,8),true,(178783/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[650, 69, 57, 65, 0, 625, 539],⟨areaIndex (0,7,8),true,(52771/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 18, 633, 32, 36, 626, 21],⟨areaIndex (1,3,7),true,(96659/500000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 19, 634, 32, 79, 627, 22],⟨areaIndex (1,4,7),true,(84913/500000)⟩⟩, .regular ⟨.polynomial 22,[656, 621, 649, 34, 30, 626, 602],⟨areaIndex (2,4,8),true,(95847/500000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 622, 64, 37, 636, 627, 43],⟨areaIndex (1,4,8),true,(172191/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 655, 3],⟨areaIndex (0,1,3),true,(432251/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[8, 7, 3],⟨areaIndex (0,1,4),true,(455659/1000000)⟩⟩, .regular ⟨.polynomial 59,[612, 6, 639],⟨areaIndex (0,1,7),false,(87843/200000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 7, 640],⟨areaIndex (0,1,8),true,(13779/40000)⟩⟩, .regular ⟨.polynomial 71,[50, 8, 16],⟨areaIndex (0,2,8),true,(191237/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(191237/500000)⟩, ⟨areaIndex (0,1,8),true,(13779/40000)⟩, ⟨areaIndex (0,1,7),false,(87843/200000)⟩,
   ⟨areaIndex (0,1,4),true,(455659/1000000)⟩, ⟨areaIndex (0,1,3),true,(432251/1000000)⟩, ⟨areaIndex (1,4,8),true,(172191/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(95847/500000)⟩, ⟨areaIndex (1,4,7),true,(84913/500000)⟩, ⟨areaIndex (1,3,7),true,(96659/500000)⟩,
   ⟨areaIndex (0,7,8),true,(52771/500000)⟩, ⟨areaIndex (0,3,8),true,(178783/1000000)⟩, ⟨areaIndex (0,4,7),true,(1399/10000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 72,[57, 656, 47],⟨areaIndex (0,3,4),false,(105117/200000)⟩⟩, .regular ⟨.polynomial 27,[11, 21, 629],⟨areaIndex (0,3,5),true,(473749/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[658, 22, 20],⟨areaIndex (0,4,5),true,(400017/1000000)⟩⟩, .regular ⟨.polynomial 50,[610, 659, 21],⟨areaIndex (0,5,8),false,(288929/500000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 657, 75],⟨areaIndex (0,4,9),true,(378571/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 658, 625],⟨areaIndex (0,8,9),true,(145771/500000)⟩⟩,
   .regular ⟨.polynomial 64,[69, 13, 65],⟨areaIndex (1,2,4),false,(773007/1000000)⟩⟩, .regular ⟨.polynomial 28,[605, 12, 25],⟨areaIndex (1,5,8),false,(120867/200000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 650, 24],⟨areaIndex (1,5,8),true,(162551/500000)⟩⟩, .regular ⟨.polynomial 29,[644, 26, 25],⟨areaIndex (2,5,8),true,(310211/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[638, 77, 26],⟨areaIndex (3,5,7),true,(66279/200000)⟩⟩, .regular ⟨.polynomial 31,[29, 81, 27],⟨areaIndex (4,5,7),true,(160077/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(160077/500000)⟩, ⟨areaIndex (3,5,7),true,(66279/200000)⟩, ⟨areaIndex (2,5,8),true,(310211/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(162551/500000)⟩, ⟨areaIndex (1,5,8),false,(120867/200000)⟩, ⟨areaIndex (1,2,4),false,(773007/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(145771/500000)⟩, ⟨areaIndex (0,4,9),true,(378571/1000000)⟩, ⟨areaIndex (0,5,8),false,(288929/500000)⟩,
   ⟨areaIndex (0,4,5),true,(400017/1000000)⟩, ⟨areaIndex (0,3,5),true,(473749/1000000)⟩, ⟨areaIndex (0,3,4),false,(105117/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.support 74 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [20, 70] ⟨areaIndex (1,7,9),true,(47947/500000)⟩, .support 75 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [58, 66] ⟨areaIndex (1,8,9),true,(17483/125000)⟩,
   .support 76 ⟨areaIndex (7,8,9), areaIndex (2,8,9), areaIndex (2,7,8), (1023/1000)⟩ [53, 68] ⟨areaIndex (7,8,9),false,(516623/1000000)⟩, .support 77 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [65, 77] ⟨areaIndex (1,3,4),false,(238111/500000)⟩,
   .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [22, 70] ⟨areaIndex (4,8,9),true,(100757/1000000)⟩, .regular ⟨.polynomial 33,[14],⟨areaIndex (0,2,5),true,(400017/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[59],⟨areaIndex (3,4,5),false,(261503/1000000)⟩⟩, .regular ⟨.polynomial 62,[59],⟨areaIndex (2,3,4),false,(56959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[635, 662, 29, 32, 689, 86],⟨areaIndex (0,2,7),false,(497671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[636, 663, 30, 33, 3, 48, 51],⟨areaIndex (2,5,7),false,(12319/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[637, 664, 31, 34, 43, 670, 653],⟨areaIndex (3,4,7),true,(112611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[638, 665, 32, 35, 18, 36, 6],⟨areaIndex (4,7,9),true,(36507/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(36507/250000)⟩, ⟨areaIndex (3,4,7),true,(112611/1000000)⟩, ⟨areaIndex (2,5,7),false,(12319/40000)⟩,
   ⟨areaIndex (0,2,7),false,(497671/1000000)⟩, ⟨areaIndex (2,3,4),false,(56959/200000)⟩, ⟨areaIndex (3,4,5),false,(261503/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(400017/1000000)⟩, ⟨areaIndex (4,8,9),true,(100757/1000000)⟩, ⟨areaIndex (1,3,4),false,(238111/500000)⟩,
   ⟨areaIndex (7,8,9),false,(516623/1000000)⟩, ⟨areaIndex (1,8,9),true,(17483/125000)⟩, ⟨areaIndex (1,7,9),true,(47947/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[637, 89, 684, 75, 50, 632],⟨areaIndex (0,7,9),false,(245077/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[638, 90, 685, 76, 681, 31, 656],⟨areaIndex (4,7,8),true,(20641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[638, 90, 37, 77, 61, 665, 656],⟨areaIndex (3,7,9),true,(77043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[635, 0, 680, 687, 696, 51, 676],⟨areaIndex (1,2,7),true,(95113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[635, 46, 48, 684, 688, 5, 17],⟨areaIndex (3,7,8),true,(63339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[636, 47, 49, 685, 64, 659, 51],⟨areaIndex (3,8,9),true,(29563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[630, 658, 21, 75, 679, 669, 55],⟨areaIndex (2,8,9),true,(99709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[629, 19, 50, 38, 629],⟨areaIndex (1,5,7),false,(391597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[630, 50, 23, 37, 701, 644, 643],⟨areaIndex (0,2,8),false,(148961/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[25, 49, 675, 52, 650, 30, 689],⟨areaIndex (0,4,7),false,(230389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[26, 50, 676, 53, 650, 30],⟨areaIndex (0,5,7),false,(478061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,8, false⟩,[27, 51, 677, 54, 650, 55],⟨areaIndex (0,7,8),false,(95427/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(95427/250000)⟩, ⟨areaIndex (0,5,7),false,(478061/1000000)⟩, ⟨areaIndex (0,4,7),false,(230389/500000)⟩,
   ⟨areaIndex (0,2,8),false,(148961/200000)⟩, ⟨areaIndex (1,5,7),false,(391597/1000000)⟩, ⟨areaIndex (2,8,9),true,(99709/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(29563/200000)⟩, ⟨areaIndex (3,7,8),true,(63339/500000)⟩, ⟨areaIndex (1,2,7),true,(95113/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(77043/500000)⟩, ⟨areaIndex (4,7,8),true,(20641/200000)⟩, ⟨areaIndex (0,7,9),false,(245077/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 52, 678, 55, 60, 77, 80],⟨areaIndex (2,3,7),true,(117763/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[29, 53, 679, 56, 616, 77, 43],⟨areaIndex (2,4,7),true,(21823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[30, 54, 680, 57, 687, 63, 7],⟨areaIndex (2,7,9),true,(98277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, true⟩,[588, 28, 674, 2, 21, 37],⟨areaIndex (0,5,7),true,(48683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[589, 29, 675, 3, 644, 642],⟨areaIndex (1,2,7),false,(483999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[590, 30, 676, 4, 65, 641],⟨areaIndex (1,3,7),false,(97269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[591, 31, 677, 5, 621, 690, 640],⟨areaIndex (1,4,7),false,(414611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[592, 32, 678, 6, 70, 86],⟨areaIndex (1,5,7),true,(120287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[593, 33, 679, 7, 693, 643, 640],⟨areaIndex (1,7,9),false,(547967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[594, 34, 680, 8, 594],⟨areaIndex (2,3,7),false,(96521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[595, 35, 681, 9, 687, 639],⟨areaIndex (2,4,7),false,(57117/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, true⟩,[596, 36, 682, 10, 641, 638],⟨areaIndex (2,7,9),false,(51277/125000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(51277/125000)⟩, ⟨areaIndex (2,4,7),false,(57117/125000)⟩, ⟨areaIndex (2,3,7),false,(96521/200000)⟩,
   ⟨areaIndex (1,7,9),false,(547967/1000000)⟩, ⟨areaIndex (1,5,7),true,(120287/1000000)⟩, ⟨areaIndex (1,4,7),false,(414611/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(97269/200000)⟩, ⟨areaIndex (1,2,7),false,(483999/1000000)⟩, ⟨areaIndex (0,5,7),true,(48683/250000)⟩,
   ⟨areaIndex (2,7,9),true,(98277/1000000)⟩, ⟨areaIndex (2,4,7),true,(21823/100000)⟩, ⟨areaIndex (2,3,7),true,(117763/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[597, 37, 683, 11, 642, 637],⟨areaIndex (3,7,9),false,(514901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[598, 38, 684, 12, 641, 679, 637],⟨areaIndex (4,7,9),false,(55143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[599, 678, 40, 94, 88, 659],⟨areaIndex (0,3,8),false,(21881/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[600, 679, 41, 95, 714, 72, 658],⟨areaIndex (0,4,8),false,(37801/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[601, 680, 42, 96, 34, 50],⟨areaIndex (0,5,8),true,(203047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[602, 681, 43, 97, 79, 661, 658],⟨areaIndex (0,8,9),false,(74841/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[603, 682, 44, 98, 78, 654],⟨areaIndex (1,3,8),false,(67327/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[604, 683, 45, 99, 634, 703, 653],⟨areaIndex (1,4,8),false,(42879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[605, 684, 46, 100, 705, 655, 652],⟨areaIndex (1,8,9),false,(763369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[606, 685, 47, 101, 606],⟨areaIndex (2,3,8),false,(503789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[607, 686, 48, 102, 699, 651],⟨areaIndex (2,4,8),false,(224583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[608, 687, 49, 103, 653, 650],⟨areaIndex (2,8,9),false,(484821/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(484821/1000000)⟩, ⟨areaIndex (2,4,8),false,(224583/500000)⟩, ⟨areaIndex (2,3,8),false,(503789/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(763369/1000000)⟩, ⟨areaIndex (1,4,8),false,(42879/100000)⟩, ⟨areaIndex (1,3,8),false,(67327/125000)⟩,
   ⟨areaIndex (0,8,9),false,(74841/100000)⟩, ⟨areaIndex (0,5,8),true,(203047/1000000)⟩, ⟨areaIndex (0,4,8),false,(37801/125000)⟩,
   ⟨areaIndex (0,3,8),false,(21881/50000)⟩, ⟨areaIndex (4,7,9),false,(55143/100000)⟩, ⟨areaIndex (3,7,9),false,(514901/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[609, 688, 50, 104, 654, 649],⟨areaIndex (3,8,9),false,(470331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[610, 689, 51, 105, 101, 694],⟨areaIndex (4,5,8),true,(105141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[611, 690, 52, 106, 24, 39, 110],⟨areaIndex (4,7,8),false,(256011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[612, 691, 53, 107, 655, 693, 651],⟨areaIndex (4,8,9),false,(234223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,7, true⟩,[613, 692, 54, 108, 699, 113],⟨areaIndex (5,7,8),false,(348113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[658, 53, 700, 27, 728, 47],⟨areaIndex (0,2,7),true,(86117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[659, 54, 701, 28, 679, 87, 64],⟨areaIndex (0,3,7),false,(22343/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[660, 55, 702, 29, 47, 48],⟨areaIndex (3,4,7),false,(124493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[661, 56, 703, 30, 617, 701],⟨areaIndex (3,5,7),false,(72123/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[662, 57, 704, 31, 11, 700, 697],⟨areaIndex (3,7,8),false,(2931/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[663, 58, 705, 32, 663],⟨areaIndex (4,5,7),false,(570347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[664, 9, 61, 77, 51, 52],⟨areaIndex (3,4,8),false,(179517/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(179517/1000000)⟩, ⟨areaIndex (4,5,7),false,(570347/1000000)⟩, ⟨areaIndex (3,7,8),false,(2931/10000)⟩,
   ⟨areaIndex (3,5,7),false,(72123/125000)⟩, ⟨areaIndex (3,4,7),false,(124493/500000)⟩, ⟨areaIndex (0,3,7),false,(22343/50000)⟩,
   ⟨areaIndex (0,2,7),true,(86117/500000)⟩, ⟨areaIndex (5,7,8),false,(348113/1000000)⟩, ⟨areaIndex (4,8,9),false,(234223/500000)⟩,
   ⟨areaIndex (4,7,8),false,(256011/1000000)⟩, ⟨areaIndex (4,5,8),true,(105141/1000000)⟩, ⟨areaIndex (3,8,9),false,(470331/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 88, 43, 700, 96, 99, 44],⟨areaIndex (1,2,8),true,(104819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[4, 89, 44, 701, 4],⟨areaIndex (3,5,8),false,(21149/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[3, 90, 48, 12, 722, 117, 82],⟨areaIndex (1,3,8),true,(259449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[4, 91, 49, 13, 32, 31],⟨areaIndex (1,7,8),false,(241389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[5, 92, 50, 14, 717, 117, 39],⟨areaIndex (2,3,8),true,(252213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[6, 93, 51, 15, 6],⟨areaIndex (4,5,8),false,(17761/50000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(17761/50000)⟩, ⟨areaIndex (2,3,8),true,(252213/1000000)⟩, ⟨areaIndex (1,7,8),false,(241389/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(259449/1000000)⟩, ⟨areaIndex (3,5,8),false,(21149/62500)⟩, ⟨areaIndex (1,2,8),true,(104819/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(432251/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(455659/1000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(145933/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(87843/200000)⟩, ⟨areaIndex (0,1,8),true,(13779/40000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(249907/500000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(400017/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(86117/500000)⟩,
   ⟨areaIndex (0,2,7),false,(497671/1000000)⟩, ⟨areaIndex (0,2,8),true,(191237/500000)⟩, ⟨areaIndex (0,2,8),false,(148961/200000)⟩,
   ⟨areaIndex (0,2,9),true,(47173/500000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(20981/125000)⟩,
   ⟨areaIndex (0,3,4),false,(105117/200000)⟩, ⟨areaIndex (0,3,5),true,(473749/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(22343/50000)⟩, ⟨areaIndex (0,3,8),true,(178783/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(21881/50000)⟩, ⟨areaIndex (0,3,9),true,(169991/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(400017/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(1399/10000)⟩,
   ⟨areaIndex (0,4,7),false,(230389/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(37801/125000)⟩,
   ⟨areaIndex (0,4,9),true,(378571/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(48683/250000)⟩,
   ⟨areaIndex (0,5,7),false,(478061/1000000)⟩, ⟨areaIndex (0,5,8),true,(203047/1000000)⟩, ⟨areaIndex (0,5,8),false,(288929/500000)⟩,
   ⟨areaIndex (0,5,9),true,(42687/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(52771/500000)⟩,
   ⟨areaIndex (0,7,8),false,(95427/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(245077/500000)⟩,
   ⟨areaIndex (0,8,9),true,(145771/500000)⟩, ⟨areaIndex (0,8,9),false,(74841/100000)⟩, ⟨areaIndex (1,2,3),true,(55443/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (1,2,4),false,(773007/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(62693/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(95113/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(483999/1000000)⟩, ⟨areaIndex (1,2,8),true,(104819/1000000)⟩, ⟨areaIndex (1,2,8),false,(603707/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(238111/500000)⟩, ⟨areaIndex (1,3,5),true,(726323/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(96659/500000)⟩, ⟨areaIndex (1,3,7),false,(97269/200000)⟩, ⟨areaIndex (1,3,8),true,(259449/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(67327/125000)⟩, ⟨areaIndex (1,3,9),true,(53801/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(703031/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(84913/500000)⟩,
   ⟨areaIndex (1,4,7),false,(414611/1000000)⟩, ⟨areaIndex (1,4,8),true,(172191/1000000)⟩, ⟨areaIndex (1,4,8),false,(42879/100000)⟩,
   ⟨areaIndex (1,4,9),true,(64759/500000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(120287/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(391597/1000000)⟩, ⟨areaIndex (1,5,8),true,(162551/500000)⟩, ⟨areaIndex (1,5,8),false,(120867/200000)⟩,
   ⟨areaIndex (1,5,9),true,(22743/125000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(241389/1000000)⟩, ⟨areaIndex (1,7,9),true,(47947/500000)⟩, ⟨areaIndex (1,7,9),false,(547967/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(17483/125000)⟩, ⟨areaIndex (1,8,9),false,(763369/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(56959/200000)⟩, ⟨areaIndex (2,3,5),true,(738497/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(117763/500000)⟩, ⟨areaIndex (2,3,7),false,(96521/200000)⟩, ⟨areaIndex (2,3,8),true,(252213/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(503789/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(143041/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(21823/100000)⟩,
   ⟨areaIndex (2,4,7),false,(57117/125000)⟩, ⟨areaIndex (2,4,8),true,(95847/500000)⟩, ⟨areaIndex (2,4,8),false,(224583/500000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(12319/40000)⟩, ⟨areaIndex (2,5,8),true,(310211/1000000)⟩, ⟨areaIndex (2,5,8),false,(562021/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(59313/500000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(105289/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(135773/500000)⟩, ⟨areaIndex (2,7,9),true,(98277/1000000)⟩, ⟨areaIndex (2,7,9),false,(51277/125000)⟩,
   ⟨areaIndex (2,8,9),true,(99709/1000000)⟩, ⟨areaIndex (2,8,9),false,(484821/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(261503/1000000)⟩, ⟨areaIndex (3,4,7),true,(112611/1000000)⟩, ⟨areaIndex (3,4,7),false,(124493/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(179517/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(66279/200000)⟩, ⟨areaIndex (3,5,7),false,(72123/125000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(21149/62500)⟩, ⟨areaIndex (3,5,9),true,(271349/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,7,8),true,(63339/500000)⟩, ⟨areaIndex (3,7,8),false,(2931/10000)⟩,
   ⟨areaIndex (3,7,9),true,(77043/500000)⟩, ⟨areaIndex (3,7,9),false,(514901/1000000)⟩, ⟨areaIndex (3,8,9),true,(29563/200000)⟩,
   ⟨areaIndex (3,8,9),false,(470331/1000000)⟩, ⟨areaIndex (4,5,7),true,(160077/500000)⟩, ⟨areaIndex (4,5,7),false,(570347/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(105141/1000000)⟩, ⟨areaIndex (4,5,8),false,(17761/50000)⟩, ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩,
   ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(20641/200000)⟩, ⟨areaIndex (4,7,8),false,(256011/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(36507/250000)⟩, ⟨areaIndex (4,7,9),false,(55143/100000)⟩, ⟨areaIndex (4,8,9),true,(100757/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(234223/500000)⟩, ⟨areaIndex (5,7,8),true,(55961/500000)⟩, ⟨areaIndex (5,7,8),false,(348113/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(516623/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage0
