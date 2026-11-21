module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index)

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
   Bracket.fact (0,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩,
   ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (1,8,9),false,(394865376041/500000000000)⟩,
   ⟨areaIndex (1,7,9),false,(300920283973/500000000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,8),false,(190946557999/250000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩,
   ⟨areaIndex (1,2,8),false,(86754082007/125000000000)⟩, ⟨areaIndex (1,2,7),false,(132583104101/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩,
   ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩, ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (394865376041/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (190946557999/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (86754082007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (132583104101/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (154929/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (175426260319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (52973/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,1,8) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,5) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (2,4,5) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 1 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 1 2 3

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 1 2 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(0,2,4),(0,2,9)]), ((-20164/15625),[(0,2,4)]), ((-20164/15625),[(0,4,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation20 : Relation := .fan (0,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,4)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 9 0 2 3 4

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 1 3 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 7 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 42],⟨areaIndex (1,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 43],⟨areaIndex (2,7,8),false,(281727/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 70, 60],⟨areaIndex (0,1,7),false,(451757/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 73, 47],⟨areaIndex (0,5,8),false,(589909/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 64, 48],⟨areaIndex (1,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 56, 50],⟨areaIndex (2,4,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 59, 50],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 7,[89, 59, 82, 72, 28],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 7,[90, 60, 83, 73, 38],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 8,[90, 53, 79, 70, 35],⟨areaIndex (1,4,8),true,(116623/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[85, 54, 80, 64, 36],⟨areaIndex (2,4,8),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 10,[89, 55, 81, 71, 6],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (2,4,8),true,(41591/250000)⟩, ⟨areaIndex (1,4,8),true,(116623/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(509577/1000000)⟩, ⟨areaIndex (1,4,8),false,(509577/1000000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(451757/1000000)⟩, ⟨areaIndex (2,7,8),false,(281727/1000000)⟩, ⟨areaIndex (1,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[54, 78, 70, 66, 2, 63, 5],⟨areaIndex (1,4,7),true,(7551/62500)⟩⟩, .regular ⟨.polynomial 12,[95, 59, 80, 81, 89, 71, 11],⟨areaIndex (0,1,3),true,(170593/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[96, 56, 5, 82, 89, 72, 50],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩, .regular ⟨.polynomial 14,[85, 3, 59],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 5, 60],⟨areaIndex (2,5,8),false,(622213/1000000)⟩⟩, .regular ⟨.polynomial 16,[68, 2, 57],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 18,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[54, 78, 88, 99, 55, 16],⟨areaIndex (0,5,7),false,(493569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[55, 79, 89, 100, 98, 44],⟨areaIndex (0,7,9),false,(534093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[56, 80, 90, 101, 97, 13, 11],⟨areaIndex (2,4,7),true,(101061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[57, 81, 91, 102, 97, 87, 72],⟨areaIndex (3,4,7),true,(63893/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(63893/500000)⟩, ⟨areaIndex (2,4,7),true,(101061/500000)⟩, ⟨areaIndex (0,7,9),false,(534093/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(493569/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (2,5,8),false,(622213/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (0,1,3),true,(170593/1000000)⟩, ⟨areaIndex (1,4,7),true,(7551/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[52, 71, 93, 97, 101, 86, 83],⟨areaIndex (1,7,9),true,(102483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[51, 69, 13, 95, 11, 89, 88],⟨areaIndex (1,3,8),true,(90951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[52, 70, 14, 96, 102, 83, 82],⟨areaIndex (2,3,8),true,(45119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, true⟩,[33, 72, 78, 4, 94, 43, 42],⟨areaIndex (1,3,7),false,(610957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[34, 73, 79, 5, 19, 40],⟨areaIndex (1,4,7),false,(475327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[35, 74, 80, 6, 34, 33],⟨areaIndex (2,7,9),false,(90217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, false⟩,[36, 75, 81, 7, 37, 32, 31],⟨areaIndex (3,7,9),false,(566989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[37, 76, 82, 8, 37],⟨areaIndex (4,5,7),false,(117291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[38, 77, 83, 9, 37, 32],⟨areaIndex (4,7,9),false,(36549/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[39, 77, 15, 22, 109, 62, 61],⟨areaIndex (0,3,8),false,(342027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, true⟩,[40, 78, 16, 23, 109, 60],⟨areaIndex (0,4,8),false,(92361/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[41, 79, 17, 24, 16, 19],⟨areaIndex (0,5,8),true,(61813/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(61813/500000)⟩, ⟨areaIndex (0,4,8),false,(92361/250000)⟩, ⟨areaIndex (0,3,8),false,(342027/500000)⟩,
   ⟨areaIndex (4,7,9),false,(36549/62500)⟩, ⟨areaIndex (4,5,7),false,(117291/200000)⟩, ⟨areaIndex (3,7,9),false,(566989/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(90217/200000)⟩, ⟨areaIndex (1,4,7),false,(475327/1000000)⟩, ⟨areaIndex (1,3,7),false,(610957/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(45119/250000)⟩, ⟨areaIndex (1,3,8),true,(90951/500000)⟩, ⟨areaIndex (1,7,9),true,(102483/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[42, 80, 18, 25, 27, 48],⟨areaIndex (1,4,8),false,(491523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[43, 81, 19, 26, 43],⟨areaIndex (2,4,8),false,(502939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[44, 82, 20, 27, 43, 42],⟨areaIndex (2,8,9),false,(102499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, false⟩,[45, 83, 21, 28, 46, 41, 40],⟨areaIndex (3,8,9),false,(22643/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[46, 84, 22, 29, 45, 40],⟨areaIndex (4,8,9),false,(256933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[24, 81, 26, 92, 123, 121, 119],⟨areaIndex (0,1,7),true,(151/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[10, 82, 84, 86, 103, 29],⟨areaIndex (1,4,8),true,(129213/1000000)⟩⟩, .support 19 ⟨areaIndex (0,2,4), areaIndex (0,2,9), areaIndex (0,4,9), (20164/15625)⟩ [118, 73] ⟨areaIndex (0,4,9),true,(66061/200000)⟩,
   .regular ⟨.polynomial 1,[29, 86],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩, .regular ⟨.polynomial 1,[51, 30],⟨areaIndex (4,7,8),false,(275089/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 114, 104],⟨areaIndex (0,1,8),true,(767/2500)⟩⟩, .regular ⟨.polynomial 20,[120, 118, 23],⟨areaIndex (0,3,4),true,(156893/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(156893/500000)⟩, ⟨areaIndex (0,1,8),true,(767/2500)⟩, ⟨areaIndex (4,7,8),false,(275089/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (0,4,9),true,(66061/200000)⟩, ⟨areaIndex (1,4,8),true,(129213/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(151/1250)⟩, ⟨areaIndex (4,8,9),false,(256933/500000)⟩, ⟨areaIndex (3,8,9),false,(22643/40000)⟩,
   ⟨areaIndex (2,8,9),false,(102499/200000)⟩, ⟨areaIndex (2,4,8),false,(502939/1000000)⟩, ⟨areaIndex (1,4,8),false,(491523/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[118, 12, 92],⟨areaIndex (0,4,5),true,(154813/500000)⟩⟩, .regular ⟨.polynomial 21,[131, 4, 30, 40, 81],⟨areaIndex (1,2,5),true,(54563/500000)⟩⟩,
   .regular ⟨.polynomial 9,[125, 94, 120, 5, 76],⟨areaIndex (2,4,8),true,(83511/500000)⟩⟩, .regular ⟨.polynomial 22,[32, 95, 2, 33, 57],⟨areaIndex (0,5,8),true,(65343/500000)⟩⟩,
   .regular ⟨.polynomial 11,[94, 2, 110, 7, 9, 103, 35],⟨areaIndex (1,4,7),true,(140173/1000000)⟩⟩, .regular ⟨.polynomial 14,[123, 1, 97],⟨areaIndex (0,4,5),true,(158343/500000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 3, 98],⟨areaIndex (2,5,8),false,(124311/200000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(158343/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (2,3,4),false,(9391/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[91, 115, 125, 15, 132, 48, 6],⟨areaIndex (2,4,7),true,(204781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[92, 116, 126, 16, 10, 122, 107],⟨areaIndex (3,4,7),true,(132859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[65, 104, 110, 1, 2, 39],⟨areaIndex (2,3,7),false,(22239/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(22239/40000)⟩, ⟨areaIndex (3,4,7),true,(132859/1000000)⟩, ⟨areaIndex (2,4,7),true,(204781/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(9391/31250)⟩, ⟨areaIndex (0,2,5),true,(158343/500000)⟩, ⟨areaIndex (2,5,8),false,(124311/200000)⟩,
   ⟨areaIndex (0,4,5),true,(158343/500000)⟩, ⟨areaIndex (1,4,7),true,(140173/1000000)⟩, ⟨areaIndex (0,5,8),true,(65343/500000)⟩,
   ⟨areaIndex (2,4,8),true,(83511/500000)⟩, ⟨areaIndex (1,2,5),true,(54563/500000)⟩, ⟨areaIndex (0,4,5),true,(154813/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[66, 105, 111, 2, 3, 63],⟨areaIndex (3,4,7),false,(26761/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[67, 106, 112, 3, 67],⟨areaIndex (4,5,7),false,(145949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[68, 106, 44, 11, 6, 8],⟨areaIndex (0,5,8),true,(8501/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[69, 107, 45, 12, 6, 43],⟨areaIndex (2,3,8),false,(153703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[70, 108, 46, 13, 7, 67],⟨areaIndex (3,4,8),false,(360433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 105, 50, 116, 147, 145, 18],⟨areaIndex (0,1,7),true,(124989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 106, 108, 110, 127, 13],⟨areaIndex (1,4,8),true,(26577/200000)⟩⟩, .regular ⟨.polynomial 2,[1, 135, 125],⟨areaIndex (0,1,8),true,(310989/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[141, 139, 9],⟨areaIndex (0,3,4),true,(318859/1000000)⟩⟩, .regular ⟨.polynomial 3,[139, 6, 113],⟨areaIndex (0,4,5),true,(10063/31250)⟩⟩,
   .regular ⟨.polynomial 4,[82, 3, 114],⟨areaIndex (1,5,8),false,(163923/250000)⟩⟩, .regular ⟨.polynomial 21,[153, 26, 15, 62, 103],⟨areaIndex (1,2,5),true,(112667/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(112667/1000000)⟩, ⟨areaIndex (1,5,8),false,(163923/250000)⟩, ⟨areaIndex (0,4,5),true,(10063/31250)⟩,
   ⟨areaIndex (0,3,4),true,(318859/1000000)⟩, ⟨areaIndex (0,1,8),true,(310989/1000000)⟩, ⟨areaIndex (1,4,8),true,(26577/200000)⟩,
   ⟨areaIndex (0,1,7),true,(124989/1000000)⟩, ⟨areaIndex (3,4,8),false,(360433/1000000)⟩, ⟨areaIndex (2,3,8),false,(153703/250000)⟩,
   ⟨areaIndex (0,5,8),true,(8501/62500)⟩, ⟨areaIndex (4,5,7),false,(145949/250000)⟩, ⟨areaIndex (3,4,7),false,(26761/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[16, 124, 64, 27, 104],⟨areaIndex (2,5,9),true,(21651/200000)⟩⟩, .regular ⟨.polynomial 25,[129, 121, 128, 123, 16],⟨areaIndex (3,5,9),true,(15993/100000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 118, 4, 56, 80],⟨areaIndex (0,5,8),true,(137743/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 120, 136, 126, 81],⟨areaIndex (1,5,7),true,(27217/250000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 4, 134, 31, 9, 127, 21],⟨areaIndex (1,4,7),true,(141401/1000000)⟩⟩, .regular ⟨.polynomial 14,[147, 2, 121],⟨areaIndex (0,4,5),true,(323743/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 136, 118],⟨areaIndex (1,5,8),true,(73717/250000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(323743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[114, 138, 148, 14, 155, 71, 29],⟨areaIndex (2,4,7),true,(205167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[115, 139, 149, 15, 12, 145, 130],⟨areaIndex (3,4,7),true,(133599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[94, 126, 3, 15, 147, 134, 9],⟨areaIndex (2,8,9),true,(95299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 123, 141, 7, 148, 10, 0],⟨areaIndex (2,7,9),true,(19109/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(19109/200000)⟩, ⟨areaIndex (2,8,9),true,(95299/1000000)⟩, ⟨areaIndex (3,4,7),true,(133599/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(205167/1000000)⟩, ⟨areaIndex (0,2,5),true,(323743/1000000)⟩, ⟨areaIndex (1,5,8),true,(73717/250000)⟩,
   ⟨areaIndex (0,4,5),true,(323743/1000000)⟩, ⟨areaIndex (1,4,7),true,(141401/1000000)⟩, ⟨areaIndex (1,5,7),true,(27217/250000)⟩,
   ⟨areaIndex (0,5,8),true,(137743/1000000)⟩, ⟨areaIndex (3,5,9),true,(15993/100000)⟩, ⟨areaIndex (2,5,9),true,(21651/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[90, 129, 135, 3, 90],⟨areaIndex (4,5,7),false,(58341/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[91, 129, 67, 34, 5, 7],⟨areaIndex (0,5,8),true,(139047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 126, 71, 137, 168, 166, 18],⟨areaIndex (0,1,7),true,(7851/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 127, 129, 131, 148, 10],⟨areaIndex (1,4,8),true,(133169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[3, 128, 130, 132, 140, 15, 4],⟨areaIndex (2,8,9),true,(95837/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 157, 147],⟨areaIndex (0,1,8),true,(4869/15625)⟩⟩,
   .regular ⟨.polynomial 20,[163, 161, 8],⟨areaIndex (0,3,4),true,(319599/1000000)⟩⟩, .regular ⟨.polynomial 3,[161, 5, 135],⟨areaIndex (0,4,5),true,(325047/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[104, 4, 136],⟨areaIndex (1,5,8),false,(40963/62500)⟩⟩, .regular ⟨.polynomial 21,[175, 48, 13, 84, 125],⟨areaIndex (1,2,5),true,(56767/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 146, 86, 49, 126],⟨areaIndex (2,5,9),true,(109/1000)⟩⟩, .regular ⟨.polynomial 28,[171, 143, 4, 150, 38],⟨areaIndex (0,3,9),true,(8051/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(8051/40000)⟩, ⟨areaIndex (2,5,9),true,(109/1000)⟩, ⟨areaIndex (1,2,5),true,(56767/500000)⟩,
   ⟨areaIndex (1,5,8),false,(40963/62500)⟩, ⟨areaIndex (0,4,5),true,(325047/1000000)⟩, ⟨areaIndex (0,3,4),true,(319599/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4869/15625)⟩, ⟨areaIndex (2,8,9),true,(95837/1000000)⟩, ⟨areaIndex (1,4,8),true,(133169/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7851/62500)⟩, ⟨areaIndex (0,5,8),true,(139047/1000000)⟩, ⟨areaIndex (4,5,7),false,(58341/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[16, 140, 4, 78, 102],⟨areaIndex (0,5,8),true,(13947/100000)⟩⟩, .regular ⟨.polynomial 26,[3, 142, 158, 148, 103],⟨areaIndex (1,5,7),true,(109143/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[140, 4, 156, 53, 10, 149, 43],⟨areaIndex (1,4,7),true,(141573/1000000)⟩⟩, .regular ⟨.polynomial 14,[169, 2, 143],⟨areaIndex (0,4,5),true,(32547/100000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(32547/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[135, 159, 169, 14, 176, 92, 50],⟨areaIndex (2,4,7),true,(8209/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[136, 160, 170, 15, 11, 166, 151],⟨areaIndex (3,4,7),true,(66853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[129, 147, 6, 173, 7, 151, 29],⟨areaIndex (3,8,9),true,(113999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[11, 144, 162, 6, 169, 9, 15],⟨areaIndex (2,7,9),true,(47871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[111, 150, 156, 3, 111],⟨areaIndex (4,5,7),false,(72919/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[112, 150, 88, 55, 5, 6],⟨areaIndex (0,5,8),true,(139789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[52, 147, 92, 158, 189, 187, 17],⟨areaIndex (0,1,7),true,(12571/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12571/100000)⟩, ⟨areaIndex (0,5,8),true,(139789/1000000)⟩, ⟨areaIndex (4,5,7),false,(72919/125000)⟩,
   ⟨areaIndex (2,7,9),true,(47871/500000)⟩, ⟨areaIndex (3,8,9),true,(113999/1000000)⟩, ⟨areaIndex (3,4,7),true,(66853/500000)⟩,
   ⟨areaIndex (2,4,7),true,(8209/40000)⟩, ⟨areaIndex (0,2,5),true,(32547/100000)⟩, ⟨areaIndex (0,4,5),true,(32547/100000)⟩,
   ⟨areaIndex (1,4,7),true,(141573/1000000)⟩, ⟨areaIndex (1,5,7),true,(109143/1000000)⟩, ⟨areaIndex (0,5,8),true,(13947/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 148, 150, 152, 169, 9],⟨areaIndex (1,4,8),true,(133209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[3, 149, 151, 153, 161, 14, 4],⟨areaIndex (2,8,9),true,(95987/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 178, 168],⟨areaIndex (0,1,8),true,(31171/100000)⟩⟩, .regular ⟨.polynomial 20,[184, 182, 8],⟨areaIndex (0,3,4),true,(159853/500000)⟩⟩,
   .regular ⟨.polynomial 3,[182, 5, 156],⟨areaIndex (0,4,5),true,(325789/1000000)⟩⟩, .regular ⟨.polynomial 4,[125, 4, 157],⟨areaIndex (1,5,8),false,(81921/125000)⟩⟩,
   .regular ⟨.polynomial 21,[196, 69, 13, 105, 146],⟨areaIndex (1,2,5),true,(56873/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 167, 107, 70, 147],⟨areaIndex (2,5,9),true,(54591/500000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 160, 3, 98, 122],⟨areaIndex (0,5,8),true,(34973/250000)⟩⟩, .regular ⟨.polynomial 26,[2, 162, 178, 168, 123],⟨areaIndex (1,5,7),true,(10921/100000)⟩⟩,
   .regular ⟨.polynomial 11,[160, 3, 176, 73, 9, 169, 63],⟨areaIndex (1,4,7),true,(141611/1000000)⟩⟩, .regular ⟨.polynomial 29,[151, 7, 62],⟨areaIndex (0,2,3),false,(862383/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(862383/1000000)⟩, ⟨areaIndex (1,4,7),true,(141611/1000000)⟩, ⟨areaIndex (1,5,7),true,(10921/100000)⟩,
   ⟨areaIndex (0,5,8),true,(34973/250000)⟩, ⟨areaIndex (2,5,9),true,(54591/500000)⟩, ⟨areaIndex (1,2,5),true,(56873/500000)⟩,
   ⟨areaIndex (1,5,8),false,(81921/125000)⟩, ⟨areaIndex (0,4,5),true,(325789/1000000)⟩, ⟨areaIndex (0,3,4),true,(159853/500000)⟩,
   ⟨areaIndex (0,1,8),true,(31171/100000)⟩, ⟨areaIndex (2,8,9),true,(95987/1000000)⟩, ⟨areaIndex (1,4,8),true,(133209/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[190, 3, 164],⟨areaIndex (0,4,5),true,(81473/250000)⟩⟩, .regular ⟨.polynomial 27,[3, 179, 161],⟨areaIndex (1,5,8),true,(29521/100000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(81473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[157, 181, 191, 15, 198, 114, 72],⟨areaIndex (2,4,7),true,(205233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[158, 182, 192, 16, 12, 188, 173],⟨areaIndex (3,4,7),true,(66861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,8,9, false⟩,[154, 0, 196, 198, 148, 21, 166],⟨areaIndex (7,8,9),false,(33161/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[138, 170, 4, 17, 208, 158, 157],⟨areaIndex (0,2,8),false,(1907/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[13, 167, 185, 9, 192, 11, 17],⟨areaIndex (2,7,9),true,(47897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[134, 173, 179, 4, 203, 5],⟨areaIndex (0,2,7),true,(3727/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[135, 174, 180, 5, 135],⟨areaIndex (4,5,7),false,(36459/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[136, 174, 112, 79, 7, 9],⟨areaIndex (0,5,8),true,(13997/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[76, 171, 116, 182, 213, 211, 20],⟨areaIndex (0,1,7),true,(31431/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(31431/250000)⟩, ⟨areaIndex (0,5,8),true,(13997/100000)⟩, ⟨areaIndex (4,5,7),false,(36459/62500)⟩,
   ⟨areaIndex (0,2,7),true,(3727/25000)⟩, ⟨areaIndex (2,7,9),true,(47897/500000)⟩, ⟨areaIndex (0,2,8),false,(1907/2500)⟩,
   ⟨areaIndex (7,8,9),false,(33161/62500)⟩, ⟨areaIndex (3,4,7),true,(66861/500000)⟩, ⟨areaIndex (2,4,7),true,(205233/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(81473/250000)⟩, ⟨areaIndex (1,5,8),true,(29521/100000)⟩, ⟨areaIndex (0,4,5),true,(81473/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 172, 174, 176, 193, 13],⟨areaIndex (1,4,8),true,(133217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[3, 173, 175, 177, 185, 17, 5],⟨areaIndex (2,8,9),true,(3841/40000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 202, 192],⟨areaIndex (0,1,8),true,(77931/250000)⟩⟩, .regular ⟨.polynomial 20,[208, 206, 10],⟨areaIndex (0,3,4),true,(159861/500000)⟩⟩,
   .regular ⟨.polynomial 3,[206, 5, 180],⟨areaIndex (0,4,5),true,(32597/100000)⟩⟩, .regular ⟨.polynomial 4,[149, 4, 181],⟨areaIndex (1,5,8),false,(2048/3125)⟩⟩,
   .regular ⟨.polynomial 21,[220, 93, 15, 129, 170],⟨areaIndex (1,2,5),true,(56899/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 191, 131, 94, 171],⟨areaIndex (2,5,9),true,(109227/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[216, 188, 4, 195, 83],⟨areaIndex (0,3,9),true,(201313/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 185, 4, 123, 147],⟨areaIndex (0,5,8),true,(34999/250000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 187, 203, 193, 148],⟨areaIndex (1,5,7),true,(54613/500000)⟩⟩, .regular ⟨.polynomial 30,[200, 220, 7, 208, 218, 205, 23],⟨areaIndex (1,4,9),true,(15387/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(15387/125000)⟩, ⟨areaIndex (1,5,7),true,(54613/500000)⟩, ⟨areaIndex (0,5,8),true,(34999/250000)⟩,
   ⟨areaIndex (0,3,9),true,(201313/1000000)⟩, ⟨areaIndex (2,5,9),true,(109227/1000000)⟩, ⟨areaIndex (1,2,5),true,(56899/500000)⟩,
   ⟨areaIndex (1,5,8),false,(2048/3125)⟩, ⟨areaIndex (0,4,5),true,(32597/100000)⟩, ⟨areaIndex (0,3,4),true,(159861/500000)⟩,
   ⟨areaIndex (0,1,8),true,(77931/250000)⟩, ⟨areaIndex (2,8,9),true,(3841/40000)⟩, ⟨areaIndex (1,4,8),true,(133217/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 11,[186, 5, 202, 99, 11, 195, 89],⟨areaIndex (1,4,7),true,(7081/50000)⟩⟩, .regular ⟨.polynomial 29,[177, 9, 88],⟨areaIndex (0,2,3),false,(862367/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[216, 4, 190],⟨areaIndex (0,4,5),true,(81499/250000)⟩⟩, .regular ⟨.polynomial 27,[4, 205, 187],⟨areaIndex (1,5,8),true,(147613/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(81499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[183, 207, 217, 17, 231, 22],⟨areaIndex (0,2,7),false,(52677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[184, 208, 218, 18, 225, 141, 99],⟨areaIndex (2,4,7),true,(41047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[185, 209, 219, 19, 15, 215, 200],⟨areaIndex (3,4,7),true,(33431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[186, 210, 220, 20, 108, 8, 193],⟨areaIndex (4,7,9),true,(131993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, true⟩,[185, 2, 224, 24, 229, 182],⟨areaIndex (0,3,7),false,(407927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[186, 3, 225, 25, 13, 209, 202],⟨areaIndex (3,7,9),true,(23643/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[181, 199, 13, 225, 14, 203, 81],⟨areaIndex (3,8,9),true,(28501/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(28501/250000)⟩, ⟨areaIndex (3,7,9),true,(23643/200000)⟩, ⟨areaIndex (0,3,7),false,(407927/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(131993/1000000)⟩, ⟨areaIndex (3,4,7),true,(33431/250000)⟩, ⟨areaIndex (2,4,7),true,(41047/200000)⟩,
   ⟨areaIndex (0,2,7),false,(52677/100000)⟩, ⟨areaIndex (0,2,5),true,(81499/250000)⟩, ⟨areaIndex (1,5,8),true,(147613/500000)⟩,
   ⟨areaIndex (0,4,5),true,(81499/250000)⟩, ⟨areaIndex (0,2,3),false,(862367/1000000)⟩, ⟨areaIndex (1,4,7),true,(7081/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[168, 200, 8, 23, 238, 188, 187],⟨areaIndex (0,2,8),false,(762799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[19, 197, 215, 14, 224, 213, 130],⟨areaIndex (2,3,7),true,(154519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[20, 198, 216, 15, 223, 18, 24],⟨areaIndex (2,7,9),true,(47903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[165, 204, 210, 8, 139, 209],⟨areaIndex (3,5,7),false,(295177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[166, 205, 211, 9, 166],⟨areaIndex (4,5,7),false,(291671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[167, 205, 143, 110, 12, 14],⟨areaIndex (0,5,8),true,(28003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,7, false⟩,[168, 206, 144, 111, 4, 101, 2],⟨areaIndex (3,7,8),false,(459229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[108, 203, 148, 214, 245, 243, 28],⟨areaIndex (0,1,7),true,(62863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 204, 206, 208, 225, 19],⟨areaIndex (1,4,8),true,(133219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[4, 205, 207, 209, 21, 224, 140],⟨areaIndex (1,8,9),true,(58699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 206, 208, 210, 218, 26, 7],⟨areaIndex (2,8,9),true,(48017/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[6, 207, 209, 211, 6],⟨areaIndex (4,5,8),false,(198671/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(198671/500000)⟩, ⟨areaIndex (2,8,9),true,(48017/500000)⟩, ⟨areaIndex (1,8,9),true,(58699/500000)⟩,
   ⟨areaIndex (1,4,8),true,(133219/1000000)⟩, ⟨areaIndex (0,1,7),true,(62863/500000)⟩, ⟨areaIndex (3,7,8),false,(459229/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28003/200000)⟩, ⟨areaIndex (4,5,7),false,(291671/500000)⟩, ⟨areaIndex (3,5,7),false,(295177/500000)⟩,
   ⟨areaIndex (2,7,9),true,(47903/500000)⟩, ⟨areaIndex (2,3,7),true,(154519/1000000)⟩, ⟨areaIndex (0,2,8),false,(762799/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[7, 208, 210, 212, 7],⟨areaIndex (5,7,8),false,(198671/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 237, 227],⟨areaIndex (0,1,8),true,(155863/500000)⟩⟩,
   .regular ⟨.polynomial 20,[243, 241, 18],⟨areaIndex (0,3,4),true,(79931/250000)⟩⟩, .regular ⟨.polynomial 3,[241, 9, 215],⟨areaIndex (0,4,5),true,(65203/200000)⟩⟩,
   .regular ⟨.polynomial 4,[184, 7, 216],⟨areaIndex (1,5,8),false,(327679/500000)⟩⟩, .regular ⟨.polynomial 21,[255, 128, 24, 164, 205],⟨areaIndex (1,2,5),true,(11381/100000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 226, 166, 129, 206],⟨areaIndex (2,5,9),true,(54619/500000)⟩⟩, .regular ⟨.polynomial 22,[26, 219, 3, 157, 181],⟨areaIndex (0,5,8),true,(140021/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 221, 237, 227, 182],⟨areaIndex (1,5,7),true,(10923/100000)⟩⟩, .regular ⟨.polynomial 30,[234, 254, 6, 242, 252, 239, 31],⟨areaIndex (1,4,9),true,(123099/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[224, 4, 236, 234, 152, 229, 123],⟨areaIndex (1,3,7),true,(53827/500000)⟩⟩, .regular ⟨.polynomial 11,[221, 5, 237, 134, 14, 230, 124],⟨areaIndex (1,4,7),true,(70811/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(70811/500000)⟩, ⟨areaIndex (1,3,7),true,(53827/500000)⟩, ⟨areaIndex (1,4,9),true,(123099/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10923/100000)⟩, ⟨areaIndex (0,5,8),true,(140021/1000000)⟩, ⟨areaIndex (2,5,9),true,(54619/500000)⟩,
   ⟨areaIndex (1,2,5),true,(11381/100000)⟩, ⟨areaIndex (1,5,8),false,(327679/500000)⟩, ⟨areaIndex (0,4,5),true,(65203/200000)⟩,
   ⟨areaIndex (0,3,4),true,(79931/250000)⟩, ⟨areaIndex (0,1,8),true,(155863/500000)⟩, ⟨areaIndex (5,7,8),false,(198671/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[250, 4, 224],⟨areaIndex (0,4,5),true,(326021/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(326021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[216, 240, 250, 18, 11, 246, 231],⟨areaIndex (3,4,7),true,(5349/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[212, 0, 254, 256, 212],⟨areaIndex (0,4,7),false,(442491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 224, 242, 7, 251, 240, 157],⟨areaIndex (2,3,7),true,(3863/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 225, 243, 8, 250, 10, 18],⟨areaIndex (2,7,9),true,(95809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[192, 231, 237, 35, 261, 4],⟨areaIndex (0,2,7),true,(149111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[193, 232, 238, 36, 5, 6],⟨areaIndex (0,5,7),true,(137571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[194, 232, 170, 137, 6, 7],⟨areaIndex (0,5,8),true,(70013/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, true⟩,[28, 229, 231, 233, 5, 168],⟨areaIndex (0,7,8),false,(203369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[29, 230, 232, 234, 251, 10],⟨areaIndex (1,4,8),true,(6661/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[30, 231, 233, 235, 243, 16, 5],⟨areaIndex (2,8,9),true,(24009/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(24009/250000)⟩, ⟨areaIndex (1,4,8),true,(6661/50000)⟩, ⟨areaIndex (0,7,8),false,(203369/500000)⟩,
   ⟨areaIndex (0,5,8),true,(70013/500000)⟩, ⟨areaIndex (0,5,7),true,(137571/1000000)⟩, ⟨areaIndex (0,2,7),true,(149111/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(95809/1000000)⟩, ⟨areaIndex (2,3,7),true,(3863/25000)⟩, ⟨areaIndex (0,4,7),false,(442491/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5349/40000)⟩, ⟨areaIndex (0,2,5),true,(326021/1000000)⟩, ⟨areaIndex (0,4,5),true,(326021/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[265, 263, 9],⟨areaIndex (0,3,4),true,(12789/40000)⟩⟩, .regular ⟨.polynomial 3,[263, 4, 237],⟨areaIndex (0,4,5),true,(163013/500000)⟩⟩,
   .regular ⟨.polynomial 4,[206, 3, 238],⟨areaIndex (1,5,8),false,(655357/1000000)⟩⟩, .regular ⟨.polynomial 21,[277, 150, 13, 186, 227],⟨areaIndex (1,2,5),true,(113813/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 248, 188, 151, 228],⟨areaIndex (2,5,9),true,(2731/25000)⟩⟩, .regular ⟨.polynomial 28,[273, 245, 4, 252, 140],⟨areaIndex (0,3,9),true,(100657/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 242, 4, 180, 204],⟨areaIndex (0,5,8),true,(140027/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 244, 260, 250, 205],⟨areaIndex (1,5,7),true,(109231/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[248, 13, 252, 273, 255, 271, 143],⟨areaIndex (0,7,9),true,(103707/1000000)⟩⟩, .regular ⟨.polynomial 29,[233, 8, 144],⟨areaIndex (0,2,3),false,(215591/250000)⟩⟩,
   .regular ⟨.polynomial 14,[272, 3, 246],⟨areaIndex (0,4,5),true,(326027/1000000)⟩⟩, .regular ⟨.polynomial 33,[271, 2, 242],⟨areaIndex (0,8,9),true,(289707/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(289707/1000000)⟩, ⟨areaIndex (0,4,5),true,(326027/1000000)⟩, ⟨areaIndex (0,2,3),false,(215591/250000)⟩,
   ⟨areaIndex (0,7,9),true,(103707/1000000)⟩, ⟨areaIndex (1,5,7),true,(109231/1000000)⟩, ⟨areaIndex (0,5,8),true,(140027/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(100657/500000)⟩, ⟨areaIndex (2,5,9),true,(2731/25000)⟩, ⟨areaIndex (1,2,5),true,(113813/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(655357/1000000)⟩, ⟨areaIndex (0,4,5),true,(163013/500000)⟩, ⟨areaIndex (0,3,4),true,(12789/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[4, 262, 244],⟨areaIndex (1,5,8),true,(295231/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(326027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[240, 264, 274, 42, 286, 11],⟨areaIndex (1,5,7),false,(450663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[235, 254, 19, 280, 289, 274, 11],⟨areaIndex (1,2,7),true,(95199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[13, 248, 266, 8, 273, 11, 16],⟨areaIndex (2,7,9),true,(9581/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[215, 254, 260, 58, 284, 3],⟨areaIndex (0,2,7),true,(18639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[216, 254, 192, 159, 4, 7],⟨areaIndex (0,5,8),true,(35007/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[50, 251, 253, 255, 202, 15, 3],⟨areaIndex (1,2,8),true,(100243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[51, 252, 254, 256, 264, 15, 3],⟨areaIndex (2,8,9),true,(96037/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 281, 198],⟨areaIndex (0,2,8),true,(1367/4000)⟩⟩,
   .regular ⟨.polynomial 3,[284, 3, 258],⟨areaIndex (0,4,5),true,(81507/250000)⟩⟩, .regular ⟨.polynomial 21,[297, 170, 9, 206, 247],⟨areaIndex (1,2,5),true,(56907/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(56907/500000)⟩, ⟨areaIndex (0,4,5),true,(81507/250000)⟩, ⟨areaIndex (0,2,8),true,(1367/4000)⟩,
   ⟨areaIndex (2,8,9),true,(96037/1000000)⟩, ⟨areaIndex (1,2,8),true,(100243/1000000)⟩, ⟨areaIndex (0,5,8),true,(35007/250000)⟩,
   ⟨areaIndex (0,2,7),true,(18639/125000)⟩, ⟨areaIndex (2,7,9),true,(9581/100000)⟩, ⟨areaIndex (1,2,7),true,(95199/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(450663/1000000)⟩, ⟨areaIndex (0,2,5),true,(326027/1000000)⟩, ⟨areaIndex (1,5,8),true,(295231/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[10, 268, 208, 171, 248],⟨areaIndex (2,5,9),true,(109241/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 262, 2, 268, 223],⟨areaIndex (0,5,7),true,(68787/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 262, 3, 200, 224],⟨areaIndex (0,5,8),true,(140029/1000000)⟩⟩, .regular ⟨.polynomial 11,[261, 3, 277, 174, 28, 270, 164],⟨areaIndex (1,4,7),true,(141623/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[56, 291, 0],⟨areaIndex (0,1,4),true,(360349/1000000)⟩⟩, .regular ⟨.polynomial 37,[294, 3, 268],⟨areaIndex (0,3,5),true,(161787/500000)⟩⟩,
   .regular ⟨.polynomial 14,[292, 3, 266],⟨areaIndex (0,4,5),true,(326029/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(326029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[258, 282, 292, 60, 0, 8, 169],⟨areaIndex (2,5,7),false,(376141/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 181, 217, 2, 257],⟨areaIndex (0,5,9),true,(157041/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(157041/1000000)⟩, ⟨areaIndex (2,5,7),false,(376141/1000000)⟩, ⟨areaIndex (0,2,5),true,(326029/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(326029/1000000)⟩, ⟨areaIndex (0,3,5),true,(161787/500000)⟩, ⟨areaIndex (0,1,4),true,(360349/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(141623/1000000)⟩, ⟨areaIndex (0,5,8),true,(140029/1000000)⟩, ⟨areaIndex (0,5,7),true,(68787/500000)⟩,
   ⟨areaIndex (2,5,9),true,(109241/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(170593/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(360349/1000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(62863/500000)⟩,
   ⟨areaIndex (0,1,7),false,(451757/1000000)⟩, ⟨areaIndex (0,1,8),true,(155863/500000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,2,3),false,(215591/250000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(326029/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(18639/125000)⟩,
   ⟨areaIndex (0,2,7),false,(52677/100000)⟩, ⟨areaIndex (0,2,8),true,(1367/4000)⟩, ⟨areaIndex (0,2,8),false,(762799/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(12789/40000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,3,5),true,(161787/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(407927/1000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),false,(342027/500000)⟩, ⟨areaIndex (0,3,9),true,(100657/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(326029/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(442491/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(92361/250000)⟩,
   ⟨areaIndex (0,4,9),true,(66061/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(68787/500000)⟩,
   ⟨areaIndex (0,5,7),false,(493569/1000000)⟩, ⟨areaIndex (0,5,8),true,(140029/1000000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(157041/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(203369/500000)⟩, ⟨areaIndex (0,7,9),true,(103707/1000000)⟩, ⟨areaIndex (0,7,9),false,(534093/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(289707/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(56907/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(95199/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(132583104101/250000000000)⟩, ⟨areaIndex (1,2,8),true,(100243/1000000)⟩, ⟨areaIndex (1,2,8),false,(86754082007/125000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(53827/500000)⟩, ⟨areaIndex (1,3,7),false,(610957/1000000)⟩, ⟨areaIndex (1,3,8),true,(90951/500000)⟩,
   ⟨areaIndex (1,3,8),false,(190946557999/250000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(141623/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(475327/1000000)⟩, ⟨areaIndex (1,4,8),true,(6661/50000)⟩, ⟨areaIndex (1,4,8),false,(491523/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(123099/1000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(109231/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(450663/1000000)⟩, ⟨areaIndex (1,5,8),true,(295231/1000000)⟩, ⟨areaIndex (1,5,8),false,(655357/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(281727/1000000)⟩, ⟨areaIndex (1,7,9),true,(102483/1000000)⟩, ⟨areaIndex (1,7,9),false,(300920283973/500000000000)⟩,
   ⟨areaIndex (1,8,9),true,(58699/500000)⟩, ⟨areaIndex (1,8,9),false,(394865376041/500000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(9391/31250)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(3863/25000)⟩, ⟨areaIndex (2,3,7),false,(22239/40000)⟩, ⟨areaIndex (2,3,8),true,(45119/250000)⟩,
   ⟨areaIndex (2,3,8),false,(153703/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(41047/200000)⟩,
   ⟨areaIndex (2,4,7),false,(509577/1000000)⟩, ⟨areaIndex (2,4,8),true,(83511/500000)⟩, ⟨areaIndex (2,4,8),false,(502939/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(376141/1000000)⟩, ⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (2,5,8),false,(124311/200000)⟩,
   ⟨areaIndex (2,5,9),true,(109241/1000000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩,
   ⟨areaIndex (2,7,8),false,(281727/1000000)⟩, ⟨areaIndex (2,7,9),true,(9581/100000)⟩, ⟨areaIndex (2,7,9),false,(90217/200000)⟩,
   ⟨areaIndex (2,8,9),true,(96037/1000000)⟩, ⟨areaIndex (2,8,9),false,(102499/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (3,4,7),true,(5349/40000)⟩, ⟨areaIndex (3,4,7),false,(26761/62500)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(360433/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(295177/500000)⟩,
   ⟨areaIndex (3,5,9),true,(15993/100000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(459229/1000000)⟩, ⟨areaIndex (3,7,9),true,(23643/200000)⟩, ⟨areaIndex (3,7,9),false,(566989/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28501/250000)⟩, ⟨areaIndex (3,8,9),false,(22643/40000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),false,(291671/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(198671/500000)⟩,
   ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩, ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(275089/1000000)⟩, ⟨areaIndex (4,7,9),true,(131993/1000000)⟩, ⟨areaIndex (4,7,9),false,(36549/62500)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(256933/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),false,(198671/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(33161/62500)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmStage0
