module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmpStage0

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
   Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,3,8) true, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,4,5),false,(72027/125000)⟩,
   ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,8,9),false,(394865376041/500000000000)⟩, ⟨areaIndex (1,7,9),false,(300920283973/500000000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩,
   ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,1,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 2 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 1 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 7 2 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 1 2 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .six 2 5 0 3 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 0 1 2 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 2 3 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 8 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 8 0 1 2 3

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,5,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 7 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 3 1 4 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 0 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 8 9 1 2 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,5,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,5,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 38],⟨areaIndex (1,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[32, 64, 55],⟨areaIndex (0,1,7),false,(451757/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 67, 41],⟨areaIndex (0,5,8),false,(589909/1000000)⟩⟩, .regular ⟨.polynomial 3,[16, 58, 42],⟨areaIndex (1,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 52, 43],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 5,[76, 71, 75, 73, 31],⟨areaIndex (0,2,7),true,(35603/250000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 53, 76, 66, 33],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 7,[59, 52, 57, 56, 14],⟨areaIndex (2,4,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 50, 77, 58, 16],⟨areaIndex (0,3,9),true,(92663/500000)⟩⟩, .regular ⟨.polynomial 9,[60, 51, 59, 53, 17],⟨areaIndex (3,5,9),true,(213591/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 49, 75, 66, 34],⟨areaIndex (1,4,8),true,(116623/1000000)⟩⟩, .regular ⟨.polynomial 11,[81, 50, 76, 60, 35],⟨areaIndex (2,4,8),true,(41591/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(41591/250000)⟩, ⟨areaIndex (1,4,8),true,(116623/1000000)⟩, ⟨areaIndex (3,5,9),true,(213591/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(92663/500000)⟩, ⟨areaIndex (2,4,9),true,(52157/500000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (0,2,7),true,(35603/250000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(509577/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(589909/1000000)⟩, ⟨areaIndex (0,1,7),false,(451757/1000000)⟩, ⟨areaIndex (1,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 52, 68, 58, 17],⟨areaIndex (1,5,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 13,[86, 52, 78, 68, 9],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 8, 6, 82, 64, 80, 22],⟨areaIndex (0,7,9),true,(413/4000)⟩⟩, .regular ⟨.polynomial 15,[53, 76, 69, 64, 4, 61, 10],⟨areaIndex (1,4,7),true,(7551/62500)⟩⟩,
   .regular ⟨.polynomial 16,[68, 52, 58, 62, 66, 56, 20],⟨areaIndex (3,5,7),true,(2981/20000)⟩⟩, .regular ⟨.polynomial 17,[94, 55, 10, 80, 87, 71, 50],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 18,[92, 84, 2],⟨areaIndex (0,1,4),true,(4794/15625)⟩⟩, .regular ⟨.polynomial 19,[84, 5, 58],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 74, 57],⟨areaIndex (1,5,8),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 74, 57],⟨areaIndex (1,5,9),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 10, 61],⟨areaIndex (2,5,8),false,(622213/1000000)⟩⟩, .regular ⟨.polynomial 23,[69, 5, 60],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (2,5,8),false,(622213/1000000)⟩, ⟨areaIndex (1,5,9),true,(72161/250000)⟩,
   ⟨areaIndex (1,5,8),true,(72161/250000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (0,1,4),true,(4794/15625)⟩,
   ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (3,5,7),true,(2981/20000)⟩, ⟨areaIndex (1,4,7),true,(7551/62500)⟩,
   ⟨areaIndex (0,7,9),true,(413/4000)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (1,5,7),true,(25661/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 25,[69],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[57, 80, 89, 100, 58, 23],⟨areaIndex (0,5,7),false,(493569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[58, 81, 90, 101, 97, 20, 15],⟨areaIndex (2,4,7),true,(101061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[53, 11, 92, 96, 100, 85, 6],⟨areaIndex (1,7,9),true,(3591/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,4, false⟩,[53, 68, 15, 94, 10, 85],⟨areaIndex (1,4,8),true,(119957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[54, 69, 16, 95, 105, 43],⟨areaIndex (1,5,8),false,(6591/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 70, 17, 96, 22, 73, 21],⟨areaIndex (3,8,9),true,(2963/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[54, 68, 17, 96, 101, 76, 74],⟨areaIndex (3,4,7),true,(134473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[55, 69, 18, 97, 100, 74, 1],⟨areaIndex (3,7,8),true,(2307/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[47, 73, 13, 4, 94, 26, 79],⟨areaIndex (2,8,9),true,(122013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 72, 89, 22, 95, 80, 0],⟨areaIndex (2,7,9),true,(123763/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(123763/1000000)⟩, ⟨areaIndex (2,8,9),true,(122013/1000000)⟩, ⟨areaIndex (3,7,8),true,(2307/20000)⟩,
   ⟨areaIndex (3,4,7),true,(134473/1000000)⟩, ⟨areaIndex (3,8,9),true,(2963/25000)⟩, ⟨areaIndex (1,5,8),false,(6591/10000)⟩,
   ⟨areaIndex (1,4,8),true,(119957/1000000)⟩, ⟨areaIndex (1,7,9),true,(3591/31250)⟩, ⟨areaIndex (2,4,7),true,(101061/500000)⟩,
   ⟨areaIndex (0,5,7),false,(493569/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[41, 76, 82, 8, 86, 78, 26],⟨areaIndex (3,7,9),true,(15081/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[42, 77, 83, 9, 42],⟨areaIndex (4,5,7),false,(117291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[43, 77, 14, 26, 13, 18],⟨areaIndex (0,5,8),true,(61813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 76, 21, 85, 116, 114, 112],⟨areaIndex (0,1,7),true,(151/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 77, 78, 79, 96, 24],⟨areaIndex (1,4,8),true,(129213/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 79],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 1,[2, 105, 96],⟨areaIndex (0,1,8),true,(767/2500)⟩⟩, .regular ⟨.polynomial 27,[111, 109, 10],⟨areaIndex (0,3,4),true,(320473/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[112, 107, 10],⟨areaIndex (0,3,8),true,(6027/20000)⟩⟩, .regular ⟨.polynomial 2,[110, 6, 84],⟨areaIndex (0,4,5),true,(154813/500000)⟩⟩,
   .regular ⟨.polynomial 29,[92, 10, 82],⟨areaIndex (2,5,9),true,(309763/1000000)⟩⟩, .regular ⟨.polynomial 30,[124, 5, 22, 40, 76],⟨areaIndex (1,2,5),true,(54563/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(54563/500000)⟩, ⟨areaIndex (2,5,9),true,(309763/1000000)⟩, ⟨areaIndex (0,4,5),true,(154813/500000)⟩,
   ⟨areaIndex (0,3,8),true,(6027/20000)⟩, ⟨areaIndex (0,3,4),true,(320473/1000000)⟩, ⟨areaIndex (0,1,8),true,(767/2500)⟩,
   ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (1,4,8),true,(129213/1000000)⟩, ⟨areaIndex (0,1,7),true,(151/1250)⟩,
   ⟨areaIndex (0,5,8),true,(61813/500000)⟩, ⟨areaIndex (4,5,7),false,(117291/200000)⟩, ⟨areaIndex (3,7,9),true,(15081/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 6,[125, 40, 118, 108, 75],⟨areaIndex (1,2,4),true,(109779/1000000)⟩⟩, .regular ⟨.polynomial 7,[101, 2, 99, 7, 23],⟨areaIndex (2,4,9),true,(141103/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[121, 92, 6, 100, 58],⟨areaIndex (0,3,9),true,(197931/1000000)⟩⟩, .regular ⟨.polynomial 31,[121, 93, 7, 1, 74],⟨areaIndex (2,3,4),true,(124709/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[122, 91, 117, 10, 76],⟨areaIndex (2,4,8),true,(83511/500000)⟩⟩, .regular ⟨.polynomial 32,[28, 93, 7, 99, 58],⟨areaIndex (0,5,7),true,(123757/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[29, 93, 8, 30, 59],⟨areaIndex (0,5,8),true,(65343/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 95, 111, 101, 60],⟨areaIndex (1,5,7),true,(107747/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[98, 50, 6, 124, 106, 122, 64],⟨areaIndex (0,7,9),true,(114431/1000000)⟩⟩, .regular ⟨.polynomial 15,[95, 9, 111, 15, 16, 103, 34],⟨areaIndex (1,4,7),true,(140173/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 94, 100, 104, 108, 98, 62],⟨areaIndex (3,5,7),true,(1887/12500)⟩⟩, .regular ⟨.polynomial 17,[136, 97, 10, 122, 129, 113, 92],⟨areaIndex (2,7,8),true,(99811/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(99811/1000000)⟩, ⟨areaIndex (3,5,7),true,(1887/12500)⟩, ⟨areaIndex (1,4,7),true,(140173/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(114431/1000000)⟩, ⟨areaIndex (1,5,7),true,(107747/1000000)⟩, ⟨areaIndex (0,5,8),true,(65343/500000)⟩,
   ⟨areaIndex (0,5,7),true,(123757/1000000)⟩, ⟨areaIndex (2,4,8),true,(83511/500000)⟩, ⟨areaIndex (2,3,4),true,(124709/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(197931/1000000)⟩, ⟨areaIndex (2,4,9),true,(141103/1000000)⟩, ⟨areaIndex (1,2,4),true,(109779/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[8, 96, 104, 24, 18, 23, 34],⟨areaIndex (4,7,9),true,(7241/40000)⟩⟩, .regular ⟨.polynomial 19,[126, 6, 100],⟨areaIndex (0,4,5),true,(158343/500000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 33, 98],⟨areaIndex (1,5,9),true,(315659/1000000)⟩⟩, .regular ⟨.polynomial 23,[109, 3, 100],⟨areaIndex (2,5,8),true,(285811/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(158343/500000)⟩⟩, .regular ⟨.polynomial 35,[13],⟨areaIndex (2,4,5),false,(875291/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24],⟨areaIndex (2,3,4),false,(9391/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[98, 121, 130, 27, 137, 18, 14],⟨areaIndex (2,4,7),true,(102907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[93, 9, 14, 136, 140, 125, 5],⟨areaIndex (1,7,9),true,(117783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[93, 108, 14, 134, 18, 111, 59],⟨areaIndex (3,8,9),true,(12003/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[92, 106, 13, 16, 26, 114, 112],⟨areaIndex (3,4,7),true,(70609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[93, 107, 14, 17, 26, 112, 1],⟨areaIndex (3,7,8),true,(3713/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3713/31250)⟩, ⟨areaIndex (3,4,7),true,(70609/500000)⟩, ⟨areaIndex (3,8,9),true,(12003/100000)⟩,
   ⟨areaIndex (1,7,9),true,(117783/1000000)⟩, ⟨areaIndex (2,4,7),true,(102907/500000)⟩, ⟨areaIndex (2,3,4),false,(9391/31250)⟩,
   ⟨areaIndex (2,4,5),false,(875291/1000000)⟩, ⟨areaIndex (0,2,5),true,(158343/500000)⟩, ⟨areaIndex (2,5,8),true,(285811/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(315659/1000000)⟩, ⟨areaIndex (0,4,5),true,(158343/500000)⟩, ⟨areaIndex (4,7,9),true,(7241/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[85, 112, 16, 14, 132, 22, 25],⟨areaIndex (2,7,9),true,(26669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 113, 119, 5, 123, 115, 63],⟨areaIndex (3,7,9),true,(24271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 114, 120, 6, 8],⟨areaIndex (4,5,7),false,(576477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 114, 11, 22, 10, 13],⟨areaIndex (0,5,8),true,(4283/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 115, 12, 23, 10],⟨areaIndex (2,5,8),false,(615269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 114, 17, 123, 154, 152, 34],⟨areaIndex (0,1,7),true,(31329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[80, 117, 119, 121, 4, 17, 114],⟨areaIndex (7,8,9),true,(111783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 116, 117, 118, 135, 21],⟨areaIndex (1,4,8),true,(33643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 117, 118, 119, 30, 33, 7],⟨areaIndex (2,8,9),true,(163057/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 119],⟨areaIndex (2,4,5),true,(699661/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 120],⟨areaIndex (2,7,8),false,(275441/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 146, 137],⟨areaIndex (0,1,8),true,(77829/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(77829/250000)⟩, ⟨areaIndex (2,7,8),false,(275441/1000000)⟩, ⟨areaIndex (2,4,5),true,(699661/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(163057/1000000)⟩, ⟨areaIndex (1,4,8),true,(33643/250000)⟩, ⟨areaIndex (7,8,9),true,(111783/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31329/250000)⟩, ⟨areaIndex (2,5,8),false,(615269/1000000)⟩, ⟨areaIndex (0,5,8),true,(4283/31250)⟩,
   ⟨areaIndex (4,5,7),false,(576477/1000000)⟩, ⟨areaIndex (3,7,9),true,(24271/200000)⟩, ⟨areaIndex (2,7,9),true,(26669/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[152, 150, 13],⟨areaIndex (0,3,4),true,(163609/500000)⟩⟩, .regular ⟨.polynomial 28,[153, 148, 13],⟨areaIndex (0,3,8),true,(19051/62500)⟩⟩,
   .regular ⟨.polynomial 2,[151, 10, 125],⟨areaIndex (0,4,5),true,(20191/62500)⟩⟩, .regular ⟨.polynomial 3,[100, 7, 126],⟨areaIndex (1,5,8),false,(130801/200000)⟩⟩,
   .regular ⟨.polynomial 29,[134, 15, 124],⟨areaIndex (2,5,9),true,(63869/200000)⟩⟩, .regular ⟨.polynomial 30,[166, 7, 24, 40, 118],⟨areaIndex (1,2,5),true,(28311/250000)⟩⟩,
   .regular ⟨.polynomial 6,[167, 40, 160, 150, 109],⟨areaIndex (0,2,9),true,(50049/500000)⟩⟩, .regular ⟨.polynomial 6,[168, 41, 161, 151, 118],⟨areaIndex (1,2,4),true,(57419/500000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 3, 142, 10, 66],⟨areaIndex (2,4,9),true,(145483/1000000)⟩⟩, .regular ⟨.polynomial 8,[164, 135, 8, 143, 26],⟨areaIndex (0,3,9),true,(203633/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[145, 136, 144, 138, 27],⟨areaIndex (3,5,9),true,(217491/1000000)⟩⟩, .regular ⟨.polynomial 31,[165, 137, 10, 2, 118],⟨areaIndex (2,3,4),true,(127419/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(127419/1000000)⟩, ⟨areaIndex (3,5,9),true,(217491/1000000)⟩, ⟨areaIndex (0,3,9),true,(203633/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(145483/1000000)⟩, ⟨areaIndex (1,2,4),true,(57419/500000)⟩, ⟨areaIndex (0,2,9),true,(50049/500000)⟩,
   ⟨areaIndex (1,2,5),true,(28311/250000)⟩, ⟨areaIndex (2,5,9),true,(63869/200000)⟩, ⟨areaIndex (1,5,8),false,(130801/200000)⟩,
   ⟨areaIndex (0,4,5),true,(20191/62500)⟩, ⟨areaIndex (0,3,8),true,(19051/62500)⟩, ⟨areaIndex (0,3,4),true,(163609/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[166, 135, 161, 14, 120],⟨areaIndex (2,4,8),true,(167043/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 137, 10, 143, 31],⟨areaIndex (0,5,7),true,(33817/250000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 137, 11, 34, 32],⟨areaIndex (0,5,8),true,(2174/15625)⟩⟩, .regular ⟨.polynomial 12,[9, 139, 155, 145, 33],⟨areaIndex (1,5,7),true,(54917/500000)⟩⟩,
   .regular ⟨.polynomial 36,[168, 11, 26, 35, 6, 146, 74],⟨areaIndex (0,7,9),true,(3019/25000)⟩⟩, .regular ⟨.polynomial 15,[139, 11, 155, 19, 21, 147, 24],⟨areaIndex (1,4,7),true,(71607/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 138, 144, 148, 152, 142, 106],⟨areaIndex (3,5,7),true,(18973/125000)⟩⟩, .regular ⟨.polynomial 17,[180, 141, 11, 166, 173, 157, 136],⟨areaIndex (2,7,8),true,(50187/500000)⟩⟩,
   .regular ⟨.polynomial 37,[181, 25, 164, 167, 13, 158, 21],⟨areaIndex (0,1,9),true,(5147/50000)⟩⟩, .regular ⟨.polynomial 34,[9, 141, 149, 32, 23, 31, 79],⟨areaIndex (4,7,9),true,(92899/500000)⟩⟩,
   .regular ⟨.polynomial 19,[171, 7, 145],⟨areaIndex (0,4,5),true,(20321/62500)⟩⟩, .regular ⟨.polynomial 21,[7, 38, 143],⟨areaIndex (1,5,9),true,(320617/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(320617/1000000)⟩, ⟨areaIndex (0,4,5),true,(20321/62500)⟩, ⟨areaIndex (4,7,9),true,(92899/500000)⟩,
   ⟨areaIndex (0,1,9),true,(5147/50000)⟩, ⟨areaIndex (2,7,8),true,(50187/500000)⟩, ⟨areaIndex (3,5,7),true,(18973/125000)⟩,
   ⟨areaIndex (1,4,7),true,(71607/500000)⟩, ⟨areaIndex (0,7,9),true,(3019/25000)⟩, ⟨areaIndex (1,5,7),true,(54917/500000)⟩,
   ⟨areaIndex (0,5,8),true,(2174/15625)⟩, ⟨areaIndex (0,5,7),true,(33817/250000)⟩, ⟨areaIndex (2,4,8),true,(167043/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[154, 4, 145],⟨areaIndex (2,5,8),true,(143187/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(20321/62500)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,4,5),false,(872581/1000000)⟩⟩, .regular ⟨.polynomial 35,[29],⟨areaIndex (2,3,4),false,(300339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[143, 166, 175, 34, 182, 20, 15],⟨areaIndex (2,4,7),true,(209551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[138, 10, 15, 181, 8, 170, 5],⟨areaIndex (1,7,9),true,(23753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[138, 153, 15, 179, 20, 156, 19],⟨areaIndex (3,8,9),true,(121181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[137, 151, 14, 17, 30, 159, 157],⟨areaIndex (3,4,7),true,(143269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[138, 152, 15, 18, 30, 157, 1],⟨areaIndex (3,7,8),true,(3741/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 154, 171, 17, 177, 28, 36],⟨areaIndex (2,7,9),true,(136951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 158, 164, 5, 168, 160, 23],⟨areaIndex (3,7,9),true,(7681/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 159, 165, 6, 8],⟨areaIndex (4,5,7),false,(57003/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(57003/100000)⟩, ⟨areaIndex (3,7,9),true,(7681/62500)⟩, ⟨areaIndex (2,7,9),true,(136951/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3741/31250)⟩, ⟨areaIndex (3,4,7),true,(143269/1000000)⟩, ⟨areaIndex (3,8,9),true,(121181/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23753/200000)⟩, ⟨areaIndex (2,4,7),true,(209551/1000000)⟩, ⟨areaIndex (2,3,4),false,(300339/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(872581/1000000)⟩, ⟨areaIndex (0,2,5),true,(20321/62500)⟩, ⟨areaIndex (2,5,8),true,(143187/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 159, 11, 23, 10, 13],⟨areaIndex (0,5,8),true,(1767/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 160, 12, 24, 10],⟨areaIndex (2,5,8),false,(306269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 159, 18, 168, 199, 197, 38],⟨areaIndex (0,1,7),true,(63073/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[125, 162, 164, 166, 4, 17, 159],⟨areaIndex (7,8,9),true,(56401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 161, 162, 163, 180, 22],⟨areaIndex (1,4,8),true,(13659/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 162, 163, 164, 32, 36, 7],⟨areaIndex (2,8,9),true,(1681/10000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 164],⟨areaIndex (2,4,5),true,(10941/15625)⟩⟩, .regular ⟨.polynomial 26,[16, 165],⟨areaIndex (2,7,8),false,(272731/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 191, 182],⟨areaIndex (0,1,8),true,(156073/500000)⟩⟩, .regular ⟨.polynomial 27,[197, 195, 13],⟨areaIndex (0,3,4),true,(329269/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[198, 193, 13],⟨areaIndex (0,3,8),true,(19107/62500)⟩⟩, .regular ⟨.polynomial 2,[196, 10, 170],⟨areaIndex (0,4,5),true,(1023/3125)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(1023/3125)⟩, ⟨areaIndex (0,3,8),true,(19107/62500)⟩, ⟨areaIndex (0,3,4),true,(329269/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(156073/500000)⟩, ⟨areaIndex (2,7,8),false,(272731/1000000)⟩, ⟨areaIndex (2,4,5),true,(10941/15625)⟩,
   ⟨areaIndex (2,8,9),true,(1681/10000)⟩, ⟨areaIndex (1,4,8),true,(13659/100000)⟩, ⟨areaIndex (7,8,9),true,(56401/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63073/500000)⟩, ⟨areaIndex (2,5,8),false,(306269/500000)⟩, ⟨areaIndex (0,5,8),true,(1767/12500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[145, 7, 171],⟨areaIndex (1,5,8),false,(651987/1000000)⟩⟩, .regular ⟨.polynomial 29,[179, 15, 169],⟨areaIndex (2,5,9),true,(322951/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[211, 7, 24, 42, 163],⟨areaIndex (1,2,5),true,(58111/500000)⟩⟩, .regular ⟨.polynomial 6,[212, 42, 205, 195, 154],⟨areaIndex (0,2,9),true,(100623/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[213, 43, 206, 196, 163],⟨areaIndex (1,2,4),true,(115441/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 3, 187, 10, 111],⟨areaIndex (2,4,9),true,(147393/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[209, 180, 8, 188, 26],⟨areaIndex (0,3,9),true,(40877/200000)⟩⟩, .regular ⟨.polynomial 9,[190, 181, 189, 183, 27],⟨areaIndex (3,5,9),true,(217617/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[210, 182, 10, 2, 163],⟨areaIndex (2,3,4),true,(128473/1000000)⟩⟩, .regular ⟨.polynomial 11,[211, 180, 206, 14, 165],⟨areaIndex (2,4,8),true,(16711/100000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 182, 10, 188, 31],⟨areaIndex (0,5,7),true,(138849/1000000)⟩⟩, .regular ⟨.polynomial 33,[33, 182, 11, 34, 32],⟨areaIndex (0,5,8),true,(14209/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14209/100000)⟩, ⟨areaIndex (0,5,7),true,(138849/1000000)⟩, ⟨areaIndex (2,4,8),true,(16711/100000)⟩,
   ⟨areaIndex (2,3,4),true,(128473/1000000)⟩, ⟨areaIndex (3,5,9),true,(217617/1000000)⟩, ⟨areaIndex (0,3,9),true,(40877/200000)⟩,
   ⟨areaIndex (2,4,9),true,(147393/1000000)⟩, ⟨areaIndex (1,2,4),true,(115441/1000000)⟩, ⟨areaIndex (0,2,9),true,(100623/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(58111/500000)⟩, ⟨areaIndex (2,5,9),true,(322951/1000000)⟩, ⟨areaIndex (1,5,8),false,(651987/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[9, 184, 200, 190, 33],⟨areaIndex (1,5,7),true,(111127/1000000)⟩⟩, .regular ⟨.polynomial 36,[213, 11, 26, 35, 6, 191, 119],⟨areaIndex (0,7,9),true,(123439/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[184, 11, 200, 19, 21, 192, 24],⟨areaIndex (1,4,7),true,(18087/125000)⟩⟩, .regular ⟨.polynomial 16,[6, 183, 189, 193, 197, 187, 151],⟨areaIndex (3,5,7),true,(19013/125000)⟩⟩,
   .regular ⟨.polynomial 17,[225, 186, 11, 211, 218, 202, 181],⟨areaIndex (2,7,8),true,(100441/1000000)⟩⟩, .regular ⟨.polynomial 37,[226, 25, 209, 212, 13, 203, 21],⟨areaIndex (0,1,9),true,(104489/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 186, 194, 32, 23, 31, 124],⟨areaIndex (4,7,9),true,(188921/1000000)⟩⟩, .regular ⟨.polynomial 19,[216, 7, 190],⟨areaIndex (0,4,5),true,(32809/100000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 38, 188],⟨areaIndex (1,5,9),true,(80723/250000)⟩⟩, .regular ⟨.polynomial 23,[199, 4, 190],⟨areaIndex (2,5,8),true,(286441/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(32809/100000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (2,4,5),false,(871527/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(871527/1000000)⟩, ⟨areaIndex (0,2,5),true,(32809/100000)⟩, ⟨areaIndex (2,5,8),true,(286441/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(80723/250000)⟩, ⟨areaIndex (0,4,5),true,(32809/100000)⟩, ⟨areaIndex (4,7,9),true,(188921/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(104489/1000000)⟩, ⟨areaIndex (2,7,8),true,(100441/1000000)⟩, ⟨areaIndex (3,5,7),true,(19013/125000)⟩,
   ⟨areaIndex (1,4,7),true,(18087/125000)⟩, ⟨areaIndex (0,7,9),true,(123439/1000000)⟩, ⟨areaIndex (1,5,7),true,(111127/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[29],⟨areaIndex (2,3,4),false,(4684/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[188, 211, 220, 34, 227, 20, 15],⟨areaIndex (2,4,7),true,(52507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[183, 10, 15, 226, 8, 215, 5],⟨areaIndex (1,7,9),true,(119277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[183, 198, 15, 224, 20, 201, 19],⟨areaIndex (3,8,9),true,(121287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[182, 196, 14, 17, 30, 204, 202],⟨areaIndex (3,4,7),true,(144051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[183, 197, 15, 18, 30, 202, 1],⟨areaIndex (3,7,8),true,(59969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 199, 216, 17, 222, 28, 36],⟨areaIndex (2,7,9),true,(693/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 203, 209, 5, 213, 205, 23],⟨areaIndex (3,7,9),true,(123031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 204, 210, 6, 8],⟨areaIndex (4,5,7),false,(568499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 204, 11, 23, 10, 13],⟨areaIndex (0,5,8),true,(71421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 205, 12, 24, 10],⟨areaIndex (2,5,8),false,(611417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 204, 18, 213, 244, 242, 38],⟨areaIndex (0,1,7),true,(126333/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(126333/1000000)⟩, ⟨areaIndex (2,5,8),false,(611417/1000000)⟩, ⟨areaIndex (0,5,8),true,(71421/500000)⟩,
   ⟨areaIndex (4,5,7),false,(568499/1000000)⟩, ⟨areaIndex (3,7,9),true,(123031/1000000)⟩, ⟨areaIndex (2,7,9),true,(693/5000)⟩,
   ⟨areaIndex (3,7,8),true,(59969/500000)⟩, ⟨areaIndex (3,4,7),true,(144051/1000000)⟩, ⟨areaIndex (3,8,9),true,(121287/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(119277/1000000)⟩, ⟨areaIndex (2,4,7),true,(52507/250000)⟩, ⟨areaIndex (2,3,4),false,(4684/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[170, 207, 209, 211, 4, 17, 204],⟨areaIndex (7,8,9),true,(7083/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 206, 207, 208, 225, 22],⟨areaIndex (1,4,8),true,(137201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 207, 208, 209, 32, 36, 7],⟨areaIndex (2,8,9),true,(42549/250000)⟩⟩, .regular ⟨.polynomial 26,[22, 209],⟨areaIndex (2,4,5),true,(700291/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 210],⟨areaIndex (2,7,8),false,(271677/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 236, 227],⟨areaIndex (0,1,8),true,(312333/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[242, 240, 13],⟨areaIndex (0,3,4),true,(330051/1000000)⟩⟩, .regular ⟨.polynomial 28,[243, 238, 13],⟨areaIndex (0,3,8),true,(152969/500000)⟩⟩,
   .regular ⟨.polynomial 2,[241, 10, 215],⟨areaIndex (0,4,5),true,(164421/500000)⟩⟩, .regular ⟨.polynomial 3,[190, 7, 216],⟨areaIndex (1,5,8),false,(40711/62500)⟩⟩,
   .regular ⟨.polynomial 29,[224, 15, 214],⟨areaIndex (2,5,9),true,(1623/5000)⟩⟩, .regular ⟨.polynomial 30,[256, 7, 24, 42, 208],⟨areaIndex (1,2,5),true,(58419/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(58419/500000)⟩, ⟨areaIndex (2,5,9),true,(1623/5000)⟩, ⟨areaIndex (1,5,8),false,(40711/62500)⟩,
   ⟨areaIndex (0,4,5),true,(164421/500000)⟩, ⟨areaIndex (0,3,8),true,(152969/500000)⟩, ⟨areaIndex (0,3,4),true,(330051/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(312333/1000000)⟩, ⟨areaIndex (2,7,8),false,(271677/1000000)⟩, ⟨areaIndex (2,4,5),true,(700291/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(42549/250000)⟩, ⟨areaIndex (1,4,8),true,(137201/1000000)⟩, ⟨areaIndex (7,8,9),true,(7083/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[257, 42, 250, 240, 199],⟨areaIndex (0,2,9),true,(25213/250000)⟩⟩, .regular ⟨.polynomial 6,[258, 43, 251, 241, 208],⟨areaIndex (1,2,4),true,(115703/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 3, 232, 10, 156],⟨areaIndex (2,4,9),true,(18521/125000)⟩⟩, .regular ⟨.polynomial 8,[254, 225, 8, 233, 26],⟨areaIndex (0,3,9),true,(205011/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[235, 226, 234, 228, 27],⟨areaIndex (3,5,9),true,(8721/40000)⟩⟩, .regular ⟨.polynomial 31,[255, 227, 10, 2, 208],⟨areaIndex (2,3,4),true,(64447/500000)⟩⟩,
   .regular ⟨.polynomial 11,[256, 225, 251, 14, 210],⟨areaIndex (2,4,8),true,(167119/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 227, 10, 233, 31],⟨areaIndex (0,5,7),true,(140121/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 227, 11, 34, 32],⟨areaIndex (0,5,8),true,(143089/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 229, 245, 235, 33],⟨areaIndex (1,5,7),true,(111459/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[258, 11, 26, 35, 6, 236, 164],⟨areaIndex (0,7,9),true,(62149/500000)⟩⟩, .regular ⟨.polynomial 15,[229, 11, 245, 19, 21, 237, 24],⟨areaIndex (1,4,7),true,(145159/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(145159/1000000)⟩, ⟨areaIndex (0,7,9),true,(62149/500000)⟩, ⟨areaIndex (1,5,7),true,(111459/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(143089/1000000)⟩, ⟨areaIndex (0,5,7),true,(140121/1000000)⟩, ⟨areaIndex (2,4,8),true,(167119/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(64447/500000)⟩, ⟨areaIndex (3,5,9),true,(8721/40000)⟩, ⟨areaIndex (0,3,9),true,(205011/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(18521/125000)⟩, ⟨areaIndex (1,2,4),true,(115703/1000000)⟩, ⟨areaIndex (0,2,9),true,(25213/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[6, 228, 234, 238, 242, 232, 196],⟨areaIndex (3,5,7),true,(19029/125000)⟩⟩, .regular ⟨.polynomial 17,[270, 231, 11, 256, 263, 247, 226],⟨areaIndex (2,7,8),true,(10047/100000)⟩⟩,
   .regular ⟨.polynomial 37,[271, 25, 254, 257, 13, 248, 21],⟨areaIndex (0,1,9),true,(105153/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 231, 239, 32, 23, 31, 169],⟨areaIndex (4,7,9),true,(37951/200000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 7, 235],⟨areaIndex (0,4,5),true,(329089/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 38, 233],⟨areaIndex (1,5,9),true,(40467/125000)⟩⟩,
   .regular ⟨.polynomial 23,[244, 4, 235],⟨areaIndex (2,5,8),true,(28647/100000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(329089/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,4,5),false,(435553/500000)⟩⟩, .regular ⟨.polynomial 35,[29],⟨areaIndex (2,3,4),false,(299709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[233, 256, 265, 34, 272, 20, 15],⟨areaIndex (2,4,7),true,(210217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[228, 10, 15, 271, 8, 260, 5],⟨areaIndex (1,7,9),true,(59741/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(59741/500000)⟩, ⟨areaIndex (2,4,7),true,(210217/1000000)⟩, ⟨areaIndex (2,3,4),false,(299709/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(435553/500000)⟩, ⟨areaIndex (0,2,5),true,(329089/1000000)⟩, ⟨areaIndex (2,5,8),true,(28647/100000)⟩,
   ⟨areaIndex (1,5,9),true,(40467/125000)⟩, ⟨areaIndex (0,4,5),true,(329089/1000000)⟩, ⟨areaIndex (4,7,9),true,(37951/200000)⟩,
   ⟨areaIndex (0,1,9),true,(105153/1000000)⟩, ⟨areaIndex (2,7,8),true,(10047/100000)⟩, ⟨areaIndex (3,5,7),true,(19029/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[228, 243, 15, 269, 20, 246, 19],⟨areaIndex (3,8,9),true,(121411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[227, 241, 14, 17, 30, 249, 247],⟨areaIndex (3,4,7),true,(36079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[228, 242, 15, 18, 30, 247, 1],⟨areaIndex (3,7,8),true,(120023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 244, 261, 17, 267, 28, 36],⟨areaIndex (2,7,9),true,(5571/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 248, 254, 5, 258, 250, 23],⟨areaIndex (3,7,9),true,(123171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 249, 255, 6, 8],⟨areaIndex (4,5,7),false,(567889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 249, 11, 23, 10, 13],⟨areaIndex (0,5,8),true,(143357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 250, 12, 24, 10],⟨areaIndex (2,5,8),false,(610987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 249, 18, 258, 289, 287, 38],⟨areaIndex (0,1,7),true,(25277/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[215, 252, 254, 256, 4, 17, 249],⟨areaIndex (7,8,9),true,(22697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 251, 252, 253, 270, 22],⟨areaIndex (1,4,8),true,(8589/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 252, 253, 254, 32, 36, 7],⟨areaIndex (2,8,9),true,(4277/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(4277/25000)⟩, ⟨areaIndex (1,4,8),true,(8589/62500)⟩, ⟨areaIndex (7,8,9),true,(22697/200000)⟩,
   ⟨areaIndex (0,1,7),true,(25277/200000)⟩, ⟨areaIndex (2,5,8),false,(610987/1000000)⟩, ⟨areaIndex (0,5,8),true,(143357/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(567889/1000000)⟩, ⟨areaIndex (3,7,9),true,(123171/1000000)⟩, ⟨areaIndex (2,7,9),true,(5571/40000)⟩,
   ⟨areaIndex (3,7,8),true,(120023/1000000)⟩, ⟨areaIndex (3,4,7),true,(36079/250000)⟩, ⟨areaIndex (3,8,9),true,(121411/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[22, 254],⟨areaIndex (2,4,5),true,(4377/6250)⟩⟩, .regular ⟨.polynomial 26,[16, 255],⟨areaIndex (2,7,8),false,(33907/125000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 281, 272],⟨areaIndex (0,1,8),true,(62477/200000)⟩⟩, .regular ⟨.polynomial 27,[287, 285, 13],⟨areaIndex (0,3,4),true,(82579/250000)⟩⟩,
   .regular ⟨.polynomial 28,[288, 283, 13],⟨areaIndex (0,3,8),true,(306023/1000000)⟩⟩, .regular ⟨.polynomial 2,[286, 10, 260],⟨areaIndex (0,4,5),true,(329357/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[235, 7, 261],⟨areaIndex (1,5,8),false,(651153/1000000)⟩⟩, .regular ⟨.polynomial 29,[269, 15, 259],⟨areaIndex (2,5,9),true,(13011/40000)⟩⟩,
   .regular ⟨.polynomial 30,[301, 7, 24, 42, 253],⟨areaIndex (1,2,5),true,(11707/100000)⟩⟩, .regular ⟨.polynomial 6,[302, 42, 295, 285, 244],⟨areaIndex (0,2,9),true,(20189/200000)⟩⟩,
   .regular ⟨.polynomial 6,[303, 43, 296, 286, 253],⟨areaIndex (1,2,4),true,(11581/100000)⟩⟩, .regular ⟨.polynomial 7,[41, 3, 277, 10, 201],⟨areaIndex (2,4,9),true,(74241/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(74241/500000)⟩, ⟨areaIndex (1,2,4),true,(11581/100000)⟩, ⟨areaIndex (0,2,9),true,(20189/200000)⟩,
   ⟨areaIndex (1,2,5),true,(11707/100000)⟩, ⟨areaIndex (2,5,9),true,(13011/40000)⟩, ⟨areaIndex (1,5,8),false,(651153/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(329357/1000000)⟩, ⟨areaIndex (0,3,8),true,(306023/1000000)⟩, ⟨areaIndex (0,3,4),true,(82579/250000)⟩,
   ⟨areaIndex (0,1,8),true,(62477/200000)⟩, ⟨areaIndex (2,7,8),false,(33907/125000)⟩, ⟨areaIndex (2,4,5),true,(4377/6250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[299, 270, 8, 278, 26],⟨areaIndex (0,3,9),true,(10257/50000)⟩⟩, .regular ⟨.polynomial 9,[280, 271, 279, 273, 27],⟨areaIndex (3,5,9),true,(109037/500000)⟩⟩,
   .regular ⟨.polynomial 31,[300, 272, 10, 2, 253],⟨areaIndex (2,3,4),true,(129057/1000000)⟩⟩, .regular ⟨.polynomial 11,[301, 270, 296, 14, 255],⟨areaIndex (2,4,8),true,(83561/500000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 272, 10, 278, 31],⟨areaIndex (0,5,7),true,(140563/1000000)⟩⟩, .regular ⟨.polynomial 33,[33, 272, 11, 34, 32],⟨areaIndex (0,5,8),true,(28689/200000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 274, 290, 280, 33],⟨areaIndex (1,5,7),true,(111587/1000000)⟩⟩, .regular ⟨.polynomial 36,[303, 11, 26, 35, 6, 281, 209],⟨areaIndex (0,7,9),true,(31159/250000)⟩⟩,
   .regular ⟨.polynomial 15,[274, 11, 290, 19, 21, 282, 24],⟨areaIndex (1,4,7),true,(72667/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 273, 279, 283, 287, 277, 241],⟨areaIndex (3,5,7),true,(76141/500000)⟩⟩,
   .regular ⟨.polynomial 17,[315, 276, 11, 301, 308, 292, 271],⟨areaIndex (2,7,8),true,(50241/500000)⟩⟩, .regular ⟨.polynomial 37,[316, 25, 299, 302, 13, 293, 21],⟨areaIndex (0,1,9),true,(52701/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(52701/500000)⟩, ⟨areaIndex (2,7,8),true,(50241/500000)⟩, ⟨areaIndex (3,5,7),true,(76141/500000)⟩,
   ⟨areaIndex (1,4,7),true,(72667/500000)⟩, ⟨areaIndex (0,7,9),true,(31159/250000)⟩, ⟨areaIndex (1,5,7),true,(111587/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28689/200000)⟩, ⟨areaIndex (0,5,7),true,(140563/1000000)⟩, ⟨areaIndex (2,4,8),true,(83561/500000)⟩,
   ⟨areaIndex (2,3,4),true,(129057/1000000)⟩, ⟨areaIndex (3,5,9),true,(109037/500000)⟩, ⟨areaIndex (0,3,9),true,(10257/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[9, 276, 284, 32, 23, 31, 214],⟨areaIndex (4,7,9),true,(190179/1000000)⟩⟩, .regular ⟨.polynomial 19,[306, 7, 280],⟨areaIndex (0,4,5),true,(65889/200000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 38, 278],⟨areaIndex (1,5,9),true,(324069/1000000)⟩⟩, .regular ⟨.polynomial 23,[289, 4, 280],⟨areaIndex (2,5,8),true,(143241/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(65889/200000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (2,4,5),false,(870943/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[29],⟨areaIndex (2,3,4),false,(1873/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[278, 301, 310, 34, 317, 20, 15],⟨areaIndex (2,4,7),true,(52573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[273, 10, 15, 316, 8, 305, 5],⟨areaIndex (1,7,9),true,(119561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[273, 288, 15, 314, 20, 291, 19],⟨areaIndex (3,8,9),true,(15179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[272, 286, 14, 17, 30, 294, 292],⟨areaIndex (3,4,7),true,(28883/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[273, 287, 15, 18, 30, 292, 1],⟨areaIndex (3,7,8),true,(120049/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(120049/1000000)⟩, ⟨areaIndex (3,4,7),true,(28883/200000)⟩, ⟨areaIndex (3,8,9),true,(15179/125000)⟩,
   ⟨areaIndex (1,7,9),true,(119561/1000000)⟩, ⟨areaIndex (2,4,7),true,(52573/250000)⟩, ⟨areaIndex (2,3,4),false,(1873/6250)⟩,
   ⟨areaIndex (2,4,5),false,(870943/1000000)⟩, ⟨areaIndex (0,2,5),true,(65889/200000)⟩, ⟨areaIndex (2,5,8),true,(143241/500000)⟩,
   ⟨areaIndex (1,5,9),true,(324069/1000000)⟩, ⟨areaIndex (0,4,5),true,(65889/200000)⟩, ⟨areaIndex (4,7,9),true,(190179/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 289, 306, 17, 312, 28, 36],⟨areaIndex (2,7,9),true,(69777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 293, 299, 5, 303, 295, 23],⟨areaIndex (3,7,9),true,(123199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 294, 300, 6, 8],⟨areaIndex (4,5,7),false,(567651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 294, 11, 23, 10, 13],⟨areaIndex (0,5,8),true,(143543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 295, 12, 24, 10],⟨areaIndex (2,5,8),false,(610821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 294, 18, 303, 334, 332, 38],⟨areaIndex (0,1,7),true,(63201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[260, 297, 299, 301, 4, 17, 294],⟨areaIndex (7,8,9),true,(56779/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 296, 297, 298, 315, 22],⟨areaIndex (1,4,8),true,(13751/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 297, 298, 299, 32, 36, 7],⟨areaIndex (2,8,9),true,(171443/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 299],⟨areaIndex (2,4,5),true,(175083/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 300],⟨areaIndex (2,7,8),false,(271093/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 326, 317],⟨areaIndex (0,1,8),true,(156201/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(156201/500000)⟩, ⟨areaIndex (2,7,8),false,(271093/1000000)⟩, ⟨areaIndex (2,4,5),true,(175083/250000)⟩,
   ⟨areaIndex (2,8,9),true,(171443/1000000)⟩, ⟨areaIndex (1,4,8),true,(13751/100000)⟩, ⟨areaIndex (7,8,9),true,(56779/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63201/500000)⟩, ⟨areaIndex (2,5,8),false,(610821/1000000)⟩, ⟨areaIndex (0,5,8),true,(143543/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(567651/1000000)⟩, ⟨areaIndex (3,7,9),true,(123199/1000000)⟩, ⟨areaIndex (2,7,9),true,(69777/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[332, 330, 13],⟨areaIndex (0,3,4),true,(66083/200000)⟩⟩, .regular ⟨.polynomial 28,[333, 328, 13],⟨areaIndex (0,3,8),true,(306049/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[331, 10, 305],⟨areaIndex (0,4,5),true,(329543/1000000)⟩⟩, .regular ⟨.polynomial 3,[280, 7, 306],⟨areaIndex (1,5,8),false,(651067/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[314, 15, 304],⟨areaIndex (2,5,9),true,(162777/500000)⟩⟩, .regular ⟨.polynomial 30,[346, 7, 24, 42, 298],⟨areaIndex (1,2,5),true,(58579/500000)⟩⟩,
   .regular ⟨.polynomial 6,[347, 42, 340, 330, 289],⟨areaIndex (0,2,9),true,(50491/500000)⟩⟩, .regular ⟨.polynomial 6,[348, 43, 341, 331, 298],⟨areaIndex (1,2,4),true,(115853/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 3, 322, 10, 246],⟨areaIndex (2,4,9),true,(148607/1000000)⟩⟩, .regular ⟨.polynomial 8,[344, 315, 8, 323, 26],⟨areaIndex (0,3,9),true,(20519/100000)⟩⟩,
   .regular ⟨.polynomial 9,[325, 316, 324, 318, 27],⟨areaIndex (3,5,9),true,(43619/200000)⟩⟩, .regular ⟨.polynomial 31,[345, 317, 10, 2, 298],⟨areaIndex (2,3,4),true,(807/6250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(807/6250)⟩, ⟨areaIndex (3,5,9),true,(43619/200000)⟩, ⟨areaIndex (0,3,9),true,(20519/100000)⟩,
   ⟨areaIndex (2,4,9),true,(148607/1000000)⟩, ⟨areaIndex (1,2,4),true,(115853/1000000)⟩, ⟨areaIndex (0,2,9),true,(50491/500000)⟩,
   ⟨areaIndex (1,2,5),true,(58579/500000)⟩, ⟨areaIndex (2,5,9),true,(162777/500000)⟩, ⟨areaIndex (1,5,8),false,(651067/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(329543/1000000)⟩, ⟨areaIndex (0,3,8),true,(306049/1000000)⟩, ⟨areaIndex (0,3,4),true,(66083/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[346, 315, 341, 14, 300],⟨areaIndex (2,4,8),true,(167123/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 317, 10, 323, 31],⟨areaIndex (0,5,7),true,(35181/250000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 317, 11, 34, 32],⟨areaIndex (0,5,8),true,(17947/125000)⟩⟩, .regular ⟨.polynomial 12,[9, 319, 335, 325, 33],⟨areaIndex (1,5,7),true,(27909/250000)⟩⟩,
   .regular ⟨.polynomial 36,[348, 11, 26, 35, 6, 326, 254],⟨areaIndex (0,7,9),true,(7797/62500)⟩⟩, .regular ⟨.polynomial 15,[319, 11, 335, 19, 21, 327, 24],⟨areaIndex (1,4,7),true,(72701/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 318, 324, 328, 332, 322, 286],⟨areaIndex (3,5,7),true,(152301/1000000)⟩⟩, .regular ⟨.polynomial 17,[360, 321, 11, 346, 353, 337, 316],⟨areaIndex (2,7,8),true,(100487/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[361, 25, 344, 347, 13, 338, 21],⟨areaIndex (0,1,9),true,(105503/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 321, 329, 32, 23, 31, 259],⟨areaIndex (4,7,9),true,(47581/250000)⟩⟩,
   .regular ⟨.polynomial 19,[351, 7, 325],⟨areaIndex (0,4,5),true,(41197/125000)⟩⟩, .regular ⟨.polynomial 21,[7, 38, 323],⟨areaIndex (1,5,9),true,(324197/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(324197/1000000)⟩, ⟨areaIndex (0,4,5),true,(41197/125000)⟩, ⟨areaIndex (4,7,9),true,(47581/250000)⟩,
   ⟨areaIndex (0,1,9),true,(105503/1000000)⟩, ⟨areaIndex (2,7,8),true,(100487/1000000)⟩, ⟨areaIndex (3,5,7),true,(152301/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(72701/500000)⟩, ⟨areaIndex (0,7,9),true,(7797/62500)⟩, ⟨areaIndex (1,5,7),true,(27909/250000)⟩,
   ⟨areaIndex (0,5,8),true,(17947/125000)⟩, ⟨areaIndex (0,5,7),true,(35181/250000)⟩, ⟨areaIndex (2,4,8),true,(167123/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[334, 4, 325],⟨areaIndex (2,5,8),true,(286487/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(41197/125000)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,4,5),false,(5443/6250)⟩⟩, .regular ⟨.polynomial 35,[29],⟨areaIndex (2,3,4),false,(74917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[323, 346, 355, 34, 362, 20, 15],⟨areaIndex (2,4,7),true,(105161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[318, 10, 15, 361, 8, 350, 5],⟨areaIndex (1,7,9),true,(119593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[318, 333, 15, 359, 20, 336, 19],⟨areaIndex (3,8,9),true,(759/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[317, 331, 14, 17, 30, 339, 337],⟨areaIndex (3,4,7),true,(2889/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[318, 332, 15, 18, 30, 337, 1],⟨areaIndex (3,7,8),true,(120059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 334, 351, 17, 357, 28, 36],⟨areaIndex (2,7,9),true,(34917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 338, 344, 5, 348, 340, 23],⟨areaIndex (3,7,9),true,(123211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 339, 345, 6, 8],⟨areaIndex (4,5,7),false,(283779/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(283779/500000)⟩, ⟨areaIndex (3,7,9),true,(123211/1000000)⟩, ⟨areaIndex (2,7,9),true,(34917/250000)⟩,
   ⟨areaIndex (3,7,8),true,(120059/1000000)⟩, ⟨areaIndex (3,4,7),true,(2889/20000)⟩, ⟨areaIndex (3,8,9),true,(759/6250)⟩,
   ⟨areaIndex (1,7,9),true,(119593/1000000)⟩, ⟨areaIndex (2,4,7),true,(105161/500000)⟩, ⟨areaIndex (2,3,4),false,(74917/250000)⟩,
   ⟨areaIndex (2,4,5),false,(5443/6250)⟩, ⟨areaIndex (0,2,5),true,(41197/125000)⟩, ⟨areaIndex (2,5,8),true,(286487/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 339, 11, 23, 10, 13],⟨areaIndex (0,5,8),true,(143613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 340, 12, 24, 10],⟨areaIndex (2,5,8),false,(610757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 339, 18, 348, 379, 377, 38],⟨areaIndex (0,1,7),true,(15801/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[305, 342, 344, 346, 4, 17, 339],⟨areaIndex (7,8,9),true,(113583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 341, 342, 343, 360, 22],⟨areaIndex (1,4,8),true,(17193/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 342, 343, 344, 32, 36, 7],⟨areaIndex (2,8,9),true,(21449/125000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 344],⟨areaIndex (2,4,5),true,(700337/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 345],⟨areaIndex (2,7,8),false,(27103/100000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 371, 362],⟨areaIndex (0,1,8),true,(39051/125000)⟩⟩, .regular ⟨.polynomial 27,[377, 375, 13],⟨areaIndex (0,3,4),true,(6609/20000)⟩⟩,
   .regular ⟨.polynomial 28,[378, 373, 13],⟨areaIndex (0,3,8),true,(306059/1000000)⟩⟩, .regular ⟨.polynomial 2,[376, 10, 350],⟨areaIndex (0,4,5),true,(329613/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(329613/1000000)⟩, ⟨areaIndex (0,3,8),true,(306059/1000000)⟩, ⟨areaIndex (0,3,4),true,(6609/20000)⟩,
   ⟨areaIndex (0,1,8),true,(39051/125000)⟩, ⟨areaIndex (2,7,8),false,(27103/100000)⟩, ⟨areaIndex (2,4,5),true,(700337/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(21449/125000)⟩, ⟨areaIndex (1,4,8),true,(17193/125000)⟩, ⟨areaIndex (7,8,9),true,(113583/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15801/125000)⟩, ⟨areaIndex (2,5,8),false,(610757/1000000)⟩, ⟨areaIndex (0,5,8),true,(143613/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 3,[325, 7, 351],⟨areaIndex (1,5,8),false,(651033/1000000)⟩⟩, .regular ⟨.polynomial 29,[359, 15, 349],⟨areaIndex (2,5,9),true,(81417/250000)⟩⟩,
   .regular ⟨.polynomial 30,[391, 7, 24, 42, 343],⟨areaIndex (1,2,5),true,(117191/1000000)⟩⟩, .regular ⟨.polynomial 6,[392, 42, 385, 375, 334],⟨areaIndex (0,2,9),true,(100997/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[393, 43, 386, 376, 343],⟨areaIndex (1,2,4),true,(11587/100000)⟩⟩, .regular ⟨.polynomial 7,[41, 3, 367, 10, 291],⟨areaIndex (2,4,9),true,(9291/62500)⟩⟩,
   .regular ⟨.polynomial 8,[389, 360, 8, 368, 26],⟨areaIndex (0,3,9),true,(205209/1000000)⟩⟩, .regular ⟨.polynomial 9,[370, 361, 369, 363, 27],⟨areaIndex (3,5,9),true,(27263/125000)⟩⟩,
   .regular ⟨.polynomial 31,[390, 362, 10, 2, 343],⟨areaIndex (2,3,4),true,(25829/200000)⟩⟩, .regular ⟨.polynomial 11,[391, 360, 386, 14, 345],⟨areaIndex (2,4,8),true,(41781/250000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 362, 10, 368, 31],⟨areaIndex (0,5,7),true,(140783/1000000)⟩⟩, .regular ⟨.polynomial 33,[33, 362, 11, 34, 32],⟨areaIndex (0,5,8),true,(1149/8000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1149/8000)⟩, ⟨areaIndex (0,5,7),true,(140783/1000000)⟩, ⟨areaIndex (2,4,8),true,(41781/250000)⟩,
   ⟨areaIndex (2,3,4),true,(25829/200000)⟩, ⟨areaIndex (3,5,9),true,(27263/125000)⟩, ⟨areaIndex (0,3,9),true,(205209/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(9291/62500)⟩, ⟨areaIndex (1,2,4),true,(11587/100000)⟩, ⟨areaIndex (0,2,9),true,(100997/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(117191/1000000)⟩, ⟨areaIndex (2,5,9),true,(81417/250000)⟩, ⟨areaIndex (1,5,8),false,(651033/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 12,[9, 364, 380, 370, 33],⟨areaIndex (1,5,7),true,(22331/200000)⟩⟩, .regular ⟨.polynomial 36,[393, 11, 26, 35, 6, 371, 299],⟨areaIndex (0,7,9),true,(124797/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[364, 11, 380, 19, 21, 372, 24],⟨areaIndex (1,4,7),true,(36357/250000)⟩⟩, .regular ⟨.polynomial 16,[6, 363, 369, 373, 377, 367, 331],⟨areaIndex (3,5,7),true,(38077/250000)⟩⟩,
   .regular ⟨.polynomial 17,[405, 366, 11, 391, 398, 382, 361],⟨areaIndex (2,7,8),true,(100489/1000000)⟩⟩, .regular ⟨.polynomial 37,[406, 25, 389, 392, 13, 383, 21],⟨areaIndex (0,1,9),true,(105541/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 366, 374, 32, 23, 31, 304],⟨areaIndex (4,7,9),true,(11899/62500)⟩⟩, .regular ⟨.polynomial 19,[396, 7, 370],⟨areaIndex (0,4,5),true,(2637/8000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 38, 368],⟨areaIndex (1,5,9),true,(40531/125000)⟩⟩, .regular ⟨.polynomial 23,[379, 4, 370],⟨areaIndex (2,5,8),true,(286489/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(2637/8000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (2,4,5),false,(174171/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(174171/200000)⟩, ⟨areaIndex (0,2,5),true,(2637/8000)⟩, ⟨areaIndex (2,5,8),true,(286489/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(40531/125000)⟩, ⟨areaIndex (0,4,5),true,(2637/8000)⟩, ⟨areaIndex (4,7,9),true,(11899/62500)⟩,
   ⟨areaIndex (0,1,9),true,(105541/1000000)⟩, ⟨areaIndex (2,7,8),true,(100489/1000000)⟩, ⟨areaIndex (3,5,7),true,(38077/250000)⟩,
   ⟨areaIndex (1,4,7),true,(36357/250000)⟩, ⟨areaIndex (0,7,9),true,(124797/1000000)⟩, ⟨areaIndex (1,5,7),true,(22331/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[29],⟨areaIndex (2,3,4),false,(299663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[368, 391, 400, 34, 407, 20, 15],⟨areaIndex (2,4,7),true,(210333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[363, 10, 15, 406, 8, 395, 5],⟨areaIndex (1,7,9),true,(23921/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[363, 378, 15, 404, 20, 381, 19],⟨areaIndex (3,8,9),true,(30361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[362, 376, 14, 17, 30, 384, 382],⟨areaIndex (3,4,7),true,(144463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[363, 377, 15, 18, 30, 382, 1],⟨areaIndex (3,7,8),true,(60031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 379, 396, 17, 402, 28, 36],⟨areaIndex (2,7,9),true,(27943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 383, 389, 5, 393, 385, 23],⟨areaIndex (3,7,9),true,(24643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 384, 390, 6, 8],⟨areaIndex (4,5,7),false,(283761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 384, 11, 23, 10, 13],⟨areaIndex (0,5,8),true,(143639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 385, 12, 24, 10],⟨areaIndex (2,5,8),false,(610731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 384, 18, 393, 424, 422, 38],⟨areaIndex (0,1,7),true,(12641/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12641/100000)⟩, ⟨areaIndex (2,5,8),false,(610731/1000000)⟩, ⟨areaIndex (0,5,8),true,(143639/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(283761/500000)⟩, ⟨areaIndex (3,7,9),true,(24643/200000)⟩, ⟨areaIndex (2,7,9),true,(27943/200000)⟩,
   ⟨areaIndex (3,7,8),true,(60031/500000)⟩, ⟨areaIndex (3,4,7),true,(144463/1000000)⟩, ⟨areaIndex (3,8,9),true,(30361/250000)⟩,
   ⟨areaIndex (1,7,9),true,(23921/200000)⟩, ⟨areaIndex (2,4,7),true,(210333/1000000)⟩, ⟨areaIndex (2,3,4),false,(299663/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[350, 387, 389, 391, 4, 17, 384],⟨areaIndex (7,8,9),true,(56797/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 386, 387, 388, 405, 22],⟨areaIndex (1,4,8),true,(137557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 387, 388, 389, 32, 36, 7],⟨areaIndex (2,8,9),true,(42913/250000)⟩⟩, .regular ⟨.polynomial 26,[22, 389],⟨areaIndex (2,4,5),true,(700339/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 390],⟨areaIndex (2,7,8),false,(54201/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 416, 407],⟨areaIndex (0,1,8),true,(31241/100000)⟩⟩,
   .regular ⟨.polynomial 27,[422, 420, 13],⟨areaIndex (0,3,4),true,(330463/1000000)⟩⟩, .regular ⟨.polynomial 28,[423, 418, 13],⟨areaIndex (0,3,8),true,(153031/500000)⟩⟩,
   .regular ⟨.polynomial 2,[421, 10, 395],⟨areaIndex (0,4,5),true,(329639/1000000)⟩⟩, .regular ⟨.polynomial 3,[370, 7, 396],⟨areaIndex (1,5,8),false,(32551/50000)⟩⟩,
   .regular ⟨.polynomial 29,[404, 15, 394],⟨areaIndex (2,5,9),true,(65143/200000)⟩⟩, .regular ⟨.polynomial 30,[436, 7, 24, 42, 388],⟨areaIndex (1,2,5),true,(29301/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(29301/250000)⟩, ⟨areaIndex (2,5,9),true,(65143/200000)⟩, ⟨areaIndex (1,5,8),false,(32551/50000)⟩,
   ⟨areaIndex (0,4,5),true,(329639/1000000)⟩, ⟨areaIndex (0,3,8),true,(153031/500000)⟩, ⟨areaIndex (0,3,4),true,(330463/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31241/100000)⟩, ⟨areaIndex (2,7,8),false,(54201/200000)⟩, ⟨areaIndex (2,4,5),true,(700339/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(42913/250000)⟩, ⟨areaIndex (1,4,8),true,(137557/1000000)⟩, ⟨areaIndex (7,8,9),true,(56797/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 6,[437, 42, 430, 420, 379],⟨areaIndex (0,2,9),true,(101003/1000000)⟩⟩, .regular ⟨.polynomial 6,[438, 43, 431, 421, 388],⟨areaIndex (1,2,4),true,(115877/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 3, 412, 10, 336],⟨areaIndex (2,4,9),true,(37169/250000)⟩⟩, .regular ⟨.polynomial 8,[434, 405, 8, 413, 26],⟨areaIndex (0,3,9),true,(205217/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[415, 406, 414, 408, 27],⟨areaIndex (3,5,9),true,(54527/250000)⟩⟩, .regular ⟨.polynomial 31,[435, 407, 10, 2, 388],⟨areaIndex (2,3,4),true,(64577/500000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 406, 9, 412, 30],⟨areaIndex (0,5,7),true,(70403/500000)⟩⟩, .regular ⟨.polynomial 33,[32, 406, 10, 33, 31],⟨areaIndex (0,5,8),true,(143643/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 408, 424, 414, 32],⟨areaIndex (1,5,7),true,(55831/500000)⟩⟩, .regular ⟨.polynomial 36,[437, 10, 25, 34, 5, 415, 343],⟨areaIndex (0,7,9),true,(62407/500000)⟩⟩,
   .regular ⟨.polynomial 15,[408, 10, 424, 18, 20, 416, 23],⟨areaIndex (1,4,7),true,(145439/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 49, 12, 414, 421, 410, 345],⟨areaIndex (4,8,9),true,(20913/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(20913/200000)⟩, ⟨areaIndex (1,4,7),true,(145439/1000000)⟩, ⟨areaIndex (0,7,9),true,(62407/500000)⟩,
   ⟨areaIndex (1,5,7),true,(55831/500000)⟩, ⟨areaIndex (0,5,8),true,(143643/1000000)⟩, ⟨areaIndex (0,5,7),true,(70403/500000)⟩,
   ⟨areaIndex (2,3,4),true,(64577/500000)⟩, ⟨areaIndex (3,5,9),true,(54527/250000)⟩, ⟨areaIndex (0,3,9),true,(205217/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(37169/250000)⟩, ⟨areaIndex (1,2,4),true,(115877/1000000)⟩, ⟨areaIndex (0,2,9),true,(101003/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 16,[6, 408, 414, 418, 422, 412, 376],⟨areaIndex (3,5,7),true,(152311/1000000)⟩⟩, .regular ⟨.polynomial 39,[415, 39, 10, 414, 423, 412, 36],⟨areaIndex (5,8,9),true,(32783/200000)⟩⟩,
   .regular ⟨.polynomial 40,[451, 32, 436, 437, 445, 428, 21],⟨areaIndex (0,1,3),true,(18663/100000)⟩⟩, .regular ⟨.polynomial 37,[452, 26, 435, 438, 14, 429, 22],⟨areaIndex (0,1,9),true,(105557/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 412, 420, 33, 24, 32, 350],⟨areaIndex (4,7,9),true,(190407/1000000)⟩⟩, .regular ⟨.polynomial 19,[442, 9, 416],⟨areaIndex (0,4,5),true,(329643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 432, 415],⟨areaIndex (1,5,8),true,(148831/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 40, 415],⟨areaIndex (1,5,9),true,(324267/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[419, 8, 6],⟨areaIndex (4,5,9),true,(9037/25000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (0,2,5),true,(329643/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16],⟨areaIndex (2,4,5),false,(435423/500000)⟩⟩, .regular ⟨.polynomial 35,[31],⟨areaIndex (2,3,4),false,(299661/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(299661/1000000)⟩, ⟨areaIndex (2,4,5),false,(435423/500000)⟩, ⟨areaIndex (0,2,5),true,(329643/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(9037/25000)⟩, ⟨areaIndex (1,5,9),true,(324267/1000000)⟩, ⟨areaIndex (1,5,8),true,(148831/500000)⟩,
   ⟨areaIndex (0,4,5),true,(329643/1000000)⟩, ⟨areaIndex (4,7,9),true,(190407/1000000)⟩, ⟨areaIndex (0,1,9),true,(105557/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(18663/100000)⟩, ⟨areaIndex (5,8,9),true,(32783/200000)⟩, ⟨areaIndex (3,5,7),true,(152311/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[415, 438, 447, 36, 454, 22, 62],⟨areaIndex (2,4,7),true,(105169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[410, 12, 18, 453, 9, 442, 5],⟨areaIndex (1,7,9),true,(119609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[410, 425, 18, 451, 11, 445, 444],⟨areaIndex (1,3,8),true,(7353/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[411, 426, 19, 452, 23, 429, 22],⟨areaIndex (3,8,9),true,(24289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[410, 424, 18, 21, 465, 28, 448],⟨areaIndex (1,2,7),true,(6027/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[411, 425, 19, 22, 34, 433, 431],⟨areaIndex (3,4,7),true,(36117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[412, 426, 20, 23, 34, 431, 2],⟨areaIndex (3,7,8),true,(120063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[404, 430, 12, 41, 468, 420, 419],⟨areaIndex (0,2,8),false,(762279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[34, 429, 446, 23, 452, 33, 41],⟨areaIndex (2,7,9),true,(69867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 433, 439, 8, 463, 11],⟨areaIndex (0,2,7),true,(153733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[11, 434, 440, 9, 34, 450],⟨areaIndex (1,5,7),true,(111663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 435, 441, 10, 445, 437, 30],⟨areaIndex (3,7,9),true,(123217/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(123217/1000000)⟩, ⟨areaIndex (1,5,7),true,(111663/1000000)⟩, ⟨areaIndex (0,2,7),true,(153733/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(69867/500000)⟩, ⟨areaIndex (0,2,8),false,(762279/1000000)⟩, ⟨areaIndex (3,7,8),true,(120063/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36117/250000)⟩, ⟨areaIndex (1,2,7),true,(6027/62500)⟩, ⟨areaIndex (3,8,9),true,(24289/200000)⟩,
   ⟨areaIndex (1,3,8),true,(7353/40000)⟩, ⟨areaIndex (1,7,9),true,(119609/1000000)⟩, ⟨areaIndex (2,4,7),true,(105169/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 436, 442, 11, 13],⟨areaIndex (4,5,7),false,(141877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 436, 63, 75, 15, 19],⟨areaIndex (0,5,8),true,(4489/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[15, 437, 64, 76, 417, 416],⟨areaIndex (1,2,8),false,(21657/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[16, 438, 65, 77, 16],⟨areaIndex (2,5,8),false,(305361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[17, 439, 66, 78, 404, 403],⟨areaIndex (2,8,9),false,(509473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 438, 72, 447, 478, 476, 47],⟨areaIndex (0,1,7),true,(126411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[404, 441, 443, 445, 6, 25, 438],⟨areaIndex (7,8,9),true,(56799/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[6, 440, 441, 442, 459, 32],⟨areaIndex (1,4,8),true,(68781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[7, 441, 442, 443, 41, 45, 11],⟨areaIndex (2,8,9),true,(42919/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, true⟩,[8, 442, 443, 444, 405, 441],⟨areaIndex (5,8,9),false,(276119/500000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 444],⟨areaIndex (2,7,8),false,(67749/250000)⟩⟩, .regular ⟨.polynomial 26,[24, 78],⟨areaIndex (4,7,8),false,(263507/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(263507/1000000)⟩, ⟨areaIndex (2,7,8),false,(67749/250000)⟩, ⟨areaIndex (5,8,9),false,(276119/500000)⟩,
   ⟨areaIndex (2,8,9),true,(42919/250000)⟩, ⟨areaIndex (1,4,8),true,(68781/500000)⟩, ⟨areaIndex (7,8,9),true,(56799/500000)⟩,
   ⟨areaIndex (0,1,7),true,(126411/1000000)⟩, ⟨areaIndex (2,8,9),false,(509473/1000000)⟩, ⟨areaIndex (2,5,8),false,(305361/500000)⟩,
   ⟨areaIndex (1,2,8),false,(21657/31250)⟩, ⟨areaIndex (0,5,8),true,(4489/31250)⟩, ⟨areaIndex (4,5,7),false,(141877/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 1,[6, 471, 462],⟨areaIndex (0,1,8),true,(312411/1000000)⟩⟩, .regular ⟨.polynomial 27,[477, 475, 19],⟨areaIndex (0,3,4),true,(82617/250000)⟩⟩,
   .regular ⟨.polynomial 27,[436, 478, 20],⟨areaIndex (0,4,7),false,(107937/250000)⟩⟩, .regular ⟨.polynomial 28,[479, 474, 20],⟨areaIndex (0,3,8),true,(306063/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[477, 14, 451],⟨areaIndex (0,4,5),true,(20603/62500)⟩⟩, .regular ⟨.polynomial 3,[426, 9, 452],⟨areaIndex (1,5,8),false,(130203/200000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 28, 450],⟨areaIndex (1,5,9),true,(20267/62500)⟩⟩, .regular ⟨.polynomial 29,[461, 22, 451],⟨areaIndex (2,5,9),true,(162867/500000)⟩⟩,
   .regular ⟨.polynomial 30,[493, 64, 34, 54, 445],⟨areaIndex (1,2,5),true,(117209/1000000)⟩⟩, .regular ⟨.polynomial 6,[494, 54, 487, 477, 436],⟨areaIndex (0,2,9),true,(50503/500000)⟩⟩,
   .regular ⟨.polynomial 6,[495, 55, 488, 478, 445],⟨areaIndex (1,2,4),true,(2897/25000)⟩⟩, .regular ⟨.polynomial 43,[448, 393, 37, 53, 67],⟨areaIndex (0,2,3),false,(423397/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(423397/500000)⟩, ⟨areaIndex (1,2,4),true,(2897/25000)⟩, ⟨areaIndex (0,2,9),true,(50503/500000)⟩,
   ⟨areaIndex (1,2,5),true,(117209/1000000)⟩, ⟨areaIndex (2,5,9),true,(162867/500000)⟩, ⟨areaIndex (1,5,9),true,(20267/62500)⟩,
   ⟨areaIndex (1,5,8),false,(130203/200000)⟩, ⟨areaIndex (0,4,5),true,(20603/62500)⟩, ⟨areaIndex (0,3,8),true,(306063/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(107937/250000)⟩, ⟨areaIndex (0,3,4),true,(82617/250000)⟩, ⟨areaIndex (0,1,8),true,(312411/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 7,[54, 4, 470, 68, 394],⟨areaIndex (2,4,9),true,(37171/250000)⟩⟩, .regular ⟨.polynomial 8,[492, 463, 11, 471, 37],⟨areaIndex (0,3,9),true,(10261/50000)⟩⟩,
   .regular ⟨.polynomial 9,[473, 464, 472, 466, 38],⟨areaIndex (3,5,9),true,(218109/1000000)⟩⟩, .regular ⟨.polynomial 31,[493, 465, 13, 2, 446],⟨areaIndex (2,3,4),true,(64579/500000)⟩⟩,
   .regular ⟨.polynomial 32,[42, 464, 11, 470, 41],⟨areaIndex (0,5,7),true,(70407/500000)⟩⟩, .regular ⟨.polynomial 33,[43, 464, 12, 91, 42],⟨areaIndex (0,5,8),true,(2873/20000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 466, 482, 472, 43],⟨areaIndex (1,5,7),true,(22333/200000)⟩⟩, .regular ⟨.polynomial 44,[3, 0, 471, 38, 478, 56, 44],⟨areaIndex (1,3,7),true,(118231/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[484, 478, 47, 490, 13, 4, 402],⟨areaIndex (1,4,9),true,(24279/125000)⟩⟩, .regular ⟨.polynomial 46,[452, 403, 19, 13, 471, 47, 77],⟨areaIndex (0,3,9),false,(5669/8000)⟩⟩,
   .regular ⟨.polynomial 36,[498, 14, 34, 48, 8, 476, 404],⟨areaIndex (0,7,9),true,(124821/1000000)⟩⟩, .regular ⟨.polynomial 15,[469, 14, 485, 79, 27, 477, 31],⟨areaIndex (1,4,7),true,(72721/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(72721/500000)⟩, ⟨areaIndex (0,7,9),true,(124821/1000000)⟩, ⟨areaIndex (0,3,9),false,(5669/8000)⟩,
   ⟨areaIndex (1,4,9),true,(24279/125000)⟩, ⟨areaIndex (1,3,7),true,(118231/1000000)⟩, ⟨areaIndex (1,5,7),true,(22333/200000)⟩,
   ⟨areaIndex (0,5,8),true,(2873/20000)⟩, ⟨areaIndex (0,5,7),true,(70407/500000)⟩, ⟨areaIndex (2,3,4),true,(64579/500000)⟩,
   ⟨areaIndex (3,5,9),true,(218109/1000000)⟩, ⟨areaIndex (0,3,9),true,(10261/50000)⟩, ⟨areaIndex (2,4,9),true,(37171/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 38,[9, 110, 16, 475, 482, 471, 406],⟨areaIndex (4,8,9),true,(104567/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 469, 475, 479, 483, 473, 437],⟨areaIndex (3,5,7),true,(19039/125000)⟩⟩,
   .regular ⟨.polynomial 39,[476, 100, 13, 475, 484, 473, 50],⟨areaIndex (5,8,9),true,(81959/500000)⟩⟩, .regular ⟨.polynomial 40,[512, 44, 497, 498, 506, 489, 28],⟨areaIndex (0,1,3),true,(46659/250000)⟩⟩,
   .regular ⟨.polynomial 17,[513, 474, 17, 499, 506, 490, 469],⟨areaIndex (2,7,8),true,(10049/100000)⟩⟩, .regular ⟨.polynomial 37,[514, 34, 497, 500, 19, 491, 30],⟨areaIndex (0,1,9),true,(105563/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 474, 482, 45, 86, 42, 412],⟨areaIndex (4,7,9),true,(190417/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 4, 495, 34, 22, 6, 56],⟨areaIndex (1,8,9),true,(86349/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 506, 8],⟨areaIndex (0,1,4),true,(364853/1000000)⟩⟩, .regular ⟨.polynomial 48,[509, 16, 7],⟨areaIndex (0,3,5),true,(193063/500000)⟩⟩,
   .regular ⟨.polynomial 19,[507, 16, 481],⟨areaIndex (0,4,5),true,(6593/20000)⟩⟩, .regular ⟨.polynomial 49,[509, 12, 4],⟨areaIndex (0,4,9),true,(204119/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(204119/500000)⟩, ⟨areaIndex (0,4,5),true,(6593/20000)⟩, ⟨areaIndex (0,3,5),true,(193063/500000)⟩,
   ⟨areaIndex (0,1,4),true,(364853/1000000)⟩, ⟨areaIndex (1,8,9),true,(86349/500000)⟩, ⟨areaIndex (4,7,9),true,(190417/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(105563/1000000)⟩, ⟨areaIndex (2,7,8),true,(10049/100000)⟩, ⟨areaIndex (0,1,3),true,(46659/250000)⟩,
   ⟨areaIndex (5,8,9),true,(81959/500000)⟩, ⟨areaIndex (3,5,7),true,(19039/125000)⟩, ⟨areaIndex (4,8,9),true,(104567/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 50,[19, 13, 480],⟨areaIndex (0,5,9),true,(71727/200000)⟩⟩, .regular ⟨.polynomial 51,[508, 14, 42],⟨areaIndex (0,8,9),true,(331419/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 500, 483],⟨areaIndex (1,5,8),true,(59533/200000)⟩⟩, .regular ⟨.polynomial 21,[20, 61, 483],⟨areaIndex (1,5,9),true,(162137/500000)⟩⟩,
   .regular ⟨.polynomial 52,[422, 454, 32],⟨areaIndex (3,5,9),false,(63613/100000)⟩⟩, .regular ⟨.polynomial 23,[495, 12, 486],⟨areaIndex (2,5,8),true,(28649/100000)⟩⟩,
   .regular ⟨.polynomial 41,[489, 17, 15],⟨areaIndex (4,5,9),true,(72297/200000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(6593/20000)⟩⟩,
   .regular ⟨.polynomial 35,[28],⟨areaIndex (2,4,5),false,(435421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[484, 507, 516, 51, 530, 61],⟨areaIndex (0,2,7),false,(526401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[485, 508, 517, 52, 16, 475],⟨areaIndex (0,7,9),false,(533329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[486, 509, 518, 53, 530, 41],⟨areaIndex (1,5,7),false,(447587/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(447587/1000000)⟩, ⟨areaIndex (0,7,9),false,(533329/1000000)⟩, ⟨areaIndex (0,2,7),false,(526401/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(435421/500000)⟩, ⟨areaIndex (0,2,5),true,(6593/20000)⟩, ⟨areaIndex (4,5,9),true,(72297/200000)⟩,
   ⟨areaIndex (2,5,8),true,(28649/100000)⟩, ⟨areaIndex (3,5,9),false,(63613/100000)⟩, ⟨areaIndex (1,5,9),true,(162137/500000)⟩,
   ⟨areaIndex (1,5,8),true,(59533/200000)⟩, ⟨areaIndex (0,8,9),true,(331419/1000000)⟩, ⟨areaIndex (0,5,9),true,(71727/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[487, 510, 519, 54, 526, 37, 134],⟨areaIndex (2,4,7),true,(10517/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[488, 511, 520, 55, 5, 40, 57],⟨areaIndex (2,5,7),false,(73489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, true⟩,[487, 1, 524, 64, 529, 484],⟨areaIndex (0,3,7),false,(101013/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[484, 25, 34, 527, 21, 516, 11],⟨areaIndex (1,7,9),true,(119611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[484, 499, 34, 525, 531, 36, 511],⟨areaIndex (2,3,8),true,(94319/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[485, 500, 35, 526, 39, 503, 38],⟨areaIndex (3,8,9),true,(60723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[484, 498, 31, 37, 539, 45, 522],⟨areaIndex (1,2,7),true,(96433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[485, 499, 32, 38, 53, 507, 505],⟨areaIndex (3,4,7),true,(14447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[486, 500, 33, 39, 52, 505, 2],⟨areaIndex (3,7,8),true,(1876/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[478, 504, 18, 61, 542, 494, 493],⟨areaIndex (0,2,8),false,(381139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[52, 503, 520, 39, 528, 517, 5],⟨areaIndex (2,3,7),true,(78329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[53, 504, 521, 40, 527, 51, 62],⟨areaIndex (2,7,9),true,(139741/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(139741/1000000)⟩, ⟨areaIndex (2,3,7),true,(78329/500000)⟩, ⟨areaIndex (0,2,8),false,(381139/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1876/15625)⟩, ⟨areaIndex (3,4,7),true,(14447/100000)⟩, ⟨areaIndex (1,2,7),true,(96433/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(60723/500000)⟩, ⟨areaIndex (2,3,8),true,(94319/500000)⟩, ⟨areaIndex (1,7,9),true,(119611/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(101013/250000)⟩, ⟨areaIndex (2,5,7),false,(73489/200000)⟩, ⟨areaIndex (2,4,7),true,(10517/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,8,9, false⟩,[442, 34, 514, 1, 67, 6, 62],⟨areaIndex (7,8,9),false,(114077/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[16, 509, 515, 12, 539, 17],⟨areaIndex (0,2,7),true,(19217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[17, 510, 516, 13, 18, 27],⟨areaIndex (0,5,7),true,(140817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, true⟩,[18, 511, 517, 14, 490, 489],⟨areaIndex (1,2,7),false,(263653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, true⟩,[19, 512, 518, 15, 534, 488, 487],⟨areaIndex (1,3,7),false,(303141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[20, 513, 519, 16, 54, 486],⟨areaIndex (1,4,7),false,(233933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[21, 514, 520, 17, 90, 448],⟨areaIndex (2,3,7),false,(445011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[22, 515, 521, 18, 22],⟨areaIndex (2,4,7),false,(249421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[23, 516, 522, 19, 480, 479],⟨areaIndex (2,7,9),false,(223857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[24, 517, 523, 20, 93, 479],⟨areaIndex (3,4,7),false,(213039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[25, 518, 524, 21, 452, 522],⟨areaIndex (3,5,7),false,(22003/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, false⟩,[26, 519, 525, 22, 485, 480, 30],⟨areaIndex (3,7,9),false,(468903/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(468903/1000000)⟩, ⟨areaIndex (3,5,7),false,(22003/50000)⟩, ⟨areaIndex (3,4,7),false,(213039/500000)⟩,
   ⟨areaIndex (2,7,9),false,(223857/500000)⟩, ⟨areaIndex (2,4,7),false,(249421/500000)⟩, ⟨areaIndex (2,3,7),false,(445011/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(233933/500000)⟩, ⟨areaIndex (1,3,7),false,(303141/500000)⟩, ⟨areaIndex (1,2,7),false,(263653/500000)⟩,
   ⟨areaIndex (0,5,7),true,(140817/1000000)⟩, ⟨areaIndex (0,2,7),true,(19217/125000)⟩, ⟨areaIndex (7,8,9),false,(114077/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[27, 520, 526, 23, 530, 522, 57],⟨areaIndex (3,7,9),true,(61609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[28, 521, 527, 24, 28],⟨areaIndex (4,5,7),false,(283751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[29, 522, 528, 25, 486, 482],⟨areaIndex (4,7,9),false,(290793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[30, 523, 529, 26, 486, 32],⟨areaIndex (5,7,9),false,(108389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[31, 523, 34, 162, 555, 510, 509],⟨areaIndex (0,3,8),false,(68143/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, true⟩,[32, 524, 35, 163, 555, 509],⟨areaIndex (0,4,8),false,(181837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[33, 525, 36, 164, 34, 43],⟨areaIndex (0,5,8),true,(35913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,3, true⟩,[34, 526, 37, 165, 549, 503, 502],⟨areaIndex (1,3,8),false,(380469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[35, 527, 38, 166, 69, 501],⟨areaIndex (1,4,8),false,(242517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[36, 528, 39, 167, 105, 463],⟨areaIndex (2,3,8),false,(50539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[37, 529, 40, 168, 37],⟨areaIndex (2,4,8),false,(61419/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[38, 530, 41, 169, 38],⟨areaIndex (2,5,8),false,(305359/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(305359/500000)⟩, ⟨areaIndex (2,4,8),false,(61419/125000)⟩, ⟨areaIndex (2,3,8),false,(50539/100000)⟩,
   ⟨areaIndex (1,4,8),false,(242517/500000)⟩, ⟨areaIndex (1,3,8),false,(380469/500000)⟩, ⟨areaIndex (0,5,8),true,(35913/250000)⟩,
   ⟨areaIndex (0,4,8),false,(181837/500000)⟩, ⟨areaIndex (0,3,8),false,(68143/100000)⟩, ⟨areaIndex (5,7,9),false,(108389/250000)⟩,
   ⟨areaIndex (4,7,9),false,(290793/500000)⟩, ⟨areaIndex (4,5,7),false,(283751/500000)⟩, ⟨areaIndex (3,7,9),true,(61609/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[39, 531, 42, 170, 496, 495],⟨areaIndex (2,8,9),false,(509471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[40, 532, 43, 171, 109, 495],⟨areaIndex (3,4,8),false,(357119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, false⟩,[41, 533, 44, 172, 545, 496],⟨areaIndex (3,5,8),false,(358841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, false⟩,[42, 534, 45, 173, 501, 496, 46],⟨areaIndex (3,8,9),false,(58609/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[43, 535, 46, 174, 500, 496],⟨areaIndex (4,8,9),false,(63621/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[499, 536, 538, 540, 568, 567, 45],⟨areaIndex (0,2,8),true,(194319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, true⟩,[500, 537, 539, 541, 566, 87, 471],⟨areaIndex (0,7,8),false,(388921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[501, 538, 540, 542, 18, 60, 535],⟨areaIndex (7,8,9),true,(71/625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[18, 537, 538, 539, 81, 83, 37],⟨areaIndex (1,2,8),true,(6439/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[19, 538, 539, 540, 557, 69],⟨areaIndex (1,4,8),true,(34391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[20, 539, 540, 541, 81, 86, 34],⟨areaIndex (2,8,9),true,(85843/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, false⟩,[21, 540, 541, 542, 25, 24],⟨areaIndex (3,7,8),false,(182827/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(182827/500000)⟩, ⟨areaIndex (2,8,9),true,(85843/500000)⟩, ⟨areaIndex (1,4,8),true,(34391/250000)⟩,
   ⟨areaIndex (1,2,8),true,(6439/62500)⟩, ⟨areaIndex (7,8,9),true,(71/625)⟩, ⟨areaIndex (0,7,8),false,(388921/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(194319/500000)⟩, ⟨areaIndex (4,8,9),false,(63621/125000)⟩, ⟨areaIndex (3,8,9),false,(58609/125000)⟩,
   ⟨areaIndex (3,5,8),false,(358841/1000000)⟩, ⟨areaIndex (3,4,8),false,(357119/1000000)⟩, ⟨areaIndex (2,8,9),false,(509471/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[22, 541, 542, 543, 22],⟨areaIndex (4,5,8),false,(190751/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[23, 542, 543, 544, 23],⟨areaIndex (5,7,8),false,(190751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, true⟩,[24, 543, 544, 545, 506, 542],⟨areaIndex (5,8,9),false,(110447/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(110447/200000)⟩, ⟨areaIndex (5,7,8),false,(190751/500000)⟩, ⟨areaIndex (4,5,8),false,(190751/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(46659/250000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(364853/1000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(126411/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(451757/1000000)⟩, ⟨areaIndex (0,1,8),true,(312411/1000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(105563/1000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,2,3),false,(423397/500000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(6593/20000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(19217/125000)⟩,
   ⟨areaIndex (0,2,7),false,(526401/1000000)⟩, ⟨areaIndex (0,2,8),true,(194319/500000)⟩, ⟨areaIndex (0,2,8),false,(381139/500000)⟩,
   ⟨areaIndex (0,2,9),true,(50503/500000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(82617/250000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,3,5),true,(193063/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(101013/250000)⟩, ⟨areaIndex (0,3,8),true,(306063/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(68143/100000)⟩, ⟨areaIndex (0,3,9),true,(10261/50000)⟩, ⟨areaIndex (0,3,9),false,(5669/8000)⟩,
   ⟨areaIndex (0,4,5),true,(6593/20000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(107937/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(181837/500000)⟩,
   ⟨areaIndex (0,4,9),true,(204119/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(140817/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(493569/1000000)⟩, ⟨areaIndex (0,5,8),true,(35913/250000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(71727/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(388921/1000000)⟩, ⟨areaIndex (0,7,9),true,(124821/1000000)⟩, ⟨areaIndex (0,7,9),false,(533329/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(331419/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(2897/25000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(117209/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(96433/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(263653/500000)⟩, ⟨areaIndex (1,2,8),true,(6439/62500)⟩, ⟨areaIndex (1,2,8),false,(21657/31250)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(118231/1000000)⟩, ⟨areaIndex (1,3,7),false,(303141/500000)⟩, ⟨areaIndex (1,3,8),true,(7353/40000)⟩,
   ⟨areaIndex (1,3,8),false,(380469/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(72721/500000)⟩,
   ⟨areaIndex (1,4,7),false,(233933/500000)⟩, ⟨areaIndex (1,4,8),true,(34391/250000)⟩, ⟨areaIndex (1,4,8),false,(242517/500000)⟩,
   ⟨areaIndex (1,4,9),true,(24279/125000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(22333/200000)⟩,
   ⟨areaIndex (1,5,7),false,(447587/1000000)⟩, ⟨areaIndex (1,5,8),true,(59533/200000)⟩, ⟨areaIndex (1,5,8),false,(130203/200000)⟩,
   ⟨areaIndex (1,5,9),true,(162137/500000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(281727/1000000)⟩, ⟨areaIndex (1,7,9),true,(119611/1000000)⟩, ⟨areaIndex (1,7,9),false,(300920283973/500000000000)⟩,
   ⟨areaIndex (1,8,9),true,(86349/500000)⟩, ⟨areaIndex (1,8,9),false,(394865376041/500000000000)⟩, ⟨areaIndex (2,3,4),true,(64579/500000)⟩,
   ⟨areaIndex (2,3,4),false,(299661/1000000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(78329/500000)⟩, ⟨areaIndex (2,3,7),false,(445011/1000000)⟩, ⟨areaIndex (2,3,8),true,(94319/500000)⟩,
   ⟨areaIndex (2,3,8),false,(50539/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(700339/1000000)⟩, ⟨areaIndex (2,4,5),false,(435421/500000)⟩, ⟨areaIndex (2,4,7),true,(10517/50000)⟩,
   ⟨areaIndex (2,4,7),false,(249421/500000)⟩, ⟨areaIndex (2,4,8),true,(41781/250000)⟩, ⟨areaIndex (2,4,8),false,(61419/125000)⟩,
   ⟨areaIndex (2,4,9),true,(37171/250000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(73489/200000)⟩, ⟨areaIndex (2,5,8),true,(28649/100000)⟩, ⟨areaIndex (2,5,8),false,(305359/500000)⟩,
   ⟨areaIndex (2,5,9),true,(162867/500000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(10049/100000)⟩,
   ⟨areaIndex (2,7,8),false,(67749/250000)⟩, ⟨areaIndex (2,7,9),true,(139741/1000000)⟩, ⟨areaIndex (2,7,9),false,(223857/500000)⟩,
   ⟨areaIndex (2,8,9),true,(85843/500000)⟩, ⟨areaIndex (2,8,9),false,(509471/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (3,4,7),true,(14447/100000)⟩, ⟨areaIndex (3,4,7),false,(213039/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(357119/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(19039/125000)⟩, ⟨areaIndex (3,5,7),false,(22003/50000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(358841/1000000)⟩, ⟨areaIndex (3,5,9),true,(218109/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(63613/100000)⟩, ⟨areaIndex (3,7,8),true,(1876/15625)⟩, ⟨areaIndex (3,7,8),false,(182827/500000)⟩,
   ⟨areaIndex (3,7,9),true,(61609/500000)⟩, ⟨areaIndex (3,7,9),false,(468903/1000000)⟩, ⟨areaIndex (3,8,9),true,(60723/500000)⟩,
   ⟨areaIndex (3,8,9),false,(58609/125000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,7),false,(283751/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(190751/500000)⟩, ⟨areaIndex (4,5,9),true,(72297/200000)⟩,
   ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(263507/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(190417/1000000)⟩, ⟨areaIndex (4,7,9),false,(290793/500000)⟩, ⟨areaIndex (4,8,9),true,(104567/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(63621/125000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(190751/500000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(108389/250000)⟩, ⟨areaIndex (5,8,9),true,(81959/500000)⟩,
   ⟨areaIndex (5,8,9),false,(110447/200000)⟩, ⟨areaIndex (7,8,9),true,(71/625)⟩, ⟨areaIndex (7,8,9),false,(114077/250000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmpStage0
