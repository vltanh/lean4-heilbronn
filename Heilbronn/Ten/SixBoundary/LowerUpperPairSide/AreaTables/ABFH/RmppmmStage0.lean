module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmmStage0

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,4,5),false,(72027/125000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,8,9),false,(394865376041/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩,
   ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩,
   ⟨areaIndex (0,2,8),false,(15385637873/20000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (175426260319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 2 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 1 4 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 8 2 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 0 1 2 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation25 : Relation := .fan (0,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,8) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 0 4 7 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,1,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .six 0 4 1 2 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 3 7 0 2 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 8 0 1 2 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,3,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 8 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 9 0 2 4 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 3 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,1,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 0 1 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,4,7)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,3,5,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 8 2 4 5 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 5 0 3 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 8 2 4 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 4 7 0 1 2 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,1,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,1,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,2,4,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,5,7)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,7,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,2,5,7)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,5,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def terms74 : SignedPoly := [((-1),[(3,7,9),(2,3,9)]), ((-1023/1000),[(3,7,9)]), ((1023/1000),[(2,3,7)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   clause74_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 66, 38],⟨areaIndex (0,5,8),false,(589909/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 56, 39],⟨areaIndex (1,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 49, 40],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[79, 49, 73, 62, 19],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 3,[80, 50, 74, 63, 27],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 4,[80, 43, 71, 61, 26],⟨areaIndex (1,4,8),true,(116623/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[76, 44, 72, 54, 27],⟨areaIndex (2,4,8),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 6,[55, 48, 53, 50, 14],⟨areaIndex (4,5,9),true,(59143/200000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 47, 64, 53, 12],⟨areaIndex (1,5,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 8,[81, 47, 75, 64, 7],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 75, 53, 79, 58, 78, 16],⟨areaIndex (0,4,7),true,(21701/200000)⟩⟩, .regular ⟨.polynomial 10,[81, 64, 4, 84, 77, 71, 35],⟨areaIndex (1,4,7),true,(57627/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(57627/500000)⟩, ⟨areaIndex (0,4,7),true,(21701/200000)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(25661/250000)⟩, ⟨areaIndex (4,5,9),true,(59143/200000)⟩, ⟨areaIndex (2,4,8),true,(41591/250000)⟩,
   ⟨areaIndex (1,4,8),true,(116623/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(509577/1000000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 3, 55, 72, 62, 0, 16],⟨areaIndex (1,3,7),true,(1541/15625)⟩⟩, .regular ⟨.polynomial 12,[69, 62, 5, 75, 67, 64, 19],⟨areaIndex (1,4,9),true,(120601/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 75, 67, 62, 8, 59, 11],⟨areaIndex (1,4,7),true,(7551/62500)⟩⟩, .regular ⟨.polynomial 14,[56, 59, 61, 55, 64, 53, 22],⟨areaIndex (5,8,9),true,(141323/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[92, 53, 11, 80, 86, 69, 47],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩, .regular ⟨.polynomial 16,[83, 7, 55],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 71, 53],⟨areaIndex (1,5,8),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 18,[23, 12, 57],⟨areaIndex (2,5,8),false,(622213/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 3, 55],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩, .regular ⟨.polynomial 20,[59, 57, 5],⟨areaIndex (4,5,9),true,(327323/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 22,[66],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (4,5,9),true,(327323/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (2,5,8),false,(622213/1000000)⟩, ⟨areaIndex (1,5,8),true,(72161/250000)⟩,
   ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (5,8,9),true,(141323/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(7551/62500)⟩, ⟨areaIndex (1,4,9),true,(120601/1000000)⟩, ⟨areaIndex (1,3,7),true,(1541/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[56, 11, 92, 97, 6, 80, 67],⟨areaIndex (4,5,7),true,(323823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[57, 12, 93, 98, 15, 6, 65],⟨areaIndex (5,7,8),true,(57327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[57, 11, 15, 99, 97, 88, 77],⟨areaIndex (2,3,7),true,(13021/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[56, 80, 91, 100, 97, 22, 20],⟨areaIndex (2,4,7),true,(101061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[55, 1, 96, 97, 94, 21, 70],⟨areaIndex (4,7,8),true,(50293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[55, 1, 18, 98, 96, 78, 70],⟨areaIndex (3,7,9),true,(33911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[51, 68, 20, 96, 104, 41],⟨areaIndex (1,5,8),false,(6591/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[52, 69, 21, 97, 102, 82, 81],⟨areaIndex (2,3,8),true,(45119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 6, 85, 23, 94, 82, 0],⟨areaIndex (2,3,7),true,(153297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[2, 7, 86, 24, 91, 76, 75],⟨areaIndex (3,4,7),true,(64193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[3, 8, 87, 25, 20, 12, 70],⟨areaIndex (4,7,9),true,(8179/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[39, 10, 80, 7, 105, 12],⟨areaIndex (0,2,7),true,(27841/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(27841/200000)⟩, ⟨areaIndex (4,7,9),true,(8179/62500)⟩, ⟨areaIndex (3,4,7),true,(64193/500000)⟩,
   ⟨areaIndex (2,3,7),true,(153297/1000000)⟩, ⟨areaIndex (2,3,8),true,(45119/250000)⟩, ⟨areaIndex (1,5,8),false,(6591/10000)⟩,
   ⟨areaIndex (3,7,9),true,(33911/250000)⟩, ⟨areaIndex (4,7,8),true,(50293/500000)⟩, ⟨areaIndex (2,4,7),true,(101061/500000)⟩,
   ⟨areaIndex (2,3,7),true,(13021/100000)⟩, ⟨areaIndex (5,7,8),true,(57327/500000)⟩, ⟨areaIndex (4,5,7),true,(323823/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[40, 11, 81, 8, 97, 92],⟨areaIndex (1,5,7),true,(26843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[41, 12, 82, 9, 41],⟨areaIndex (4,5,7),false,(117291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[42, 76, 17, 31, 15, 20],⟨areaIndex (0,5,8),true,(61813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[19, 13, 22, 84, 115, 113, 111],⟨areaIndex (0,1,7),true,(151/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 14, 11, 78, 96, 25],⟨areaIndex (1,4,8),true,(13819/100000)⟩⟩, .regular ⟨.polynomial 23,[94, 12],⟨areaIndex (1,4,5),true,(175109/250000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 13],⟨areaIndex (2,4,5),true,(353537/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 111, 10],⟨areaIndex (0,2,3),true,(192751/500000)⟩⟩,
   .regular ⟨.polynomial 26,[112, 107, 14],⟨areaIndex (0,3,9),true,(80411/250000)⟩⟩, .regular ⟨.polynomial 0,[111, 6, 83],⟨areaIndex (0,4,5),true,(154813/500000)⟩⟩,
   .regular ⟨.polynomial 1,[57, 5, 84],⟨areaIndex (1,5,8),false,(650387/1000000)⟩⟩, .regular ⟨.polynomial 27,[92, 30, 21],⟨areaIndex (2,5,8),true,(76823/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(76823/250000)⟩, ⟨areaIndex (1,5,8),false,(650387/1000000)⟩, ⟨areaIndex (0,4,5),true,(154813/500000)⟩,
   ⟨areaIndex (0,3,9),true,(80411/250000)⟩, ⟨areaIndex (0,2,3),true,(192751/500000)⟩, ⟨areaIndex (2,4,5),true,(353537/500000)⟩,
   ⟨areaIndex (1,4,5),true,(175109/250000)⟩, ⟨areaIndex (1,4,8),true,(13819/100000)⟩, ⟨areaIndex (0,1,7),true,(151/1250)⟩,
   ⟨areaIndex (0,5,8),true,(61813/500000)⟩, ⟨areaIndex (4,5,7),false,(117291/200000)⟩, ⟨areaIndex (1,5,7),true,(26843/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[6, 101, 7, 11, 1],⟨areaIndex (1,4,7),true,(12297/100000)⟩⟩, .regular ⟨.polynomial 29,[125, 6, 26, 44, 75],⟨areaIndex (1,2,5),true,(54963/500000)⟩⟩,
   .regular ⟨.polynomial 30,[76, 26, 27, 101, 7],⟨areaIndex (0,2,3),false,(850733/1000000)⟩⟩, .regular ⟨.polynomial 31,[28, 97, 47, 8, 77],⟨areaIndex (2,5,9),true,(13253/125000)⟩⟩,
   .regular ⟨.polynomial 32,[114, 9, 2, 103, 28],⟨areaIndex (1,2,4),true,(54629/500000)⟩⟩, .regular ⟨.polynomial 33,[104, 1, 102, 10, 29],⟨areaIndex (2,4,9),true,(108617/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[124, 97, 8, 105, 58],⟨areaIndex (0,3,4),true,(65307/250000)⟩⟩, .regular ⟨.polynomial 5,[125, 93, 121, 12, 76],⟨areaIndex (2,4,8),true,(41983/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 27, 7, 94, 18],⟨areaIndex (1,4,8),true,(34909/250000)⟩⟩, .regular ⟨.polynomial 36,[34, 95, 11, 9, 61],⟨areaIndex (0,5,8),true,(138291/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 33, 16, 103, 62],⟨areaIndex (1,5,7),true,(114269/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 108, 37, 121, 113, 110, 35],⟨areaIndex (1,4,9),true,(161381/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(161381/1000000)⟩, ⟨areaIndex (1,5,7),true,(114269/1000000)⟩, ⟨areaIndex (0,5,8),true,(138291/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(34909/250000)⟩, ⟨areaIndex (2,4,8),true,(41983/250000)⟩, ⟨areaIndex (0,3,4),true,(65307/250000)⟩,
   ⟨areaIndex (2,4,9),true,(108617/1000000)⟩, ⟨areaIndex (1,2,4),true,(54629/500000)⟩, ⟨areaIndex (2,5,9),true,(13253/125000)⟩,
   ⟨areaIndex (0,2,3),false,(850733/1000000)⟩, ⟨areaIndex (1,2,5),true,(54963/500000)⟩, ⟨areaIndex (1,4,7),true,(12297/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[5, 105, 26, 37, 128, 17, 36],⟨areaIndex (0,4,7),true,(176153/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 13, 32, 38, 127, 106, 65],⟨areaIndex (0,7,8),true,(52027/500000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 12, 115, 19, 5, 107, 42],⟨areaIndex (1,4,7),true,(5773/40000)⟩⟩, .regular ⟨.polynomial 14,[104, 15, 9, 103, 112, 101, 70],⟨areaIndex (5,8,9),true,(38667/250000)⟩⟩,
   .regular ⟨.polynomial 15,[140, 35, 11, 2, 134, 117, 95],⟨areaIndex (2,7,8),true,(51021/500000)⟩⟩, .regular ⟨.polynomial 39,[25, 4, 2],⟨areaIndex (0,1,4),true,(220639/500000)⟩⟩,
   .regular ⟨.polynomial 16,[132, 8, 104],⟨areaIndex (0,4,5),true,(324291/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 130, 32],⟨areaIndex (0,4,9),true,(400017/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[79, 11, 106],⟨areaIndex (1,5,8),false,(648941/1000000)⟩⟩, .regular ⟨.polynomial 18,[73, 13, 107],⟨areaIndex (2,5,8),false,(124129/200000)⟩⟩,
   .regular ⟨.polynomial 19,[115, 5, 44],⟨areaIndex (2,5,8),true,(4839/15625)⟩⟩, .regular ⟨.polynomial 20,[109, 107, 7],⟨areaIndex (4,5,9),true,(85167/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(85167/250000)⟩, ⟨areaIndex (2,5,8),true,(4839/15625)⟩, ⟨areaIndex (2,5,8),false,(124129/200000)⟩,
   ⟨areaIndex (1,5,8),false,(648941/1000000)⟩, ⟨areaIndex (0,4,9),true,(400017/1000000)⟩, ⟨areaIndex (0,4,5),true,(324291/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(220639/500000)⟩, ⟨areaIndex (2,7,8),true,(51021/500000)⟩, ⟨areaIndex (5,8,9),true,(38667/250000)⟩,
   ⟨areaIndex (1,4,7),true,(5773/40000)⟩, ⟨areaIndex (0,7,8),true,(52027/500000)⟩, ⟨areaIndex (0,4,7),true,(176153/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(324291/1000000)⟩⟩, .regular ⟨.polynomial 42,[30],⟨areaIndex (2,3,4),false,(146463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[103, 127, 12, 34, 144, 21, 18],⟨areaIndex (2,4,7),true,(5141/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[104, 128, 13, 35, 7, 15, 111],⟨areaIndex (4,7,9),true,(148927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[25, 43, 144, 40, 9, 33, 119],⟨areaIndex (4,5,7),true,(333957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[26, 44, 145, 41, 143, 21, 119],⟨areaIndex (4,7,8),true,(101191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 45, 146, 42, 20, 7, 118],⟨areaIndex (5,7,8),true,(124849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[105, 4, 18, 43, 34, 128, 120],⟨areaIndex (3,7,9),true,(73167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[101, 118, 22, 146, 36, 131, 130],⟨areaIndex (2,3,8),true,(37407/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[101, 5, 144, 20, 157, 28, 140],⟨areaIndex (1,2,7),true,(94717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 3, 135, 23, 144, 132, 1],⟨areaIndex (2,3,7),true,(78481/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[14, 4, 136, 24, 141, 126, 125],⟨areaIndex (3,4,7),true,(64883/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(64883/500000)⟩, ⟨areaIndex (2,3,7),true,(78481/500000)⟩, ⟨areaIndex (1,2,7),true,(94717/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(37407/200000)⟩, ⟨areaIndex (3,7,9),true,(73167/500000)⟩, ⟨areaIndex (5,7,8),true,(124849/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101191/1000000)⟩, ⟨areaIndex (4,5,7),true,(333957/1000000)⟩, ⟨areaIndex (4,7,9),true,(148927/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(5141/25000)⟩, ⟨areaIndex (2,3,4),false,(146463/500000)⟩, ⟨areaIndex (0,2,5),true,(324291/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[88, 7, 129, 9, 160, 18, 158],⟨areaIndex (0,1,7),true,(6487/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[89, 8, 130, 10, 155, 12],⟨areaIndex (0,2,7),true,(148857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[90, 9, 131, 11, 13, 19],⟨areaIndex (0,5,7),true,(157057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[91, 10, 132, 12, 91],⟨areaIndex (4,5,7),false,(582937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[92, 126, 17, 32, 15, 21],⟨areaIndex (0,5,8),true,(148133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[91, 127, 129, 131, 157, 28, 2],⟨areaIndex (0,7,8),true,(116759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 12, 128, 37, 40, 8],⟨areaIndex (1,2,8),true,(100471/1000000)⟩⟩, .regular ⟨.polynomial 23,[144, 13],⟨areaIndex (1,4,5),true,(701041/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 14],⟨areaIndex (2,4,5),true,(710083/1000000)⟩⟩, .regular ⟨.polynomial 24,[97, 15],⟨areaIndex (2,7,8),false,(4274/15625)⟩⟩,
   .regular ⟨.polynomial 25,[8, 162, 11],⟨areaIndex (0,2,3),true,(398819/1000000)⟩⟩, .regular ⟨.polynomial 26,[163, 158, 15],⟨areaIndex (0,3,9),true,(166167/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(166167/500000)⟩, ⟨areaIndex (0,2,3),true,(398819/1000000)⟩, ⟨areaIndex (2,7,8),false,(4274/15625)⟩,
   ⟨areaIndex (2,4,5),true,(710083/1000000)⟩, ⟨areaIndex (1,4,5),true,(701041/1000000)⟩, ⟨areaIndex (1,2,8),true,(100471/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(116759/1000000)⟩, ⟨areaIndex (0,5,8),true,(148133/1000000)⟩, ⟨areaIndex (4,5,7),false,(582937/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(157057/1000000)⟩, ⟨areaIndex (0,2,7),true,(148857/1000000)⟩, ⟨areaIndex (0,1,7),true,(6487/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[162, 7, 134],⟨areaIndex (0,4,5),true,(334133/1000000)⟩⟩, .regular ⟨.polynomial 27,[142, 32, 18],⟨areaIndex (2,5,8),true,(319891/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[174, 5, 25, 45, 124],⟨areaIndex (1,2,5),true,(115099/1000000)⟩⟩, .regular ⟨.polynomial 3,[175, 45, 169, 158, 115],⟨areaIndex (0,2,9),true,(24051/250000)⟩⟩,
   .regular ⟨.polynomial 30,[126, 76, 27, 151, 7],⟨areaIndex (0,2,3),false,(105131/125000)⟩⟩, .regular ⟨.polynomial 31,[28, 47, 1, 8, 127],⟨areaIndex (2,5,9),true,(29361/250000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 9, 3, 153, 78],⟨areaIndex (1,2,4),true,(3453/31250)⟩⟩, .regular ⟨.polynomial 33,[154, 1, 152, 10, 79],⟨areaIndex (2,4,9),true,(110881/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 147, 7, 155, 108],⟨areaIndex (0,3,4),true,(6613/25000)⟩⟩, .regular ⟨.polynomial 5,[175, 143, 171, 12, 126],⟨areaIndex (2,4,8),true,(42073/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 28, 43, 144, 18],⟨areaIndex (1,4,8),true,(144717/1000000)⟩⟩, .regular ⟨.polynomial 36,[34, 145, 10, 9, 111],⟨areaIndex (0,5,8),true,(77727/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(77727/500000)⟩, ⟨areaIndex (1,4,8),true,(144717/1000000)⟩, ⟨areaIndex (2,4,8),true,(42073/250000)⟩,
   ⟨areaIndex (0,3,4),true,(6613/25000)⟩, ⟨areaIndex (2,4,9),true,(110881/1000000)⟩, ⟨areaIndex (1,2,4),true,(3453/31250)⟩,
   ⟨areaIndex (2,5,9),true,(29361/250000)⟩, ⟨areaIndex (0,2,3),false,(105131/125000)⟩, ⟨areaIndex (0,2,9),true,(24051/250000)⟩,
   ⟨areaIndex (1,2,5),true,(115099/1000000)⟩, ⟨areaIndex (2,5,8),true,(319891/1000000)⟩, ⟨areaIndex (0,4,5),true,(334133/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[9, 31, 16, 153, 112],⟨areaIndex (1,5,7),true,(29389/250000)⟩⟩, .regular ⟨.polynomial 43,[27, 175, 162, 179, 18, 48, 140],⟨areaIndex (2,7,8),true,(27241/250000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 159, 38, 172, 164, 161, 86],⟨areaIndex (1,4,9),true,(8159/50000)⟩⟩, .regular ⟨.polynomial 37,[6, 156, 27, 38, 179, 18, 87],⟨areaIndex (0,4,7),true,(184077/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 13, 165, 19, 5, 157, 42],⟨areaIndex (1,4,7),true,(36713/250000)⟩⟩, .regular ⟨.polynomial 44,[20, 181, 16, 30, 40, 29, 139],⟨areaIndex (3,5,7),true,(91067/500000)⟩⟩,
   .regular ⟨.polynomial 14,[155, 16, 10, 154, 163, 152, 40],⟨areaIndex (5,8,9),true,(16629/100000)⟩⟩, .regular ⟨.polynomial 45,[191, 149, 174, 25, 15, 168, 21],⟨areaIndex (0,1,9),true,(13003/125000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 4, 3],⟨areaIndex (0,1,4),true,(460669/1000000)⟩⟩, .regular ⟨.polynomial 16,[183, 9, 155],⟨areaIndex (0,4,5),true,(170727/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 181, 42],⟨areaIndex (0,4,9),true,(106501/250000)⟩⟩, .regular ⟨.polynomial 41,[130, 12, 157],⟨areaIndex (1,5,8),false,(32193/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(32193/50000)⟩, ⟨areaIndex (0,4,9),true,(106501/250000)⟩, ⟨areaIndex (0,4,5),true,(170727/500000)⟩,
   ⟨areaIndex (0,1,4),true,(460669/1000000)⟩, ⟨areaIndex (0,1,9),true,(13003/125000)⟩, ⟨areaIndex (5,8,9),true,(16629/100000)⟩,
   ⟨areaIndex (3,5,7),true,(91067/500000)⟩, ⟨areaIndex (1,4,7),true,(36713/250000)⟩, ⟨areaIndex (0,4,7),true,(184077/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(8159/50000)⟩, ⟨areaIndex (2,7,8),true,(27241/250000)⟩, ⟨areaIndex (1,5,7),true,(29389/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[37, 165, 6],⟨areaIndex (2,3,5),true,(13503/31250)⟩⟩, .regular ⟨.polynomial 18,[125, 15, 159],⟨areaIndex (2,5,8),false,(124057/200000)⟩⟩,
   .regular ⟨.polynomial 19,[167, 12, 43],⟨areaIndex (2,5,8),true,(326813/1000000)⟩⟩, .regular ⟨.polynomial 20,[161, 159, 8],⟨areaIndex (4,5,9),true,(35229/100000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(170727/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,4,5),false,(17747/31250)⟩⟩,
   .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(289917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[156, 180, 37, 42, 197, 24, 21],⟨areaIndex (2,4,7),true,(103671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[157, 181, 38, 43, 9, 17, 164],⟨areaIndex (4,7,9),true,(19301/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[28, 46, 197, 43, 11, 36, 172],⟨areaIndex (4,5,7),true,(338323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[29, 47, 198, 44, 196, 24, 172],⟨areaIndex (4,7,8),true,(4053/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[30, 48, 199, 45, 23, 8, 171],⟨areaIndex (5,7,8),true,(130509/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(130509/1000000)⟩, ⟨areaIndex (4,7,8),true,(4053/40000)⟩, ⟨areaIndex (4,5,7),true,(338323/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(19301/125000)⟩, ⟨areaIndex (2,4,7),true,(103671/500000)⟩, ⟨areaIndex (2,3,4),false,(289917/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(17747/31250)⟩, ⟨areaIndex (0,2,5),true,(170727/500000)⟩, ⟨areaIndex (4,5,9),true,(35229/100000)⟩,
   ⟨areaIndex (2,5,8),true,(326813/1000000)⟩, ⟨areaIndex (2,5,8),false,(124057/200000)⟩, ⟨areaIndex (2,3,5),true,(13503/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[158, 4, 20, 46, 36, 181, 173],⟨areaIndex (3,7,9),true,(14929/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[154, 171, 25, 199, 38, 184, 12],⟨areaIndex (2,3,8),true,(189627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[155, 172, 26, 200, 202, 50, 20],⟨areaIndex (3,7,8),true,(111049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[156, 173, 27, 201, 16, 11],⟨areaIndex (4,8,9),true,(18657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[156, 7, 199, 24, 212, 33, 195],⟨areaIndex (1,2,7),true,(1482/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 5, 190, 28, 199, 16, 3],⟨areaIndex (2,3,7),true,(159621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[18, 6, 191, 29, 35, 45, 32],⟨areaIndex (2,4,7),true,(207653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[143, 9, 184, 0, 215, 22, 213],⟨areaIndex (0,1,7),true,(65893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[144, 10, 185, 1, 210, 15],⟨areaIndex (0,2,7),true,(3841/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[145, 11, 186, 2, 145],⟨areaIndex (4,5,7),false,(145231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[146, 180, 19, 36, 17, 24],⟨areaIndex (0,5,8),true,(81301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[21, 11, 33, 188, 194, 186, 185],⟨areaIndex (3,4,7),true,(131023/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(131023/1000000)⟩, ⟨areaIndex (0,5,8),true,(81301/500000)⟩, ⟨areaIndex (4,5,7),false,(145231/250000)⟩,
   ⟨areaIndex (0,2,7),true,(3841/25000)⟩, ⟨areaIndex (0,1,7),true,(65893/500000)⟩, ⟨areaIndex (2,4,7),true,(207653/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(159621/1000000)⟩, ⟨areaIndex (1,2,7),true,(1482/15625)⟩, ⟨areaIndex (4,8,9),true,(18657/200000)⟩,
   ⟨areaIndex (3,7,8),true,(111049/1000000)⟩, ⟨areaIndex (2,3,8),true,(189627/1000000)⟩, ⟨areaIndex (3,7,9),true,(14929/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 182, 184, 186, 49, 214, 19],⟨areaIndex (0,2,8),true,(408581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 13, 14, 183, 42, 46, 8],⟨areaIndex (1,2,8),true,(20379/200000)⟩⟩,
   .regular ⟨.polynomial 23,[199, 15],⟨areaIndex (1,4,5),true,(28047/40000)⟩⟩, .regular ⟨.polynomial 24,[37, 16],⟨areaIndex (2,4,5),true,(717139/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[152, 17],⟨areaIndex (2,7,8),false,(136701/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 217, 11],⟨areaIndex (0,2,3),true,(406261/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[218, 213, 17],⟨areaIndex (0,3,9),true,(33529/100000)⟩⟩, .regular ⟨.polynomial 0,[217, 8, 189],⟨areaIndex (0,4,5),true,(174301/500000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 215, 23],⟨areaIndex (0,4,9),true,(86297/200000)⟩⟩, .regular ⟨.polynomial 48,[15, 198, 39],⟨areaIndex (2,3,5),true,(86951/200000)⟩⟩,
   .regular ⟨.polynomial 27,[199, 44, 22],⟨areaIndex (2,5,8),true,(332473/1000000)⟩⟩, .regular ⟨.polynomial 49,[193, 19, 40],⟨areaIndex (4,5,9),true,(14103/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(14103/40000)⟩, ⟨areaIndex (2,5,8),true,(332473/1000000)⟩, ⟨areaIndex (2,3,5),true,(86951/200000)⟩,
   ⟨areaIndex (0,4,9),true,(86297/200000)⟩, ⟨areaIndex (0,4,5),true,(174301/500000)⟩, ⟨areaIndex (0,3,9),true,(33529/100000)⟩,
   ⟨areaIndex (0,2,3),true,(406261/1000000)⟩, ⟨areaIndex (2,7,8),false,(136701/500000)⟩, ⟨areaIndex (2,4,5),true,(717139/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(28047/40000)⟩, ⟨areaIndex (1,2,8),true,(20379/200000)⟩, ⟨areaIndex (0,2,8),true,(408581/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[232, 8, 31, 53, 182],⟨areaIndex (1,2,5),true,(2369/20000)⟩⟩, .regular ⟨.polynomial 3,[233, 53, 227, 216, 173],⟨areaIndex (0,2,9),true,(3859/40000)⟩⟩,
   .regular ⟨.polynomial 30,[184, 134, 33, 209, 10],⟨areaIndex (0,2,3),false,(829939/1000000)⟩⟩, .regular ⟨.polynomial 31,[34, 55, 1, 11, 185],⟨areaIndex (2,5,9),true,(60713/500000)⟩⟩,
   .regular ⟨.polynomial 32,[222, 12, 3, 211, 136],⟨areaIndex (1,2,4),true,(111957/1000000)⟩⟩, .regular ⟨.polynomial 33,[212, 1, 210, 13, 137],⟨areaIndex (2,4,9),true,(22489/200000)⟩⟩,
   .regular ⟨.polynomial 34,[232, 205, 10, 213, 166],⟨areaIndex (0,3,4),true,(266463/1000000)⟩⟩, .regular ⟨.polynomial 5,[233, 201, 229, 15, 184],⟨areaIndex (2,4,8),true,(84569/500000)⟩⟩,
   .regular ⟨.polynomial 50,[230, 8, 11, 202, 185],⟨areaIndex (4,8,9),true,(93977/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 34, 52, 203, 23],⟨areaIndex (1,4,8),true,(9113/62500)⟩⟩,
   .regular ⟨.polynomial 36,[41, 204, 14, 11, 170],⟨areaIndex (0,5,8),true,(16749/100000)⟩⟩, .regular ⟨.polynomial 7,[10, 37, 20, 212, 171],⟨areaIndex (1,5,7),true,(59713/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(59713/500000)⟩, ⟨areaIndex (0,5,8),true,(16749/100000)⟩, ⟨areaIndex (1,4,8),true,(9113/62500)⟩,
   ⟨areaIndex (4,8,9),true,(93977/1000000)⟩, ⟨areaIndex (2,4,8),true,(84569/500000)⟩, ⟨areaIndex (0,3,4),true,(266463/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(22489/200000)⟩, ⟨areaIndex (1,2,4),true,(111957/1000000)⟩, ⟨areaIndex (2,5,9),true,(60713/500000)⟩,
   ⟨areaIndex (0,2,3),false,(829939/1000000)⟩, ⟨areaIndex (0,2,9),true,(3859/40000)⟩, ⟨areaIndex (1,2,5),true,(2369/20000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[31, 234, 221, 238, 22, 56, 199],⟨areaIndex (2,7,8),true,(22049/200000)⟩⟩, .regular ⟨.polynomial 51,[220, 2, 212, 24, 15, 235, 173],⟨areaIndex (0,3,8),true,(197669/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 54, 18, 229, 45, 59, 196],⟨areaIndex (1,5,9),true,(92299/500000)⟩⟩, .regular ⟨.polynomial 12,[24, 220, 15, 233, 0, 222, 147],⟨areaIndex (1,4,9),true,(1039/6250)⟩⟩,
   .regular ⟨.polynomial 37,[9, 217, 28, 47, 240, 24, 148],⟨areaIndex (0,4,7),true,(94461/500000)⟩⟩, .regular ⟨.polynomial 53,[241, 18, 38, 48, 3, 218, 149],⟨areaIndex (0,7,8),true,(30243/250000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 17, 227, 26, 8, 219, 52],⟨areaIndex (1,4,7),true,(148731/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 243, 23, 37, 50, 31, 201],⟨areaIndex (3,5,7),true,(189519/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[217, 21, 14, 216, 225, 214, 49],⟨areaIndex (5,8,9),true,(86277/500000)⟩⟩, .regular ⟨.polynomial 45,[253, 211, 236, 3, 19, 230, 28],⟨areaIndex (0,1,9),true,(105601/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 5, 3],⟨areaIndex (0,1,4),true,(469439/1000000)⟩⟩, .regular ⟨.polynomial 16,[245, 12, 217],⟨areaIndex (0,4,5),true,(35349/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(35349/100000)⟩, ⟨areaIndex (0,1,4),true,(469439/1000000)⟩, ⟨areaIndex (0,1,9),true,(105601/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(86277/500000)⟩, ⟨areaIndex (3,5,7),true,(189519/1000000)⟩, ⟨areaIndex (1,4,7),true,(148731/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(30243/250000)⟩, ⟨areaIndex (0,4,7),true,(94461/500000)⟩, ⟨areaIndex (1,4,9),true,(1039/6250)⟩,
   ⟨areaIndex (1,5,9),true,(92299/500000)⟩, ⟨areaIndex (0,3,8),true,(197669/1000000)⟩, ⟨areaIndex (2,7,8),true,(22049/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[7, 243, 51],⟨areaIndex (0,4,9),true,(43633/100000)⟩⟩, .regular ⟨.polynomial 41,[192, 15, 219],⟨areaIndex (1,5,8),false,(642769/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[44, 227, 6],⟨areaIndex (2,3,5),true,(22107/50000)⟩⟩, .regular ⟨.polynomial 18,[187, 19, 221],⟨areaIndex (2,5,8),false,(619439/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[229, 15, 52],⟨areaIndex (2,5,8),true,(166877/500000)⟩⟩, .regular ⟨.polynomial 20,[223, 20, 8],⟨areaIndex (4,5,9),true,(359531/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(35349/100000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,4,5),false,(27893/50000)⟩⟩,
   .regular ⟨.polynomial 42,[40],⟨areaIndex (2,3,4),false,(282861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[218, 242, 15, 49, 259, 28, 25],⟨areaIndex (2,4,7),true,(26081/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[219, 243, 16, 50, 9, 18, 25],⟨areaIndex (4,7,9),true,(157607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[32, 53, 259, 50, 11, 43, 234],⟨areaIndex (4,5,7),true,(171211/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(171211/500000)⟩, ⟨areaIndex (4,7,9),true,(157607/1000000)⟩, ⟨areaIndex (2,4,7),true,(26081/125000)⟩,
   ⟨areaIndex (2,3,4),false,(282861/1000000)⟩, ⟨areaIndex (3,4,5),false,(27893/50000)⟩, ⟨areaIndex (0,2,5),true,(35349/100000)⟩,
   ⟨areaIndex (4,5,9),true,(359531/1000000)⟩, ⟨areaIndex (2,5,8),true,(166877/500000)⟩, ⟨areaIndex (2,5,8),false,(619439/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(22107/50000)⟩, ⟨areaIndex (1,5,8),false,(642769/1000000)⟩, ⟨areaIndex (0,4,9),true,(43633/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[33, 54, 260, 51, 258, 28, 234],⟨areaIndex (4,7,8),true,(101531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 55, 261, 52, 26, 8, 233],⟨areaIndex (5,7,8),true,(4197/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[220, 4, 21, 53, 43, 243, 235],⟨areaIndex (3,7,9),true,(18793/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[216, 233, 28, 261, 45, 246, 12],⟨areaIndex (2,3,8),true,(191723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 234, 29, 262, 264, 52, 20],⟨areaIndex (3,7,8),true,(14097/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[218, 235, 30, 263, 16, 11],⟨areaIndex (4,8,9),true,(95391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[218, 7, 261, 25, 274, 37, 257],⟨areaIndex (1,2,7),true,(95003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[210, 7, 31, 24, 210],⟨areaIndex (1,5,7),false,(48803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 6, 253, 32, 262, 17, 4],⟨areaIndex (2,3,7),true,(80929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[19, 7, 254, 33, 40, 53, 37],⟨areaIndex (2,4,7),true,(105071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[206, 10, 247, 0, 278, 23, 276],⟨areaIndex (0,1,7),true,(132711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[207, 11, 248, 1, 273, 16],⟨areaIndex (0,2,7),true,(157473/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(157473/1000000)⟩, ⟨areaIndex (0,1,7),true,(132711/1000000)⟩, ⟨areaIndex (2,4,7),true,(105071/500000)⟩,
   ⟨areaIndex (2,3,7),true,(80929/500000)⟩, ⟨areaIndex (1,5,7),false,(48803/125000)⟩, ⟨areaIndex (1,2,7),true,(95003/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(95391/1000000)⟩, ⟨areaIndex (3,7,8),true,(14097/125000)⟩, ⟨areaIndex (2,3,8),true,(191723/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(18793/125000)⟩, ⟨areaIndex (5,7,8),true,(4197/31250)⟩, ⟨areaIndex (4,7,8),true,(101531/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[208, 12, 249, 2, 208],⟨areaIndex (2,4,7),false,(89231/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[209, 13, 250, 3, 209],⟨areaIndex (4,5,7),false,(115687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[210, 244, 21, 42, 19, 26],⟨areaIndex (0,5,8),true,(171117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[23, 13, 38, 252, 258, 250, 249],⟨areaIndex (3,4,7),true,(26323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[20, 246, 248, 250, 58, 278, 21],⟨areaIndex (0,2,8),true,(419053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 15, 16, 247, 48, 52, 10],⟨areaIndex (1,2,8),true,(20611/200000)⟩⟩,
   .regular ⟨.polynomial 23,[263, 17],⟨areaIndex (1,4,5),true,(701381/1000000)⟩⟩, .regular ⟨.polynomial 24,[42, 18],⟨areaIndex (2,4,5),true,(359313/500000)⟩⟩,
   .regular ⟨.polynomial 24,[216, 19],⟨areaIndex (2,7,8),false,(68299/250000)⟩⟩, .regular ⟨.polynomial 54,[10, 40, 38],⟨areaIndex (0,1,4),true,(117591/250000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 282, 13],⟨areaIndex (0,2,3),true,(412331/1000000)⟩⟩, .regular ⟨.polynomial 26,[283, 278, 20],⟨areaIndex (0,3,9),true,(42043/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(42043/125000)⟩, ⟨areaIndex (0,2,3),true,(412331/1000000)⟩, ⟨areaIndex (0,1,4),true,(117591/250000)⟩,
   ⟨areaIndex (2,7,8),false,(68299/250000)⟩, ⟨areaIndex (2,4,5),true,(359313/500000)⟩, ⟨areaIndex (1,4,5),true,(701381/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(20611/200000)⟩, ⟨areaIndex (0,2,8),true,(419053/1000000)⟩, ⟨areaIndex (3,4,7),true,(26323/200000)⟩,
   ⟨areaIndex (0,5,8),true,(171117/1000000)⟩, ⟨areaIndex (4,5,7),false,(115687/200000)⟩, ⟨areaIndex (2,4,7),false,(89231/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[282, 9, 254],⟨areaIndex (0,4,5),true,(357117/1000000)⟩⟩, .regular ⟨.polynomial 47,[44, 280, 26],⟨areaIndex (0,4,9),true,(439529/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 263, 42],⟨areaIndex (2,3,5),true,(444377/1000000)⟩⟩, .regular ⟨.polynomial 27,[264, 50, 25],⟨areaIndex (2,5,8),true,(337549/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[258, 22, 43],⟨areaIndex (4,5,9),true,(72189/200000)⟩⟩, .regular ⟨.polynomial 29,[297, 9, 34, 60, 247],⟨areaIndex (1,2,5),true,(120701/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[298, 60, 292, 281, 238],⟨areaIndex (0,2,9),true,(96663/1000000)⟩⟩, .regular ⟨.polynomial 30,[249, 199, 36, 274, 11],⟨areaIndex (0,2,3),false,(413119/500000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 62, 1, 12, 250],⟨areaIndex (2,5,9),true,(123883/1000000)⟩⟩, .regular ⟨.polynomial 32,[287, 13, 3, 276, 201],⟨areaIndex (1,2,4),true,(56259/500000)⟩⟩,
   .regular ⟨.polynomial 33,[277, 1, 275, 14, 202],⟨areaIndex (2,4,9),true,(113041/1000000)⟩⟩, .regular ⟨.polynomial 34,[297, 270, 10, 278, 231],⟨areaIndex (0,3,4),true,(267607/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(267607/1000000)⟩, ⟨areaIndex (2,4,9),true,(113041/1000000)⟩, ⟨areaIndex (1,2,4),true,(56259/500000)⟩,
   ⟨areaIndex (2,5,9),true,(123883/1000000)⟩, ⟨areaIndex (0,2,3),false,(413119/500000)⟩, ⟨areaIndex (0,2,9),true,(96663/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(120701/1000000)⟩, ⟨areaIndex (4,5,9),true,(72189/200000)⟩, ⟨areaIndex (2,5,8),true,(337549/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(444377/1000000)⟩, ⟨areaIndex (0,4,9),true,(439529/1000000)⟩, ⟨areaIndex (0,4,5),true,(357117/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 5,[298, 266, 294, 16, 249],⟨areaIndex (2,4,8),true,(42329/250000)⟩⟩, .regular ⟨.polynomial 50,[295, 8, 11, 267, 250],⟨areaIndex (4,8,9),true,(11993/125000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 37, 55, 268, 24],⟨areaIndex (1,4,8),true,(9189/62500)⟩⟩, .regular ⟨.polynomial 36,[44, 269, 14, 11, 235],⟨areaIndex (0,5,8),true,(174027/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 40, 21, 277, 236],⟨areaIndex (1,5,7),true,(120873/1000000)⟩⟩, .regular ⟨.polynomial 55,[33, 28, 58, 278, 41],⟨areaIndex (1,2,7),false,(93661/200000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 300, 287, 304, 24, 61, 265],⟨areaIndex (2,7,8),true,(22223/200000)⟩⟩, .regular ⟨.polynomial 51,[286, 3, 278, 26, 16, 301, 239],⟨areaIndex (0,3,8),true,(50719/250000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 58, 19, 295, 49, 64, 262],⟨areaIndex (1,5,9),true,(47603/250000)⟩⟩, .regular ⟨.polynomial 12,[26, 286, 16, 299, 0, 288, 213],⟨areaIndex (1,4,9),true,(168301/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 283, 63, 51, 65, 16, 242],⟨areaIndex (0,1,7),true,(135123/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 284, 31, 52, 307, 27, 215],⟨areaIndex (0,4,7),true,(191739/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(191739/1000000)⟩, ⟨areaIndex (0,1,7),true,(135123/1000000)⟩, ⟨areaIndex (1,4,9),true,(168301/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(47603/250000)⟩, ⟨areaIndex (0,3,8),true,(50719/250000)⟩, ⟨areaIndex (2,7,8),true,(22223/200000)⟩,
   ⟨areaIndex (1,2,7),false,(93661/200000)⟩, ⟨areaIndex (1,5,7),true,(120873/1000000)⟩, ⟨areaIndex (0,5,8),true,(174027/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(9189/62500)⟩, ⟨areaIndex (4,8,9),true,(11993/125000)⟩, ⟨areaIndex (2,4,8),true,(42329/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[308, 20, 43, 53, 4, 285, 216],⟨areaIndex (0,7,8),true,(124999/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 19, 294, 29, 10, 286, 57],⟨areaIndex (1,4,7),true,(37437/250000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 310, 25, 41, 55, 34, 268],⟨areaIndex (3,5,7),true,(3883/20000)⟩⟩, .regular ⟨.polynomial 14,[284, 23, 16, 283, 292, 281, 54],⟨areaIndex (5,8,9),true,(178723/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[320, 278, 303, 3, 21, 297, 31],⟨areaIndex (0,1,9),true,(21423/200000)⟩⟩, .regular ⟨.polynomial 39,[6, 5, 3],⟨areaIndex (0,1,4),true,(47661/100000)⟩⟩,
   .regular ⟨.polynomial 16,[312, 14, 284],⟨areaIndex (0,4,5),true,(360027/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 310, 56],⟨areaIndex (0,4,9),true,(221173/500000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 6, 43],⟨areaIndex (1,2,4),false,(95589/125000)⟩⟩, .regular ⟨.polynomial 41,[260, 18, 287],⟨areaIndex (1,5,8),false,(641553/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[49, 295, 7],⟨areaIndex (2,3,5),true,(28063/62500)⟩⟩, .regular ⟨.polynomial 18,[255, 22, 289],⟨areaIndex (2,5,8),false,(619261/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(619261/1000000)⟩, ⟨areaIndex (2,3,5),true,(28063/62500)⟩, ⟨areaIndex (1,5,8),false,(641553/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(95589/125000)⟩, ⟨areaIndex (0,4,9),true,(221173/500000)⟩, ⟨areaIndex (0,4,5),true,(360027/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(47661/100000)⟩, ⟨areaIndex (0,1,9),true,(21423/200000)⟩, ⟨areaIndex (5,8,9),true,(178723/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(3883/20000)⟩, ⟨areaIndex (1,4,7),true,(37437/250000)⟩, ⟨areaIndex (0,7,8),true,(124999/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[297, 17, 58],⟨areaIndex (2,5,8),true,(338419/1000000)⟩⟩, .regular ⟨.polynomial 20,[291, 23, 9],⟨areaIndex (4,5,9),true,(367667/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(360027/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,4,5),false,(34437/62500)⟩⟩,
   .regular ⟨.polynomial 42,[44],⟨areaIndex (2,3,4),false,(140687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[286, 310, 16, 18, 9, 19, 27],⟨areaIndex (4,7,9),true,(160639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 57, 326, 54, 11, 46, 301],⟨areaIndex (4,5,7),true,(86089/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 58, 327, 55, 325, 30, 301],⟨areaIndex (4,7,8),true,(10159/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 59, 328, 56, 28, 7, 300],⟨areaIndex (5,7,8),true,(8531/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[287, 59, 21, 57, 45, 310, 302],⟨areaIndex (3,7,9),true,(75503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[283, 300, 30, 328, 47, 313, 11],⟨areaIndex (2,3,8),true,(96637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[284, 301, 31, 329, 331, 55, 20],⟨areaIndex (3,7,8),true,(14223/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14223/125000)⟩, ⟨areaIndex (2,3,8),true,(96637/500000)⟩, ⟨areaIndex (3,7,9),true,(75503/500000)⟩,
   ⟨areaIndex (5,7,8),true,(8531/62500)⟩, ⟨areaIndex (4,7,8),true,(10159/100000)⟩, ⟨areaIndex (4,5,7),true,(86089/250000)⟩,
   ⟨areaIndex (4,7,9),true,(160639/1000000)⟩, ⟨areaIndex (2,3,4),false,(140687/500000)⟩, ⟨areaIndex (3,4,5),false,(34437/62500)⟩,
   ⟨areaIndex (0,2,5),true,(360027/1000000)⟩, ⟨areaIndex (4,5,9),true,(367667/1000000)⟩, ⟨areaIndex (2,5,8),true,(338419/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[285, 302, 32, 330, 16, 10],⟨areaIndex (4,8,9),true,(97087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[285, 7, 328, 25, 341, 39, 324],⟨areaIndex (1,2,7),true,(47531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[277, 7, 33, 24, 277],⟨areaIndex (1,5,7),false,(387473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 6, 320, 34, 329, 16, 4],⟨areaIndex (2,3,7),true,(163499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[18, 7, 321, 35, 42, 56, 39],⟨areaIndex (2,4,7),true,(211081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[273, 10, 314, 0, 339, 14],⟨areaIndex (0,2,7),true,(31883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[274, 11, 315, 1, 274],⟨areaIndex (2,4,7),false,(444221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[275, 12, 316, 2, 275],⟨areaIndex (4,5,7),false,(72187/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[276, 310, 19, 43, 17, 25],⟨areaIndex (0,5,8),true,(176187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[21, 12, 38, 318, 324, 316, 315],⟨areaIndex (3,4,7),true,(131977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 312, 314, 316, 59, 344, 19],⟨areaIndex (0,2,8),true,(17009/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 14, 15, 313, 49, 53, 9],⟨areaIndex (1,2,8),true,(51849/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(51849/500000)⟩, ⟨areaIndex (0,2,8),true,(17009/40000)⟩, ⟨areaIndex (3,4,7),true,(131977/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(176187/1000000)⟩, ⟨areaIndex (4,5,7),false,(72187/125000)⟩, ⟨areaIndex (2,4,7),false,(444221/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(31883/200000)⟩, ⟨areaIndex (2,4,7),true,(211081/1000000)⟩, ⟨areaIndex (2,3,7),true,(163499/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(387473/1000000)⟩, ⟨areaIndex (1,2,7),true,(47531/500000)⟩, ⟨areaIndex (4,8,9),true,(97087/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[329, 16],⟨areaIndex (1,4,5),true,(2192/3125)⟩⟩, .regular ⟨.polynomial 24,[42, 17],⟨areaIndex (2,4,5),true,(143911/200000)⟩⟩,
   .regular ⟨.polynomial 24,[282, 18],⟨areaIndex (2,7,8),false,(273137/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 347, 11],⟨areaIndex (0,2,3),true,(207957/500000)⟩⟩,
   .regular ⟨.polynomial 26,[348, 343, 18],⟨areaIndex (0,3,9),true,(168503/500000)⟩⟩, .regular ⟨.polynomial 0,[347, 8, 319],⟨areaIndex (0,4,5),true,(362187/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 345, 24],⟨areaIndex (0,4,9),true,(222689/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 328, 40],⟨areaIndex (2,3,5),true,(450649/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[329, 49, 23],⟨areaIndex (2,5,8),true,(340611/1000000)⟩⟩, .regular ⟨.polynomial 49,[323, 20, 41],⟨areaIndex (4,5,9),true,(36881/100000)⟩⟩,
   .regular ⟨.polynomial 29,[362, 8, 31, 60, 312],⟨areaIndex (1,2,5),true,(121859/1000000)⟩⟩, .regular ⟨.polynomial 3,[363, 60, 357, 346, 38],⟨areaIndex (0,2,9),true,(98147/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(98147/1000000)⟩, ⟨areaIndex (1,2,5),true,(121859/1000000)⟩, ⟨areaIndex (4,5,9),true,(36881/100000)⟩,
   ⟨areaIndex (2,5,8),true,(340611/1000000)⟩, ⟨areaIndex (2,3,5),true,(450649/1000000)⟩, ⟨areaIndex (0,4,9),true,(222689/500000)⟩,
   ⟨areaIndex (0,4,5),true,(362187/1000000)⟩, ⟨areaIndex (0,3,9),true,(168503/500000)⟩, ⟨areaIndex (0,2,3),true,(207957/500000)⟩,
   ⟨areaIndex (2,7,8),false,(273137/1000000)⟩, ⟨areaIndex (2,4,5),true,(143911/200000)⟩, ⟨areaIndex (1,4,5),true,(2192/3125)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[314, 264, 33, 339, 10],⟨areaIndex (0,2,3),false,(164819/200000)⟩⟩, .regular ⟨.polynomial 31,[34, 62, 1, 11, 315],⟨areaIndex (2,5,9),true,(126273/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[352, 12, 3, 341, 266],⟨areaIndex (1,2,4),true,(28207/250000)⟩⟩, .regular ⟨.polynomial 33,[342, 1, 340, 13, 267],⟨areaIndex (2,4,9),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[362, 335, 10, 343, 296],⟨areaIndex (0,3,4),true,(4192/15625)⟩⟩, .regular ⟨.polynomial 5,[363, 331, 359, 15, 314],⟨areaIndex (2,4,8),true,(169427/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[360, 8, 11, 332, 315],⟨areaIndex (4,8,9),true,(24397/250000)⟩⟩, .regular ⟨.polynomial 35,[18, 35, 53, 333, 23],⟨areaIndex (1,4,8),true,(36877/250000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 334, 14, 11, 300],⟨areaIndex (0,5,8),true,(44479/250000)⟩⟩, .regular ⟨.polynomial 7,[10, 38, 20, 342, 301],⟨areaIndex (1,5,7),true,(30399/250000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 27, 56, 343, 39],⟨areaIndex (1,2,7),false,(2297/5000)⟩⟩, .regular ⟨.polynomial 43,[33, 365, 352, 369, 23, 59, 330],⟨areaIndex (2,7,8),true,(111617/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(111617/1000000)⟩, ⟨areaIndex (1,2,7),false,(2297/5000)⟩, ⟨areaIndex (1,5,7),true,(30399/250000)⟩,
   ⟨areaIndex (0,5,8),true,(44479/250000)⟩, ⟨areaIndex (1,4,8),true,(36877/250000)⟩, ⟨areaIndex (4,8,9),true,(24397/250000)⟩,
   ⟨areaIndex (2,4,8),true,(169427/1000000)⟩, ⟨areaIndex (0,3,4),true,(4192/15625)⟩, ⟨areaIndex (2,4,9),true,(113553/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(28207/250000)⟩, ⟨areaIndex (2,5,9),true,(126273/1000000)⟩, ⟨areaIndex (0,2,3),false,(164819/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 51,[351, 3, 343, 25, 16, 366, 304],⟨areaIndex (0,3,8),true,(103007/500000)⟩⟩, .regular ⟨.polynomial 52,[23, 56, 19, 360, 46, 63, 327],⟨areaIndex (1,5,9),true,(194369/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[25, 351, 16, 364, 0, 353, 278],⟨areaIndex (1,4,9),true,(169973/1000000)⟩⟩, .regular ⟨.polynomial 56,[57, 348, 61, 48, 63, 16, 307],⟨areaIndex (0,1,7),true,(68969/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 349, 30, 49, 372, 26, 280],⟨areaIndex (0,4,7),true,(193321/1000000)⟩⟩, .regular ⟨.polynomial 53,[373, 20, 41, 50, 4, 350, 281],⟨areaIndex (0,7,8),true,(5093/40000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 19, 359, 28, 10, 351, 54],⟨areaIndex (1,4,7),true,(30041/200000)⟩⟩, .regular ⟨.polynomial 44,[29, 375, 25, 39, 52, 33, 333],⟨areaIndex (3,5,7),true,(196977/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[349, 23, 16, 348, 357, 346, 51],⟨areaIndex (5,8,9),true,(180849/1000000)⟩⟩, .regular ⟨.polynomial 45,[385, 343, 368, 3, 21, 362, 30],⟨areaIndex (0,1,9),true,(27109/250000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 5, 3],⟨areaIndex (0,1,4),true,(60183/125000)⟩⟩, .regular ⟨.polynomial 16,[377, 14, 349],⟨areaIndex (0,4,5),true,(90979/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(90979/250000)⟩, ⟨areaIndex (0,1,4),true,(60183/125000)⟩, ⟨areaIndex (0,1,9),true,(27109/250000)⟩,
   ⟨areaIndex (5,8,9),true,(180849/1000000)⟩, ⟨areaIndex (3,5,7),true,(196977/1000000)⟩, ⟨areaIndex (1,4,7),true,(30041/200000)⟩,
   ⟨areaIndex (0,7,8),true,(5093/40000)⟩, ⟨areaIndex (0,4,7),true,(193321/1000000)⟩, ⟨areaIndex (0,1,7),true,(68969/500000)⟩,
   ⟨areaIndex (1,4,9),true,(169973/1000000)⟩, ⟨areaIndex (1,5,9),true,(194369/1000000)⟩, ⟨areaIndex (0,3,8),true,(103007/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[7, 375, 54],⟨areaIndex (0,4,9),true,(5587/12500)⟩⟩, .regular ⟨.polynomial 57,[14, 6, 42],⟨areaIndex (1,2,4),false,(94177/125000)⟩⟩,
   .regular ⟨.polynomial 41,[325, 18, 352],⟨areaIndex (1,5,8),false,(641069/1000000)⟩⟩, .regular ⟨.polynomial 46,[47, 360, 7],⟨areaIndex (2,3,5),true,(113369/250000)⟩⟩,
   .regular ⟨.polynomial 18,[320, 22, 354],⟨areaIndex (2,5,8),false,(12383/20000)⟩⟩, .regular ⟨.polynomial 19,[362, 17, 56],⟨areaIndex (2,5,8),true,(341113/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[356, 23, 9],⟨areaIndex (4,5,9),true,(371437/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(90979/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (3,4,5),false,(136631/250000)⟩⟩, .regular ⟨.polynomial 42,[43],⟨areaIndex (2,3,4),false,(56089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[351, 375, 16, 18, 9, 19, 27],⟨areaIndex (4,7,9),true,(32597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 55, 391, 53, 11, 45, 366],⟨areaIndex (4,5,7),true,(86391/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(86391/250000)⟩, ⟨areaIndex (4,7,9),true,(32597/200000)⟩, ⟨areaIndex (2,3,4),false,(56089/200000)⟩,
   ⟨areaIndex (3,4,5),false,(136631/250000)⟩, ⟨areaIndex (0,2,5),true,(90979/250000)⟩, ⟨areaIndex (4,5,9),true,(371437/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(341113/1000000)⟩, ⟨areaIndex (2,5,8),false,(12383/20000)⟩, ⟨areaIndex (2,3,5),true,(113369/250000)⟩,
   ⟨areaIndex (1,5,8),false,(641069/1000000)⟩, ⟨areaIndex (1,2,4),false,(94177/125000)⟩, ⟨areaIndex (0,4,9),true,(5587/12500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 56, 392, 54, 390, 30, 366],⟨areaIndex (4,7,8),true,(12703/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 57, 393, 55, 28, 7, 365],⟨areaIndex (5,7,8),true,(137847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[352, 57, 21, 56, 45, 375, 367],⟨areaIndex (3,7,9),true,(151423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[348, 365, 30, 393, 47, 378, 11],⟨areaIndex (2,3,8),true,(194239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[349, 366, 31, 394, 396, 54, 20],⟨areaIndex (3,7,8),true,(143/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[350, 367, 32, 395, 16, 10],⟨areaIndex (4,8,9),true,(24523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[350, 7, 393, 25, 406, 39, 389],⟨areaIndex (1,2,7),true,(19019/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[342, 7, 33, 24, 342],⟨areaIndex (1,5,7),false,(24113/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 6, 385, 34, 394, 16, 4],⟨areaIndex (2,3,7),true,(164497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[18, 7, 386, 35, 42, 55, 39],⟨areaIndex (2,4,7),true,(211581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[338, 10, 379, 0, 404, 14],⟨areaIndex (0,2,7),true,(20069/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[339, 11, 380, 1, 339],⟨areaIndex (2,4,7),false,(443013/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(443013/1000000)⟩, ⟨areaIndex (0,2,7),true,(20069/125000)⟩, ⟨areaIndex (2,4,7),true,(211581/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(164497/1000000)⟩, ⟨areaIndex (1,5,7),false,(24113/62500)⟩, ⟨areaIndex (1,2,7),true,(19019/200000)⟩,
   ⟨areaIndex (4,8,9),true,(24523/250000)⟩, ⟨areaIndex (3,7,8),true,(143/1250)⟩, ⟨areaIndex (2,3,8),true,(194239/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(151423/1000000)⟩, ⟨areaIndex (5,7,8),true,(137847/1000000)⟩, ⟨areaIndex (4,7,8),true,(12703/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[340, 12, 381, 2, 340],⟨areaIndex (4,5,7),false,(144249/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[341, 375, 19, 43, 17, 25],⟨areaIndex (0,5,8),true,(89601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[21, 12, 38, 383, 389, 381, 380],⟨areaIndex (3,4,7),true,(132191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 377, 379, 381, 59, 409, 19],⟨areaIndex (0,2,8),true,(428933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 14, 15, 378, 49, 53, 9],⟨areaIndex (1,2,8),true,(20809/200000)⟩⟩, .regular ⟨.polynomial 23,[394, 16],⟨areaIndex (1,4,5),true,(350737/500000)⟩⟩,
   .regular ⟨.polynomial 24,[42, 17],⟨areaIndex (2,4,5),true,(720091/1000000)⟩⟩, .regular ⟨.polynomial 24,[347, 18],⟨areaIndex (2,7,8),false,(273103/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 412, 11],⟨areaIndex (0,2,3),true,(418049/1000000)⟩⟩, .regular ⟨.polynomial 26,[413, 408, 18],⟨areaIndex (0,3,9),true,(337423/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[412, 8, 384],⟨areaIndex (0,4,5),true,(182601/500000)⟩⟩, .regular ⟨.polynomial 47,[42, 410, 24],⟨areaIndex (0,4,9),true,(224653/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(224653/500000)⟩, ⟨areaIndex (0,4,5),true,(182601/500000)⟩, ⟨areaIndex (0,3,9),true,(337423/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(418049/1000000)⟩, ⟨areaIndex (2,7,8),false,(273103/1000000)⟩, ⟨areaIndex (2,4,5),true,(720091/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(350737/500000)⟩, ⟨areaIndex (1,2,8),true,(20809/200000)⟩, ⟨areaIndex (0,2,8),true,(428933/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(132191/1000000)⟩, ⟨areaIndex (0,5,8),true,(89601/500000)⟩, ⟨areaIndex (4,5,7),false,(144249/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[15, 393, 40],⟨areaIndex (2,3,5),true,(227237/500000)⟩⟩, .regular ⟨.polynomial 27,[394, 49, 23],⟨areaIndex (2,5,8),true,(5351/15625)⟩⟩,
   .regular ⟨.polynomial 49,[388, 20, 41],⟨areaIndex (4,5,9),true,(371941/1000000)⟩⟩, .regular ⟨.polynomial 29,[427, 8, 31, 60, 377],⟨areaIndex (1,2,5),true,(122539/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[428, 60, 422, 411, 38],⟨areaIndex (0,2,9),true,(49841/500000)⟩⟩, .regular ⟨.polynomial 30,[379, 329, 33, 404, 10],⟨areaIndex (0,2,3),false,(411421/500000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 62, 1, 11, 380],⟨areaIndex (2,5,9),true,(128297/1000000)⟩⟩, .regular ⟨.polynomial 32,[417, 12, 3, 406, 331],⟨areaIndex (1,2,4),true,(113009/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[407, 1, 405, 13, 332],⟨areaIndex (2,4,9),true,(22791/200000)⟩⟩, .regular ⟨.polynomial 34,[427, 400, 10, 408, 361],⟨areaIndex (0,3,4),true,(268693/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[428, 396, 424, 15, 379],⟨areaIndex (2,4,8),true,(42373/250000)⟩⟩, .regular ⟨.polynomial 50,[425, 8, 11, 397, 380],⟨areaIndex (4,8,9),true,(49217/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(49217/500000)⟩, ⟨areaIndex (2,4,8),true,(42373/250000)⟩, ⟨areaIndex (0,3,4),true,(268693/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(22791/200000)⟩, ⟨areaIndex (1,2,4),true,(113009/1000000)⟩, ⟨areaIndex (2,5,9),true,(128297/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(411421/500000)⟩, ⟨areaIndex (0,2,9),true,(49841/500000)⟩, ⟨areaIndex (1,2,5),true,(122539/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(371941/1000000)⟩, ⟨areaIndex (2,5,8),true,(5351/15625)⟩, ⟨areaIndex (2,3,5),true,(227237/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 35,[18, 35, 53, 398, 23],⟨areaIndex (1,4,8),true,(147757/1000000)⟩⟩, .regular ⟨.polynomial 36,[41, 399, 14, 11, 365],⟨areaIndex (0,5,8),true,(180259/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 38, 20, 407, 366],⟨areaIndex (1,5,7),true,(122033/1000000)⟩⟩, .regular ⟨.polynomial 55,[31, 27, 56, 408, 39],⟨areaIndex (1,2,7),false,(227091/500000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 430, 417, 434, 23, 59, 395],⟨areaIndex (2,7,8),true,(111897/1000000)⟩⟩, .regular ⟨.polynomial 51,[416, 3, 408, 25, 16, 431, 369],⟨areaIndex (0,3,8),true,(103953/500000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 56, 19, 425, 46, 63, 392],⟨areaIndex (1,5,9),true,(12329/62500)⟩⟩, .regular ⟨.polynomial 12,[25, 416, 16, 429, 0, 418, 343],⟨areaIndex (1,4,9),true,(170857/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[57, 413, 61, 48, 63, 16, 372],⟨areaIndex (0,1,7),true,(139667/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 414, 30, 49, 437, 26, 345],⟨areaIndex (0,4,7),true,(97131/500000)⟩⟩,
   .regular ⟨.polynomial 53,[438, 20, 41, 50, 4, 415, 346],⟨areaIndex (0,7,8),true,(32183/250000)⟩⟩, .regular ⟨.polynomial 13,[46, 19, 424, 28, 10, 416, 54],⟨areaIndex (1,4,7),true,(37617/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(37617/250000)⟩, ⟨areaIndex (0,7,8),true,(32183/250000)⟩, ⟨areaIndex (0,4,7),true,(97131/500000)⟩,
   ⟨areaIndex (0,1,7),true,(139667/1000000)⟩, ⟨areaIndex (1,4,9),true,(170857/1000000)⟩, ⟨areaIndex (1,5,9),true,(12329/62500)⟩,
   ⟨areaIndex (0,3,8),true,(103953/500000)⟩, ⟨areaIndex (2,7,8),true,(111897/1000000)⟩, ⟨areaIndex (1,2,7),false,(227091/500000)⟩,
   ⟨areaIndex (1,5,7),true,(122033/1000000)⟩, ⟨areaIndex (0,5,8),true,(180259/1000000)⟩, ⟨areaIndex (1,4,8),true,(147757/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[29, 440, 25, 39, 52, 33, 398],⟨areaIndex (3,5,7),true,(198677/1000000)⟩⟩, .regular ⟨.polynomial 14,[414, 23, 16, 413, 422, 411, 51],⟨areaIndex (5,8,9),true,(45549/250000)⟩⟩,
   .regular ⟨.polynomial 45,[450, 408, 433, 3, 21, 427, 30],⟨areaIndex (0,1,9),true,(109451/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 5, 3],⟨areaIndex (0,1,4),true,(484397/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[442, 14, 414],⟨areaIndex (0,4,5),true,(366259/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 440, 54],⟨areaIndex (0,4,9),true,(450247/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 6, 42],⟨areaIndex (1,2,4),false,(746727/1000000)⟩⟩, .regular ⟨.polynomial 41,[390, 18, 417],⟨areaIndex (1,5,8),false,(32041/50000)⟩⟩,
   .regular ⟨.polynomial 46,[47, 425, 7],⟨areaIndex (2,3,5),true,(228087/500000)⟩⟩, .regular ⟨.polynomial 18,[385, 22, 419],⟨areaIndex (2,5,8),false,(123817/200000)⟩⟩,
   .regular ⟨.polynomial 19,[427, 17, 56],⟨areaIndex (2,5,8),true,(42843/125000)⟩⟩, .regular ⟨.polynomial 20,[421, 23, 9],⟨areaIndex (4,5,9),true,(37363/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(37363/100000)⟩, ⟨areaIndex (2,5,8),true,(42843/125000)⟩, ⟨areaIndex (2,5,8),false,(123817/200000)⟩,
   ⟨areaIndex (2,3,5),true,(228087/500000)⟩, ⟨areaIndex (1,5,8),false,(32041/50000)⟩, ⟨areaIndex (1,2,4),false,(746727/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(450247/1000000)⟩, ⟨areaIndex (0,4,5),true,(366259/1000000)⟩, ⟨areaIndex (0,1,4),true,(484397/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(109451/1000000)⟩, ⟨areaIndex (5,8,9),true,(45549/250000)⟩, ⟨areaIndex (3,5,7),true,(198677/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(366259/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,4,5),false,(271913/500000)⟩⟩,
   .regular ⟨.polynomial 42,[43],⟨areaIndex (2,3,4),false,(279909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[416, 440, 16, 18, 9, 19, 27],⟨areaIndex (4,7,9),true,(32871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 55, 456, 53, 11, 45, 431],⟨areaIndex (4,5,7),true,(346297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 56, 457, 54, 455, 30, 431],⟨areaIndex (4,7,8),true,(20329/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 57, 458, 55, 28, 7, 430],⟨areaIndex (5,7,8),true,(138671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[417, 57, 21, 56, 45, 440, 432],⟨areaIndex (3,7,9),true,(75831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[413, 430, 30, 458, 47, 443, 11],⟨areaIndex (2,3,8),true,(97409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[414, 431, 31, 459, 461, 54, 20],⟨areaIndex (3,7,8),true,(114771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[415, 432, 32, 460, 16, 10],⟨areaIndex (4,8,9),true,(98749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[415, 7, 458, 25, 471, 39, 454],⟨areaIndex (1,2,7),true,(47557/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47557/500000)⟩, ⟨areaIndex (4,8,9),true,(98749/1000000)⟩, ⟨areaIndex (3,7,8),true,(114771/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(97409/500000)⟩, ⟨areaIndex (3,7,9),true,(75831/500000)⟩, ⟨areaIndex (5,7,8),true,(138671/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20329/200000)⟩, ⟨areaIndex (4,5,7),true,(346297/1000000)⟩, ⟨areaIndex (4,7,9),true,(32871/200000)⟩,
   ⟨areaIndex (2,3,4),false,(279909/1000000)⟩, ⟨areaIndex (3,4,5),false,(271913/500000)⟩, ⟨areaIndex (0,2,5),true,(366259/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[407, 7, 33, 24, 407],⟨areaIndex (1,5,7),false,(96203/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 6, 450, 34, 459, 16, 4],⟨areaIndex (2,3,7),true,(33019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[18, 7, 451, 35, 42, 55, 39],⟨areaIndex (2,4,7),true,(52967/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[403, 10, 444, 0, 469, 14],⟨areaIndex (0,2,7),true,(80617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[404, 11, 445, 1, 404],⟨areaIndex (2,4,7),false,(11057/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[405, 12, 446, 2, 405],⟨areaIndex (4,5,7),false,(576709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[406, 440, 19, 43, 17, 25],⟨areaIndex (0,5,8),true,(181033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[21, 12, 38, 448, 454, 446, 445],⟨areaIndex (3,4,7),true,(132313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 442, 444, 446, 59, 474, 19],⟨areaIndex (0,2,8),true,(215581/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 14, 15, 443, 49, 53, 9],⟨areaIndex (1,2,8),true,(417/4000)⟩⟩,
   .regular ⟨.polynomial 23,[459, 16],⟨areaIndex (1,4,5),true,(140299/200000)⟩⟩, .regular ⟨.polynomial 24,[42, 17],⟨areaIndex (2,4,5),true,(90049/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(90049/125000)⟩, ⟨areaIndex (1,4,5),true,(140299/200000)⟩, ⟨areaIndex (1,2,8),true,(417/4000)⟩,
   ⟨areaIndex (0,2,8),true,(215581/500000)⟩, ⟨areaIndex (3,4,7),true,(132313/1000000)⟩, ⟨areaIndex (0,5,8),true,(181033/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(576709/1000000)⟩, ⟨areaIndex (2,4,7),false,(11057/25000)⟩, ⟨areaIndex (0,2,7),true,(80617/500000)⟩,
   ⟨areaIndex (2,4,7),true,(52967/250000)⟩, ⟨areaIndex (2,3,7),true,(33019/200000)⟩, ⟨areaIndex (1,5,7),false,(96203/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 24,[412, 18],⟨areaIndex (2,7,8),false,(136541/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 477, 11],⟨areaIndex (0,2,3),true,(419329/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[478, 473, 18],⟨areaIndex (0,3,9),true,(168831/500000)⟩⟩, .regular ⟨.polynomial 0,[477, 8, 449],⟨areaIndex (0,4,5),true,(367033/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 475, 24],⟨areaIndex (0,4,9),true,(451617/1000000)⟩⟩, .regular ⟨.polynomial 48,[15, 458, 40],⟨areaIndex (2,3,5),true,(114193/250000)⟩⟩,
   .regular ⟨.polynomial 27,[459, 49, 23],⟨areaIndex (2,5,8),true,(21473/62500)⟩⟩, .regular ⟨.polynomial 49,[453, 20, 41],⟨areaIndex (4,5,9),true,(74789/200000)⟩⟩,
   .regular ⟨.polynomial 29,[492, 8, 31, 60, 442],⟨areaIndex (1,2,5),true,(61473/500000)⟩⟩, .regular ⟨.polynomial 3,[493, 60, 487, 476, 38],⟨areaIndex (0,2,9),true,(161/1600)⟩⟩,
   .regular ⟨.polynomial 30,[444, 394, 33, 469, 10],⟨areaIndex (0,2,3),false,(822113/1000000)⟩⟩, .regular ⟨.polynomial 31,[34, 62, 1, 11, 445],⟨areaIndex (2,5,9),true,(12957/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(12957/100000)⟩, ⟨areaIndex (0,2,3),false,(822113/1000000)⟩, ⟨areaIndex (0,2,9),true,(161/1600)⟩,
   ⟨areaIndex (1,2,5),true,(61473/500000)⟩, ⟨areaIndex (4,5,9),true,(74789/200000)⟩, ⟨areaIndex (2,5,8),true,(21473/62500)⟩,
   ⟨areaIndex (2,3,5),true,(114193/250000)⟩, ⟨areaIndex (0,4,9),true,(451617/1000000)⟩, ⟨areaIndex (0,4,5),true,(367033/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(168831/500000)⟩, ⟨areaIndex (0,2,3),true,(419329/1000000)⟩, ⟨areaIndex (2,7,8),false,(136541/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 32,[482, 12, 3, 471, 396],⟨areaIndex (1,2,4),true,(22623/200000)⟩⟩, .regular ⟨.polynomial 33,[472, 1, 470, 13, 397],⟨areaIndex (2,4,9),true,(114203/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[492, 465, 10, 473, 426],⟨areaIndex (0,3,4),true,(268939/1000000)⟩⟩, .regular ⟨.polynomial 5,[493, 461, 489, 15, 444],⟨areaIndex (2,4,8),true,(21191/125000)⟩⟩,
   .regular ⟨.polynomial 50,[490, 8, 11, 462, 445],⟨areaIndex (4,8,9),true,(98951/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 35, 53, 463, 23],⟨areaIndex (1,4,8),true,(73951/500000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 464, 14, 11, 430],⟨areaIndex (0,5,8),true,(181677/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 38, 20, 472, 431],⟨areaIndex (1,5,7),true,(122297/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 27, 56, 473, 39],⟨areaIndex (1,2,7),false,(225531/500000)⟩⟩, .regular ⟨.polynomial 43,[33, 495, 482, 499, 23, 59, 460],⟨areaIndex (2,7,8),true,(1751/15625)⟩⟩,
   .regular ⟨.polynomial 51,[481, 3, 473, 25, 16, 496, 434],⟨areaIndex (0,3,8),true,(52261/250000)⟩⟩, .regular ⟨.polynomial 52,[23, 56, 19, 490, 46, 63, 457],⟨areaIndex (1,5,9),true,(99571/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(99571/500000)⟩, ⟨areaIndex (0,3,8),true,(52261/250000)⟩, ⟨areaIndex (2,7,8),true,(1751/15625)⟩,
   ⟨areaIndex (1,2,7),false,(225531/500000)⟩, ⟨areaIndex (1,5,7),true,(122297/1000000)⟩, ⟨areaIndex (0,5,8),true,(181677/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(73951/500000)⟩, ⟨areaIndex (4,8,9),true,(98951/1000000)⟩, ⟨areaIndex (2,4,8),true,(21191/125000)⟩,
   ⟨areaIndex (0,3,4),true,(268939/1000000)⟩, ⟨areaIndex (2,4,9),true,(114203/1000000)⟩, ⟨areaIndex (1,2,4),true,(22623/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 12,[25, 481, 16, 494, 0, 483, 408],⟨areaIndex (1,4,9),true,(171427/1000000)⟩⟩, .regular ⟨.polynomial 56,[57, 478, 61, 48, 63, 16, 437],⟨areaIndex (0,1,7),true,(28141/200000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 479, 30, 49, 502, 26, 410],⟨areaIndex (0,4,7),true,(24353/125000)⟩⟩, .regular ⟨.polynomial 53,[503, 20, 41, 50, 4, 480, 411],⟨areaIndex (0,7,8),true,(64791/500000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 19, 489, 28, 10, 481, 54],⟨areaIndex (1,4,7),true,(75311/500000)⟩⟩, .regular ⟨.polynomial 44,[29, 505, 25, 39, 52, 33, 463],⟨areaIndex (3,5,7),true,(199701/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[479, 23, 16, 478, 487, 476, 51],⟨areaIndex (5,8,9),true,(91497/500000)⟩⟩, .regular ⟨.polynomial 45,[515, 473, 498, 3, 21, 492, 30],⟨areaIndex (0,1,9),true,(11007/100000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 5, 3],⟨areaIndex (0,1,4),true,(486151/1000000)⟩⟩, .regular ⟨.polynomial 16,[507, 14, 479],⟨areaIndex (0,4,5),true,(367677/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 505, 54],⟨areaIndex (0,4,9),true,(452179/1000000)⟩⟩, .regular ⟨.polynomial 57,[14, 6, 42],⟨areaIndex (1,2,4),false,(2321/3125)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(2321/3125)⟩, ⟨areaIndex (0,4,9),true,(452179/1000000)⟩, ⟨areaIndex (0,4,5),true,(367677/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(486151/1000000)⟩, ⟨areaIndex (0,1,9),true,(11007/100000)⟩, ⟨areaIndex (5,8,9),true,(91497/500000)⟩,
   ⟨areaIndex (3,5,7),true,(199701/1000000)⟩, ⟨areaIndex (1,4,7),true,(75311/500000)⟩, ⟨areaIndex (0,7,8),true,(64791/500000)⟩,
   ⟨areaIndex (0,4,7),true,(24353/125000)⟩, ⟨areaIndex (0,1,7),true,(28141/200000)⟩, ⟨areaIndex (1,4,9),true,(171427/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 41,[455, 18, 482],⟨areaIndex (1,5,8),false,(25627/40000)⟩⟩, .regular ⟨.polynomial 46,[47, 490, 7],⟨areaIndex (2,3,5),true,(114449/250000)⟩⟩,
   .regular ⟨.polynomial 18,[450, 22, 484],⟨areaIndex (2,5,8),false,(619049/1000000)⟩⟩, .regular ⟨.polynomial 19,[492, 17, 56],⟨areaIndex (2,5,8),true,(68747/200000)⟩⟩,
   .regular ⟨.polynomial 20,[486, 23, 9],⟨areaIndex (4,5,9),true,(74989/200000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(367677/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (3,4,5),false,(135551/250000)⟩⟩, .regular ⟨.polynomial 42,[43],⟨areaIndex (2,3,4),false,(34951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[481, 505, 16, 18, 9, 19, 27],⟨areaIndex (4,7,9),true,(33037/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 55, 521, 53, 11, 45, 496],⟨areaIndex (4,5,7),true,(346739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 56, 522, 54, 520, 30, 496],⟨areaIndex (4,7,8),true,(101657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 57, 523, 55, 28, 7, 495],⟨areaIndex (5,7,8),true,(139171/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(139171/1000000)⟩, ⟨areaIndex (4,7,8),true,(101657/1000000)⟩, ⟨areaIndex (4,5,7),true,(346739/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(33037/200000)⟩, ⟨areaIndex (2,3,4),false,(34951/125000)⟩, ⟨areaIndex (3,4,5),false,(135551/250000)⟩,
   ⟨areaIndex (0,2,5),true,(367677/1000000)⟩, ⟨areaIndex (4,5,9),true,(74989/200000)⟩, ⟨areaIndex (2,5,8),true,(68747/200000)⟩,
   ⟨areaIndex (2,5,8),false,(619049/1000000)⟩, ⟨areaIndex (2,3,5),true,(114449/250000)⟩, ⟨areaIndex (1,5,8),false,(25627/40000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[482, 57, 21, 56, 45, 505, 497],⟨areaIndex (3,7,9),true,(151799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[478, 495, 30, 523, 47, 508, 11],⟨areaIndex (2,3,8),true,(97583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[479, 496, 31, 524, 526, 54, 20],⟨areaIndex (3,7,8),true,(57497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[480, 497, 32, 525, 16, 10],⟨areaIndex (4,8,9),true,(49569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[480, 7, 523, 25, 536, 39, 519],⟨areaIndex (1,2,7),true,(761/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[472, 7, 33, 24, 472],⟨areaIndex (1,5,7),false,(48027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 6, 515, 34, 524, 16, 4],⟨areaIndex (2,3,7),true,(33091/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[18, 7, 516, 35, 42, 55, 39],⟨areaIndex (2,4,7),true,(42407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[468, 10, 509, 0, 534, 14],⟨areaIndex (0,2,7),true,(40411/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[469, 11, 510, 1, 469],⟨areaIndex (2,4,7),false,(220919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[470, 12, 511, 2, 470],⟨areaIndex (4,5,7),false,(288271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[471, 505, 19, 43, 17, 25],⟨areaIndex (0,5,8),true,(182147/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(182147/1000000)⟩, ⟨areaIndex (4,5,7),false,(288271/500000)⟩, ⟨areaIndex (2,4,7),false,(220919/500000)⟩,
   ⟨areaIndex (0,2,7),true,(40411/250000)⟩, ⟨areaIndex (2,4,7),true,(42407/200000)⟩, ⟨areaIndex (2,3,7),true,(33091/200000)⟩,
   ⟨areaIndex (1,5,7),false,(48027/125000)⟩, ⟨areaIndex (1,2,7),true,(761/8000)⟩, ⟨areaIndex (4,8,9),true,(49569/500000)⟩,
   ⟨areaIndex (3,7,8),true,(57497/500000)⟩, ⟨areaIndex (2,3,8),true,(97583/500000)⟩, ⟨areaIndex (3,7,9),true,(151799/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[21, 12, 38, 513, 519, 511, 510],⟨areaIndex (3,4,7),true,(66193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 507, 509, 511, 59, 539, 19],⟨areaIndex (0,2,8),true,(108127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 14, 15, 508, 49, 53, 9],⟨areaIndex (1,2,8),true,(104373/1000000)⟩⟩, .regular ⟨.polynomial 23,[524, 16],⟨areaIndex (1,4,5),true,(701507/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[42, 17],⟨areaIndex (2,4,5),true,(720571/1000000)⟩⟩, .regular ⟨.polynomial 24,[477, 18],⟨areaIndex (2,7,8),false,(27307/100000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 542, 11],⟨areaIndex (0,2,3),true,(420099/1000000)⟩⟩, .regular ⟨.polynomial 26,[543, 538, 18],⟨areaIndex (0,3,9),true,(337799/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[542, 8, 514],⟨areaIndex (0,4,5),true,(368147/1000000)⟩⟩, .regular ⟨.polynomial 47,[42, 540, 24],⟨areaIndex (0,4,9),true,(453009/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 523, 40],⟨areaIndex (2,3,5),true,(114539/250000)⟩⟩, .regular ⟨.polynomial 27,[524, 49, 23],⟨areaIndex (2,5,8),true,(68847/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(68847/200000)⟩, ⟨areaIndex (2,3,5),true,(114539/250000)⟩, ⟨areaIndex (0,4,9),true,(453009/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(368147/1000000)⟩, ⟨areaIndex (0,3,9),true,(337799/1000000)⟩, ⟨areaIndex (0,2,3),true,(420099/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(27307/100000)⟩, ⟨areaIndex (2,4,5),true,(720571/1000000)⟩, ⟨areaIndex (1,4,5),true,(701507/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(104373/1000000)⟩, ⟨areaIndex (0,2,8),true,(108127/250000)⟩, ⟨areaIndex (3,4,7),true,(66193/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[518, 20, 41],⟨areaIndex (4,5,9),true,(93783/250000)⟩⟩, .regular ⟨.polynomial 29,[557, 8, 31, 60, 507],⟨areaIndex (1,2,5),true,(123191/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[558, 60, 552, 541, 38],⟨areaIndex (0,2,9),true,(101199/1000000)⟩⟩, .regular ⟨.polynomial 30,[509, 459, 33, 534, 10],⟨areaIndex (0,2,3),false,(205419/250000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 62, 1, 11, 510],⟨areaIndex (2,5,9),true,(65173/500000)⟩⟩, .regular ⟨.polynomial 32,[547, 12, 3, 536, 461],⟨areaIndex (1,2,4),true,(56589/500000)⟩⟩,
   .regular ⟨.polynomial 33,[537, 1, 535, 13, 462],⟨areaIndex (2,4,9),true,(114353/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 528, 536, 530, 35],⟨areaIndex (3,5,9),true,(3831/15625)⟩⟩,
   .regular ⟨.polynomial 34,[558, 531, 11, 539, 492],⟨areaIndex (0,3,4),true,(269089/1000000)⟩⟩, .regular ⟨.polynomial 5,[559, 527, 555, 16, 510],⟨areaIndex (2,4,8),true,(169549/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[556, 9, 12, 528, 511],⟨areaIndex (4,8,9),true,(4963/50000)⟩⟩, .regular ⟨.polynomial 35,[19, 36, 54, 529, 24],⟨areaIndex (1,4,8),true,(147987/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(147987/1000000)⟩, ⟨areaIndex (4,8,9),true,(4963/50000)⟩, ⟨areaIndex (2,4,8),true,(169549/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(269089/1000000)⟩, ⟨areaIndex (3,5,9),true,(3831/15625)⟩, ⟨areaIndex (2,4,9),true,(114353/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(56589/500000)⟩, ⟨areaIndex (2,5,9),true,(65173/500000)⟩, ⟨areaIndex (0,2,3),false,(205419/250000)⟩,
   ⟨areaIndex (0,2,9),true,(101199/1000000)⟩, ⟨areaIndex (1,2,5),true,(123191/1000000)⟩, ⟨areaIndex (4,5,9),true,(93783/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 36,[42, 530, 15, 12, 496],⟨areaIndex (0,5,8),true,(182539/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 39, 21, 538, 497],⟨areaIndex (1,5,7),true,(122457/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 28, 57, 539, 40],⟨areaIndex (1,2,7),false,(89839/200000)⟩⟩, .regular ⟨.polynomial 43,[34, 561, 548, 565, 24, 60, 526],⟨areaIndex (2,7,8),true,(28041/250000)⟩⟩,
   .regular ⟨.polynomial 51,[547, 3, 539, 26, 17, 562, 500],⟨areaIndex (0,3,8),true,(52433/250000)⟩⟩, .regular ⟨.polynomial 52,[24, 57, 20, 556, 47, 64, 523],⟨areaIndex (1,5,9),true,(2003/10000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 547, 17, 560, 0, 549, 474],⟨areaIndex (1,4,9),true,(171771/1000000)⟩⟩, .regular ⟨.polynomial 56,[58, 544, 62, 49, 64, 17, 503],⟨areaIndex (0,1,7),true,(141329/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 545, 31, 50, 568, 27, 476],⟨areaIndex (0,4,7),true,(48791/250000)⟩⟩, .regular ⟨.polynomial 53,[569, 21, 42, 51, 4, 546, 477],⟨areaIndex (0,7,8),true,(8131/62500)⟩⟩,
   .regular ⟨.polynomial 13,[47, 20, 555, 29, 10, 547, 55],⟨areaIndex (1,4,7),true,(150713/1000000)⟩⟩, .regular ⟨.polynomial 44,[30, 571, 26, 40, 53, 34, 529],⟨areaIndex (3,5,7),true,(200323/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(200323/1000000)⟩, ⟨areaIndex (1,4,7),true,(150713/1000000)⟩, ⟨areaIndex (0,7,8),true,(8131/62500)⟩,
   ⟨areaIndex (0,4,7),true,(48791/250000)⟩, ⟨areaIndex (0,1,7),true,(141329/1000000)⟩, ⟨areaIndex (1,4,9),true,(171771/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(2003/10000)⟩, ⟨areaIndex (0,3,8),true,(52433/250000)⟩, ⟨areaIndex (2,7,8),true,(28041/250000)⟩,
   ⟨areaIndex (1,2,7),false,(89839/200000)⟩, ⟨areaIndex (1,5,7),true,(122457/1000000)⟩, ⟨areaIndex (0,5,8),true,(182539/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 14,[545, 24, 17, 544, 553, 542, 52],⟨areaIndex (5,8,9),true,(91731/500000)⟩⟩, .regular ⟨.polynomial 45,[581, 539, 564, 3, 22, 558, 31],⟨areaIndex (0,1,9),true,(22089/200000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 5, 3],⟨areaIndex (0,1,4),true,(243603/500000)⟩⟩, .regular ⟨.polynomial 16,[573, 14, 545],⟨areaIndex (0,4,5),true,(368539/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 571, 55],⟨areaIndex (0,4,9),true,(453349/1000000)⟩⟩, .regular ⟨.polynomial 57,[14, 6, 43],⟨areaIndex (1,2,4),false,(4627/6250)⟩⟩,
   .regular ⟨.polynomial 41,[521, 18, 548],⟨areaIndex (1,5,8),false,(64059/100000)⟩⟩, .regular ⟨.polynomial 46,[48, 556, 7],⟨areaIndex (2,3,5),true,(229389/500000)⟩⟩,
   .regular ⟨.polynomial 59,[488, 517, 24],⟨areaIndex (2,5,9),false,(17917/25000)⟩⟩, .regular ⟨.polynomial 18,[517, 23, 551],⟨areaIndex (2,5,8),false,(154757/250000)⟩⟩,
   .regular ⟨.polynomial 19,[559, 18, 58],⟨areaIndex (2,5,8),true,(68867/200000)⟩⟩, .regular ⟨.polynomial 20,[553, 24, 10],⟨areaIndex (4,5,9),true,(187861/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(187861/500000)⟩, ⟨areaIndex (2,5,8),true,(68867/200000)⟩, ⟨areaIndex (2,5,8),false,(154757/250000)⟩,
   ⟨areaIndex (2,5,9),false,(17917/25000)⟩, ⟨areaIndex (2,3,5),true,(229389/500000)⟩, ⟨areaIndex (1,5,8),false,(64059/100000)⟩,
   ⟨areaIndex (1,2,4),false,(4627/6250)⟩, ⟨areaIndex (0,4,9),true,(453349/1000000)⟩, ⟨areaIndex (0,4,5),true,(368539/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(243603/500000)⟩, ⟨areaIndex (0,1,9),true,(22089/200000)⟩, ⟨areaIndex (5,8,9),true,(91731/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 21,[8],⟨areaIndex (0,2,5),true,(368539/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (3,4,5),false,(270611/500000)⟩⟩,
   .regular ⟨.polynomial 42,[45],⟨areaIndex (2,3,4),false,(279429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[548, 572, 17, 19, 10, 20, 28],⟨areaIndex (4,7,9),true,(82843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[36, 57, 588, 55, 12, 47, 563],⟨areaIndex (4,5,7),true,(5422/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[37, 58, 589, 56, 587, 31, 563],⟨areaIndex (4,7,8),true,(3177/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[38, 59, 590, 57, 29, 7, 562],⟨areaIndex (5,7,8),true,(34869/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[549, 59, 22, 58, 47, 572, 564],⟨areaIndex (3,7,9),true,(75939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[545, 562, 31, 590, 49, 575, 12],⟨areaIndex (2,3,8),true,(12211/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[546, 563, 32, 591, 593, 56, 21],⟨areaIndex (3,7,8),true,(115129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[547, 564, 33, 592, 17, 10],⟨areaIndex (4,8,9),true,(24843/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[547, 7, 590, 26, 603, 41, 586],⟨areaIndex (1,2,7),true,(23783/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23783/250000)⟩, ⟨areaIndex (4,8,9),true,(24843/250000)⟩, ⟨areaIndex (3,7,8),true,(115129/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12211/62500)⟩, ⟨areaIndex (3,7,9),true,(75939/500000)⟩, ⟨areaIndex (5,7,8),true,(34869/250000)⟩,
   ⟨areaIndex (4,7,8),true,(3177/31250)⟩, ⟨areaIndex (4,5,7),true,(5422/15625)⟩, ⟨areaIndex (4,7,9),true,(82843/500000)⟩,
   ⟨areaIndex (2,3,4),false,(279429/1000000)⟩, ⟨areaIndex (3,4,5),false,(270611/500000)⟩, ⟨areaIndex (0,2,5),true,(368539/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[539, 7, 34, 25, 539],⟨areaIndex (1,5,7),false,(23991/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[18, 6, 582, 35, 560, 21, 595],⟨areaIndex (0,4,7),false,(24163/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[19, 7, 583, 36, 560, 529],⟨areaIndex (0,5,7),false,(244431/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 8, 584, 37, 593, 19, 6],⟨areaIndex (2,3,7),true,(165673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[21, 9, 585, 38, 46, 59, 42],⟨areaIndex (2,4,7),true,(106067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[537, 12, 578, 0, 603, 16],⟨areaIndex (0,2,7),true,(161893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[538, 13, 579, 1, 15, 510],⟨areaIndex (2,3,7),false,(390617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[539, 14, 580, 2, 539],⟨areaIndex (2,4,7),false,(441569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[540, 15, 581, 3, 512, 579],⟨areaIndex (3,5,7),false,(442013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[541, 16, 582, 4, 541],⟨areaIndex (4,5,7),false,(576443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[542, 576, 23, 48, 21, 30],⟨areaIndex (0,5,8),true,(7313/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[543, 577, 24, 49, 20, 515],⟨areaIndex (2,3,8),false,(472467/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(472467/1000000)⟩, ⟨areaIndex (0,5,8),true,(7313/40000)⟩, ⟨areaIndex (4,5,7),false,(576443/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(442013/1000000)⟩, ⟨areaIndex (2,4,7),false,(441569/1000000)⟩, ⟨areaIndex (2,3,7),false,(390617/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(161893/1000000)⟩, ⟨areaIndex (2,4,7),true,(106067/500000)⟩, ⟨areaIndex (2,3,7),true,(165673/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(244431/500000)⟩, ⟨areaIndex (0,4,7),false,(24163/50000)⟩, ⟨areaIndex (1,5,7),false,(23991/62500)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[544, 578, 25, 50, 543, 27],⟨areaIndex (2,8,9),false,(480669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[545, 579, 26, 51, 56, 541],⟨areaIndex (5,8,9),false,(289497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[28, 19, 46, 587, 593, 585, 584],⟨areaIndex (3,4,7),true,(13243/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[25, 581, 583, 585, 68, 613, 26],⟨areaIndex (0,2,8),true,(433323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 21, 22, 582, 58, 62, 16],⟨areaIndex (1,2,8),true,(104447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[7, 22, 23, 583, 73, 42],⟨areaIndex (1,4,8),true,(37009/250000)⟩⟩,
   .regular ⟨.polynomial 23,[599, 24],⟨areaIndex (1,4,5),true,(350757/500000)⟩⟩, .regular ⟨.polynomial 24,[51, 25],⟨areaIndex (2,4,5),true,(360339/500000)⟩⟩,
   .regular ⟨.polynomial 24,[552, 26],⟨areaIndex (2,7,8),false,(273063/1000000)⟩⟩, .regular ⟨.polynomial 24,[553, 53],⟨areaIndex (4,7,8),false,(262563/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 618, 18],⟨areaIndex (0,2,3),true,(210283/500000)⟩⟩, .regular ⟨.polynomial 26,[619, 614, 27],⟨areaIndex (0,3,9),true,(168939/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(168939/500000)⟩, ⟨areaIndex (0,2,3),true,(210283/500000)⟩, ⟨areaIndex (4,7,8),false,(262563/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(273063/1000000)⟩, ⟨areaIndex (2,4,5),true,(360339/500000)⟩, ⟨areaIndex (1,4,5),true,(350757/500000)⟩,
   ⟨areaIndex (1,4,8),true,(37009/250000)⟩, ⟨areaIndex (1,2,8),true,(104447/1000000)⟩, ⟨areaIndex (0,2,8),true,(433323/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13243/100000)⟩, ⟨areaIndex (5,8,9),false,(289497/500000)⟩, ⟨areaIndex (2,8,9),false,(480669/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 0,[618, 13, 590],⟨areaIndex (0,4,5),true,(14753/40000)⟩⟩, .regular ⟨.polynomial 47,[52, 616, 33],⟨areaIndex (0,4,9),true,(9077/20000)⟩⟩,
   .regular ⟨.polynomial 1,[565, 8, 592],⟨areaIndex (1,5,8),false,(640541/1000000)⟩⟩, .regular ⟨.polynomial 48,[23, 600, 51],⟨areaIndex (2,3,5),true,(114749/250000)⟩⟩,
   .regular ⟨.polynomial 27,[601, 60, 33],⟨areaIndex (2,5,8),true,(1077/3125)⟩⟩, .regular ⟨.polynomial 49,[595, 30, 52],⟨areaIndex (4,5,9),true,(187917/500000)⟩⟩,
   .regular ⟨.polynomial 60,[41, 4, 75, 5, 584],⟨areaIndex (0,5,9),true,(58017/250000)⟩⟩, .regular ⟨.polynomial 29,[635, 11, 42, 73, 585],⟨areaIndex (1,2,5),true,(123339/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[636, 73, 630, 619, 50],⟨areaIndex (0,2,9),true,(50773/500000)⟩⟩, .regular ⟨.polynomial 30,[587, 537, 44, 612, 13],⟨areaIndex (0,2,3),false,(205353/250000)⟩⟩,
   .regular ⟨.polynomial 31,[45, 75, 1, 14, 588],⟨areaIndex (2,5,9),true,(130817/1000000)⟩⟩, .regular ⟨.polynomial 32,[625, 15, 3, 614, 539],⟨areaIndex (1,2,4),true,(1769/15625)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(1769/15625)⟩, ⟨areaIndex (2,5,9),true,(130817/1000000)⟩, ⟨areaIndex (0,2,3),false,(205353/250000)⟩,
   ⟨areaIndex (0,2,9),true,(50773/500000)⟩, ⟨areaIndex (1,2,5),true,(123339/1000000)⟩, ⟨areaIndex (0,5,9),true,(58017/250000)⟩,
   ⟨areaIndex (4,5,9),true,(187917/500000)⟩, ⟨areaIndex (2,5,8),true,(1077/3125)⟩, ⟨areaIndex (2,3,5),true,(114749/250000)⟩,
   ⟨areaIndex (1,5,8),false,(640541/1000000)⟩, ⟨areaIndex (0,4,9),true,(9077/20000)⟩, ⟨areaIndex (0,4,5),true,(14753/40000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 33,[615, 1, 613, 16, 540],⟨areaIndex (2,4,9),true,(28611/250000)⟩⟩, .regular ⟨.polynomial 58,[9, 606, 614, 608, 46],⟨areaIndex (3,5,9),true,(12281/50000)⟩⟩,
   .regular ⟨.polynomial 34,[636, 609, 13, 617, 570],⟨areaIndex (0,3,4),true,(13459/50000)⟩⟩, .regular ⟨.polynomial 5,[637, 605, 633, 19, 588],⟨areaIndex (2,4,8),true,(84781/500000)⟩⟩,
   .regular ⟨.polynomial 50,[634, 10, 14, 606, 589],⟨areaIndex (4,8,9),true,(19889/200000)⟩⟩, .regular ⟨.polynomial 35,[22, 47, 66, 607, 31],⟨areaIndex (1,4,8),true,(148037/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[53, 613, 17, 14, 574],⟨areaIndex (0,3,5),true,(38583/125000)⟩⟩, .regular ⟨.polynomial 36,[54, 609, 18, 14, 575],⟨areaIndex (0,5,8),true,(36613/200000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 51, 25, 617, 576],⟨areaIndex (1,5,7),true,(122553/1000000)⟩⟩, .regular ⟨.polynomial 62,[549, 573, 10, 616, 25],⟨areaIndex (3,5,9),false,(19847/25000)⟩⟩,
   .regular ⟨.polynomial 55,[45, 38, 71, 619, 53],⟨areaIndex (1,2,7),false,(448067/1000000)⟩⟩, .regular ⟨.polynomial 43,[47, 641, 628, 645, 30, 74, 606],⟨areaIndex (2,7,8),true,(4489/40000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4489/40000)⟩, ⟨areaIndex (1,2,7),false,(448067/1000000)⟩, ⟨areaIndex (3,5,9),false,(19847/25000)⟩,
   ⟨areaIndex (1,5,7),true,(122553/1000000)⟩, ⟨areaIndex (0,5,8),true,(36613/200000)⟩, ⟨areaIndex (0,3,5),true,(38583/125000)⟩,
   ⟨areaIndex (1,4,8),true,(148037/1000000)⟩, ⟨areaIndex (4,8,9),true,(19889/200000)⟩, ⟨areaIndex (2,4,8),true,(84781/500000)⟩,
   ⟨areaIndex (0,3,4),true,(13459/50000)⟩, ⟨areaIndex (3,5,9),true,(12281/50000)⟩, ⟨areaIndex (2,4,9),true,(28611/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 51,[627, 4, 619, 32, 20, 642, 580],⟨areaIndex (0,3,8),true,(210149/1000000)⟩⟩, .regular ⟨.polynomial 11,[628, 4, 620, 49, 21, 74, 581],⟨areaIndex (1,3,7),true,(125039/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 23, 30, 631, 623, 8, 57],⟨areaIndex (1,2,8),false,(582271/1000000)⟩⟩, .regular ⟨.polynomial 52,[31, 73, 26, 638, 62, 80, 605],⟨areaIndex (1,5,9),true,(201003/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[33, 629, 22, 642, 0, 631, 556],⟨areaIndex (1,4,9),true,(85989/500000)⟩⟩, .regular ⟨.polynomial 56,[74, 626, 78, 64, 80, 21, 585],⟨areaIndex (0,1,7),true,(70853/500000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 627, 39, 65, 650, 34, 558],⟨areaIndex (0,4,7),true,(19537/100000)⟩⟩, .regular ⟨.polynomial 37,[53, 559, 16, 628, 40, 66, 35],⟨areaIndex (0,3,7),false,(190509/500000)⟩⟩,
   .regular ⟨.polynomial 64,[604, 560, 17, 21, 625, 67, 36],⟨areaIndex (0,3,9),false,(784111/1000000)⟩⟩, .regular ⟨.polynomial 53,[653, 28, 59, 68, 8, 630, 561],⟨areaIndex (0,7,8),true,(130409/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[64, 26, 639, 38, 16, 631, 72],⟨areaIndex (1,4,7),true,(9423/62500)⟩⟩, .regular ⟨.polynomial 44,[39, 655, 34, 55, 70, 44, 613],⟨areaIndex (3,5,7),true,(2007/10000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(2007/10000)⟩, ⟨areaIndex (1,4,7),true,(9423/62500)⟩, ⟨areaIndex (0,7,8),true,(130409/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(784111/1000000)⟩, ⟨areaIndex (0,3,7),false,(190509/500000)⟩, ⟨areaIndex (0,4,7),true,(19537/100000)⟩,
   ⟨areaIndex (0,1,7),true,(70853/500000)⟩, ⟨areaIndex (1,4,9),true,(85989/500000)⟩, ⟨areaIndex (1,5,9),true,(201003/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(582271/1000000)⟩, ⟨areaIndex (1,3,7),true,(125039/1000000)⟩, ⟨areaIndex (0,3,8),true,(210149/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 65,[588, 48, 25, 630, 23, 628, 40],⟨areaIndex (3,8,9),false,(260881/500000)⟩⟩, .regular ⟨.polynomial 66,[665, 69, 648, 6, 28, 2, 53],⟨areaIndex (0,1,9),true,(55357/500000)⟩⟩,
   .regular ⟨.polynomial 14,[631, 33, 25, 630, 639, 628, 71],⟨areaIndex (5,8,9),true,(36749/200000)⟩⟩, .regular ⟨.polynomial 67,[9, 659, 13],⟨areaIndex (0,1,3),true,(71949/200000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 9, 5],⟨areaIndex (0,1,4),true,(121961/250000)⟩⟩, .regular ⟨.polynomial 68,[622, 7, 646],⟨areaIndex (0,1,7),false,(103587/250000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 8, 647],⟨areaIndex (0,1,8),true,(73023/200000)⟩⟩, .regular ⟨.polynomial 69,[621, 12, 62],⟨areaIndex (0,2,7),false,(474073/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[664, 65, 59],⟨areaIndex (0,3,5),false,(6703/8000)⟩⟩, .regular ⟨.polynomial 16,[663, 25, 635],⟨areaIndex (0,4,5),true,(73813/200000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 661, 78],⟨areaIndex (0,4,9),true,(56757/125000)⟩⟩, .regular ⟨.polynomial 71,[13, 662, 633],⟨areaIndex (0,8,9),true,(316409/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(316409/1000000)⟩, ⟨areaIndex (0,4,9),true,(56757/125000)⟩, ⟨areaIndex (0,4,5),true,(73813/200000)⟩,
   ⟨areaIndex (0,3,5),false,(6703/8000)⟩, ⟨areaIndex (0,2,7),false,(474073/1000000)⟩, ⟨areaIndex (0,1,8),true,(73023/200000)⟩,
   ⟨areaIndex (0,1,7),false,(103587/250000)⟩, ⟨areaIndex (0,1,4),true,(121961/250000)⟩, ⟨areaIndex (0,1,3),true,(71949/200000)⟩,
   ⟨areaIndex (5,8,9),true,(36749/200000)⟩, ⟨areaIndex (0,1,9),true,(55357/500000)⟩, ⟨areaIndex (3,8,9),false,(260881/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 57,[25, 13, 64],⟨areaIndex (1,2,4),false,(184717/250000)⟩⟩, .regular ⟨.polynomial 72,[26, 72, 646],⟨areaIndex (1,2,5),false,(738923/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 29, 14],⟨areaIndex (1,3,5),true,(112073/250000)⟩⟩, .regular ⟨.polynomial 41,[614, 33, 641],⟨areaIndex (1,5,8),false,(32027/50000)⟩⟩,
   .regular ⟨.polynomial 17,[31, 657, 81],⟨areaIndex (1,5,8),true,(355029/1000000)⟩⟩, .regular ⟨.polynomial 46,[73, 650, 17],⟨areaIndex (2,3,5),true,(459373/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[582, 611, 40],⟨areaIndex (2,5,9),false,(179061/250000)⟩⟩, .regular ⟨.polynomial 18,[611, 39, 645],⟨areaIndex (2,5,8),false,(123803/200000)⟩⟩,
   .regular ⟨.polynomial 19,[653, 32, 85],⟨areaIndex (2,5,8),true,(344701/1000000)⟩⟩, .regular ⟨.polynomial 20,[647, 40, 18],⟨areaIndex (4,5,9),true,(37619/100000)⟩⟩,
   .support 74 ⟨areaIndex (3,7,9), areaIndex (2,3,9), areaIndex (2,3,7), (1023/1000)⟩ [75, 615] ⟨areaIndex (3,7,9),false,(510911/1000000)⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (0,2,5),true,(73813/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(73813/200000)⟩, ⟨areaIndex (3,7,9),false,(510911/1000000)⟩, ⟨areaIndex (4,5,9),true,(37619/100000)⟩,
   ⟨areaIndex (2,5,8),true,(344701/1000000)⟩, ⟨areaIndex (2,5,8),false,(123803/200000)⟩, ⟨areaIndex (2,5,9),false,(179061/250000)⟩,
   ⟨areaIndex (2,3,5),true,(459373/1000000)⟩, ⟨areaIndex (1,5,8),true,(355029/1000000)⟩, ⟨areaIndex (1,5,8),false,(32027/50000)⟩,
   ⟨areaIndex (1,3,5),true,(112073/250000)⟩, ⟨areaIndex (1,2,5),false,(738923/1000000)⟩, ⟨areaIndex (1,2,4),false,(184717/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (3,4,5),false,(540627/1000000)⟩⟩, .regular ⟨.polynomial 42,[65],⟨areaIndex (2,3,4),false,(139661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[643, 667, 28, 32, 15, 33, 45],⟨areaIndex (4,7,9),true,(165987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[53, 83, 683, 81, 17, 67, 658],⟨areaIndex (4,5,7),true,(86793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[54, 84, 684, 82, 682, 48, 658],⟨areaIndex (4,7,8),true,(25417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[55, 85, 685, 83, 45, 8, 657],⟨areaIndex (5,7,8),true,(69831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[644, 85, 35, 84, 57, 638],⟨areaIndex (0,7,9),false,(90159/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[645, 86, 36, 85, 67, 668, 660],⟨areaIndex (3,7,9),true,(6077/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[641, 658, 48, 686, 28, 678, 17],⟨areaIndex (1,3,8),true,(25939/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[642, 659, 49, 687, 31, 40, 41],⟨areaIndex (1,8,9),true,(13599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[643, 660, 50, 688, 71, 673, 16],⟨areaIndex (2,3,8),true,(195503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[644, 661, 51, 689, 691, 80, 35],⟨areaIndex (3,7,8),true,(115211/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(115211/1000000)⟩, ⟨areaIndex (2,3,8),true,(195503/1000000)⟩, ⟨areaIndex (1,8,9),true,(13599/100000)⟩,
   ⟨areaIndex (1,3,8),true,(25939/125000)⟩, ⟨areaIndex (3,7,9),true,(6077/40000)⟩, ⟨areaIndex (0,7,9),false,(90159/200000)⟩,
   ⟨areaIndex (5,7,8),true,(69831/500000)⟩, ⟨areaIndex (4,7,8),true,(25417/250000)⟩, ⟨areaIndex (4,5,7),true,(86793/250000)⟩,
   ⟨areaIndex (4,7,9),true,(165987/1000000)⟩, ⟨areaIndex (2,3,4),false,(139661/500000)⟩, ⟨areaIndex (3,4,5),false,(540627/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[645, 662, 52, 690, 72, 665, 58],⟨areaIndex (3,8,9),true,(140643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[646, 663, 53, 691, 26, 15],⟨areaIndex (4,8,9),true,(12439/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[646, 11, 689, 43, 702, 62, 685],⟨areaIndex (1,2,7),true,(2973/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,2, true⟩,[638, 11, 54, 40, 26, 25],⟨areaIndex (1,2,7),false,(223961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[639, 12, 55, 41, 639],⟨areaIndex (1,5,7),false,(383637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[640, 13, 56, 42, 688, 64, 66],⟨areaIndex (2,7,9),true,(6403/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[641, 668, 25, 60, 706, 656, 655],⟨areaIndex (0,2,8),false,(761023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[27, 13, 684, 58, 662, 33, 697],⟨areaIndex (0,4,7),false,(483017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[28, 14, 685, 59, 662, 631],⟨areaIndex (0,5,7),false,(244417/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,8, false⟩,[29, 15, 686, 60, 662, 61],⟨areaIndex (0,7,8),false,(198281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[30, 16, 687, 61, 696, 28, 11],⟨areaIndex (2,3,7),true,(33161/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[31, 17, 688, 62, 71, 87, 67],⟨areaIndex (2,4,7),true,(212193/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(212193/1000000)⟩, ⟨areaIndex (2,3,7),true,(33161/200000)⟩, ⟨areaIndex (0,7,8),false,(198281/500000)⟩,
   ⟨areaIndex (0,5,7),false,(244417/500000)⟩, ⟨areaIndex (0,4,7),false,(483017/1000000)⟩, ⟨areaIndex (0,2,8),false,(761023/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(6403/62500)⟩, ⟨areaIndex (1,5,7),false,(383637/1000000)⟩, ⟨areaIndex (1,2,7),false,(223961/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2973/31250)⟩, ⟨areaIndex (4,8,9),true,(12439/125000)⟩, ⟨areaIndex (3,8,9),true,(140643/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,8,9, false⟩,[612, 48, 681, 1, 95, 11, 94],⟨areaIndex (7,8,9),false,(1147/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[641, 21, 682, 1, 707, 25],⟨areaIndex (0,2,7),true,(40511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[642, 22, 683, 2, 26, 40],⟨areaIndex (0,5,7),true,(92137/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, true⟩,[643, 23, 684, 3, 701, 653, 652],⟨areaIndex (1,3,7),false,(131799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[644, 24, 685, 4, 76, 651],⟨areaIndex (1,4,7),false,(19841/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[645, 25, 686, 5, 81, 94],⟨areaIndex (1,5,7),true,(7661/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[646, 26, 687, 6, 701, 652, 651],⟨areaIndex (1,7,9),false,(264987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[647, 27, 688, 7, 29, 619],⟨areaIndex (2,3,7),false,(390471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[648, 28, 689, 8, 648],⟨areaIndex (2,4,7),false,(88281/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[649, 29, 690, 9, 649],⟨areaIndex (2,5,7),false,(80553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[650, 30, 691, 10, 649, 39],⟨areaIndex (2,7,9),false,(48863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[651, 31, 692, 11, 33, 34],⟨areaIndex (3,4,7),false,(380691/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(380691/1000000)⟩, ⟨areaIndex (2,7,9),false,(48863/125000)⟩, ⟨areaIndex (2,5,7),false,(80553/250000)⟩,
   ⟨areaIndex (2,4,7),false,(88281/200000)⟩, ⟨areaIndex (2,3,7),false,(390471/1000000)⟩, ⟨areaIndex (1,7,9),false,(264987/500000)⟩,
   ⟨areaIndex (1,5,7),true,(7661/62500)⟩, ⟨areaIndex (1,4,7),false,(19841/50000)⟩, ⟨areaIndex (1,3,7),false,(131799/250000)⟩,
   ⟨areaIndex (0,5,7),true,(92137/500000)⟩, ⟨areaIndex (0,2,7),true,(40511/250000)⟩, ⟨areaIndex (7,8,9),false,(1147/2500)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[652, 32, 693, 12, 624, 691],⟨areaIndex (3,5,7),false,(88393/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[653, 33, 694, 13, 653],⟨areaIndex (4,5,7),false,(9006/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[654, 34, 695, 14, 653, 650],⟨areaIndex (4,7,9),false,(543169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[655, 689, 42, 83, 100, 673, 54],⟨areaIndex (0,3,8),false,(159793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, true⟩,[656, 690, 43, 84, 722, 673],⟨areaIndex (0,4,8),false,(15873/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[657, 691, 44, 85, 41, 55],⟨areaIndex (0,5,8),true,(183239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,3, true⟩,[658, 692, 45, 86, 716, 668, 667],⟨areaIndex (1,3,8),false,(740937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[659, 693, 46, 87, 91, 666],⟨areaIndex (1,4,8),false,(431933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[660, 694, 47, 88, 42, 632],⟨areaIndex (2,3,8),false,(236121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[661, 695, 48, 89, 661],⟨areaIndex (2,4,8),false,(110969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[662, 696, 49, 90, 661, 51],⟨areaIndex (2,8,9),false,(240139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[663, 697, 50, 91, 45, 46],⟨areaIndex (3,4,8),false,(150837/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(150837/500000)⟩, ⟨areaIndex (2,8,9),false,(240139/500000)⟩, ⟨areaIndex (2,4,8),false,(110969/250000)⟩,
   ⟨areaIndex (2,3,8),false,(236121/500000)⟩, ⟨areaIndex (1,4,8),false,(431933/1000000)⟩, ⟨areaIndex (1,3,8),false,(740937/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(183239/1000000)⟩, ⟨areaIndex (0,4,8),false,(15873/50000)⟩, ⟨areaIndex (0,3,8),false,(159793/250000)⟩,
   ⟨areaIndex (4,7,9),false,(543169/1000000)⟩, ⟨areaIndex (4,5,7),false,(9006/15625)⟩, ⟨areaIndex (3,5,7),false,(88393/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,7, false⟩,[664, 698, 51, 92, 25, 12, 11],⟨areaIndex (3,7,8),false,(88473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[665, 699, 52, 93, 664, 661],⟨areaIndex (4,8,9),false,(457311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[666, 700, 53, 94, 99, 662],⟨areaIndex (5,8,9),false,(144733/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[55, 45, 87, 708, 714, 706, 705],⟨areaIndex (3,4,7),true,(132457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[51, 702, 704, 706, 113, 734, 52],⟨areaIndex (0,2,8),true,(21691/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[15, 47, 48, 703, 101, 105, 38],⟨areaIndex (1,2,8),true,(104491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[16, 48, 49, 704, 119, 79],⟨areaIndex (1,4,8),true,(74033/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[17, 49, 50, 705, 26, 25],⟨areaIndex (1,7,8),false,(241177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[18, 50, 51, 706, 103, 105, 38],⟨areaIndex (2,8,9),true,(55179/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, false⟩,[19, 51, 52, 707, 56, 81],⟨areaIndex (3,5,8),false,(325653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[20, 52, 53, 708, 20],⟨areaIndex (4,5,8),false,(167527/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[21, 53, 54, 709, 21],⟨areaIndex (5,7,8),false,(95429/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(95429/250000)⟩, ⟨areaIndex (4,5,8),false,(167527/500000)⟩, ⟨areaIndex (3,5,8),false,(325653/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(55179/500000)⟩, ⟨areaIndex (1,7,8),false,(241177/1000000)⟩, ⟨areaIndex (1,4,8),true,(74033/500000)⟩,
   ⟨areaIndex (1,2,8),true,(104491/1000000)⟩, ⟨areaIndex (0,2,8),true,(21691/50000)⟩, ⟨areaIndex (3,4,7),true,(132457/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(144733/250000)⟩, ⟨areaIndex (4,8,9),false,(457311/1000000)⟩, ⟨areaIndex (3,7,8),false,(88473/250000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(71949/200000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(121961/250000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(70853/500000)⟩,
   ⟨areaIndex (0,1,7),false,(103587/250000)⟩, ⟨areaIndex (0,1,8),true,(73023/200000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(55357/500000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(210283/500000)⟩,
   ⟨areaIndex (0,2,3),false,(205353/250000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(73813/200000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(40511/250000)⟩,
   ⟨areaIndex (0,2,7),false,(474073/1000000)⟩, ⟨areaIndex (0,2,8),true,(21691/50000)⟩, ⟨areaIndex (0,2,8),false,(761023/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(50773/500000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(13459/50000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,3,5),true,(38583/125000)⟩, ⟨areaIndex (0,3,5),false,(6703/8000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(190509/500000)⟩, ⟨areaIndex (0,3,8),true,(210149/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(159793/250000)⟩, ⟨areaIndex (0,3,9),true,(168939/500000)⟩, ⟨areaIndex (0,3,9),false,(784111/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73813/200000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(19537/100000)⟩,
   ⟨areaIndex (0,4,7),false,(483017/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(15873/50000)⟩,
   ⟨areaIndex (0,4,9),true,(56757/125000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(92137/500000)⟩,
   ⟨areaIndex (0,5,7),false,(244417/500000)⟩, ⟨areaIndex (0,5,8),true,(183239/1000000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(58017/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(130409/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(198281/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(90159/200000)⟩,
   ⟨areaIndex (0,8,9),true,(316409/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(1769/15625)⟩, ⟨areaIndex (1,2,4),false,(184717/250000)⟩,
   ⟨areaIndex (1,2,5),true,(123339/1000000)⟩, ⟨areaIndex (1,2,5),false,(738923/1000000)⟩, ⟨areaIndex (1,2,7),true,(2973/31250)⟩,
   ⟨areaIndex (1,2,7),false,(223961/500000)⟩, ⟨areaIndex (1,2,8),true,(104491/1000000)⟩, ⟨areaIndex (1,2,8),false,(582271/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,3,5),true,(112073/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(125039/1000000)⟩, ⟨areaIndex (1,3,7),false,(131799/250000)⟩, ⟨areaIndex (1,3,8),true,(25939/125000)⟩,
   ⟨areaIndex (1,3,8),false,(740937/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(350757/500000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(9423/62500)⟩,
   ⟨areaIndex (1,4,7),false,(19841/50000)⟩, ⟨areaIndex (1,4,8),true,(74033/500000)⟩, ⟨areaIndex (1,4,8),false,(431933/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(85989/500000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(7661/62500)⟩,
   ⟨areaIndex (1,5,7),false,(383637/1000000)⟩, ⟨areaIndex (1,5,8),true,(355029/1000000)⟩, ⟨areaIndex (1,5,8),false,(32027/50000)⟩,
   ⟨areaIndex (1,5,9),true,(201003/1000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(241177/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(264987/500000)⟩,
   ⟨areaIndex (1,8,9),true,(13599/100000)⟩, ⟨areaIndex (1,8,9),false,(394865376041/500000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(139661/500000)⟩, ⟨areaIndex (2,3,5),true,(459373/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(33161/200000)⟩, ⟨areaIndex (2,3,7),false,(390471/1000000)⟩, ⟨areaIndex (2,3,8),true,(195503/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(236121/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(360339/500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(212193/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(88281/200000)⟩, ⟨areaIndex (2,4,8),true,(84781/500000)⟩, ⟨areaIndex (2,4,8),false,(110969/250000)⟩,
   ⟨areaIndex (2,4,9),true,(28611/250000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(80553/250000)⟩, ⟨areaIndex (2,5,8),true,(344701/1000000)⟩, ⟨areaIndex (2,5,8),false,(123803/200000)⟩,
   ⟨areaIndex (2,5,9),true,(130817/1000000)⟩, ⟨areaIndex (2,5,9),false,(179061/250000)⟩, ⟨areaIndex (2,7,8),true,(4489/40000)⟩,
   ⟨areaIndex (2,7,8),false,(273063/1000000)⟩, ⟨areaIndex (2,7,9),true,(6403/62500)⟩, ⟨areaIndex (2,7,9),false,(48863/125000)⟩,
   ⟨areaIndex (2,8,9),true,(55179/500000)⟩, ⟨areaIndex (2,8,9),false,(240139/500000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(540627/1000000)⟩, ⟨areaIndex (3,4,7),true,(132457/1000000)⟩, ⟨areaIndex (3,4,7),false,(380691/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(150837/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(2007/10000)⟩, ⟨areaIndex (3,5,7),false,(88393/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(325653/1000000)⟩, ⟨areaIndex (3,5,9),true,(12281/50000)⟩,
   ⟨areaIndex (3,5,9),false,(19847/25000)⟩, ⟨areaIndex (3,7,8),true,(115211/1000000)⟩, ⟨areaIndex (3,7,8),false,(88473/250000)⟩,
   ⟨areaIndex (3,7,9),true,(6077/40000)⟩, ⟨areaIndex (3,7,9),false,(510911/1000000)⟩, ⟨areaIndex (3,8,9),true,(140643/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(260881/500000)⟩, ⟨areaIndex (4,5,7),true,(86793/250000)⟩, ⟨areaIndex (4,5,7),false,(9006/15625)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(167527/500000)⟩, ⟨areaIndex (4,5,9),true,(37619/100000)⟩,
   ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(25417/250000)⟩, ⟨areaIndex (4,7,8),false,(262563/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(165987/1000000)⟩, ⟨areaIndex (4,7,9),false,(543169/1000000)⟩, ⟨areaIndex (4,8,9),true,(12439/125000)⟩,
   ⟨areaIndex (4,8,9),false,(457311/1000000)⟩, ⟨areaIndex (5,7,8),true,(69831/500000)⟩, ⟨areaIndex (5,7,8),false,(95429/250000)⟩,
   ⟨areaIndex (5,8,9),true,(36749/200000)⟩, ⟨areaIndex (5,8,9),false,(144733/250000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(1147/2500)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmmStage0
