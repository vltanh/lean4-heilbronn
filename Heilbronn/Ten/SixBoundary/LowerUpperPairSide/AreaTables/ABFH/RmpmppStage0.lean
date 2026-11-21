module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmppStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (137731587/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (1,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 1 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 2 1 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 7 2 3 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 2 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 7 0 1 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 2 3 5 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 0 1 2 4

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 1 2 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 1 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,4,5)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,1,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,1,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 1 4 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 5 1 4 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 3 5 2 4 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 0 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,1,4,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,4,7,8)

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

def relation61 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 4 1 2 5 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,2,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,4,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,5,7)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,3,4)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,2,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,2,3) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 0 8 2 3 4 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 4 2 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 7 0 2 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 8 2 3 5 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 3 8 0 2 5 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 4 8 2 3 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 7 9 0 2 3 4

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,7,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,3,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,2,3,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,2,5,7)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,3,5,7)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,4,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,5,7,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,2,4,7)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,5,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,3,5,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,4,5,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms90 : SignedPoly := [((1),[(1,3,4),(1,3,7)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(3,4,7)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 8) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hs,
   clause90_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 72, 49],⟨areaIndex (0,4,7),false,(649583/1000000)⟩⟩, .regular ⟨.polynomial 1,[17, 62, 41],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 51, 49],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 43, 30],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[79, 66, 78, 72, 20],⟨areaIndex (0,1,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[79, 51, 0, 53, 24],⟨areaIndex (1,4,7),true,(116169/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[81, 45, 76, 60, 21],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 7,[77, 49, 74, 51, 24],⟨areaIndex (2,4,9),true,(108503/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 50, 62, 51, 9],⟨areaIndex (1,2,3),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 9,[80, 41, 75, 51, 15],⟨areaIndex (0,3,9),true,(92663/500000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 42, 52, 45, 16],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 11,[81, 5, 73, 4, 32],⟨areaIndex (2,4,7),true,(6631/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(6631/50000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (0,3,9),true,(92663/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101017/1000000)⟩, ⟨areaIndex (2,4,9),true,(108503/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (1,4,7),true,(116169/1000000)⟩, ⟨areaIndex (0,1,7),true,(25661/250000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(649583/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[86, 37, 73, 6, 11],⟨areaIndex (1,4,8),true,(11599/100000)⟩⟩, .regular ⟨.polynomial 13,[83, 38, 74, 1, 12],⟨areaIndex (2,4,8),true,(59173/500000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 45, 51, 49, 19],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩, .regular ⟨.polynomial 15,[43, 90, 53, 89, 3, 88, 18],⟨areaIndex (0,1,7),true,(58317/500000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 91, 62, 86, 3, 84, 14],⟨areaIndex (1,4,7),true,(120731/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 75, 49, 85, 59, 79, 19],⟨areaIndex (0,3,7),true,(2981/20000)⟩⟩,
   .regular ⟨.polynomial 18,[87, 1, 56, 92, 78, 11, 27],⟨areaIndex (0,2,7),true,(19473/200000)⟩⟩, .regular ⟨.polynomial 19,[89, 65, 81, 74, 0, 6, 38],⟨areaIndex (2,4,7),true,(79797/500000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 57, 53, 77, 7, 63, 23],⟨areaIndex (1,3,8),true,(29437/200000)⟩⟩, .regular ⟨.polynomial 21,[51, 78, 67, 64, 0, 59, 17],⟨areaIndex (1,3,7),true,(62451/500000)⟩⟩,
   .regular ⟨.polynomial 22,[96, 60, 85, 78, 95, 2, 31],⟨areaIndex (0,2,7),true,(49929/500000)⟩⟩, .regular ⟨.polynomial 23,[66, 48, 54, 3, 60, 57, 20],⟨areaIndex (2,3,8),true,(15143/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(15143/100000)⟩, ⟨areaIndex (0,2,7),true,(49929/500000)⟩, ⟨areaIndex (1,3,7),true,(62451/500000)⟩,
   ⟨areaIndex (1,3,8),true,(29437/200000)⟩, ⟨areaIndex (2,4,7),true,(79797/500000)⟩, ⟨areaIndex (0,2,7),true,(19473/200000)⟩,
   ⟨areaIndex (0,3,7),true,(2981/20000)⟩, ⟨areaIndex (1,4,7),true,(120731/1000000)⟩, ⟨areaIndex (0,1,7),true,(58317/500000)⟩,
   ⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (2,4,8),true,(59173/500000)⟩, ⟨areaIndex (1,4,8),true,(11599/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[99, 52, 17, 84, 98, 62, 40],⟨areaIndex (1,5,7),true,(114061/1000000)⟩⟩, .regular ⟨.polynomial 25,[100, 50, 18, 84, 95, 71, 46],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 26,[78, 84, 91, 71, 99, 55, 48],⟨areaIndex (5,7,9),true,(22519/200000)⟩⟩, .regular ⟨.polynomial 27,[11, 9, 5],⟨areaIndex (0,1,3),true,(195293/500000)⟩⟩,
   .regular ⟨.polynomial 28,[102, 48, 37],⟨areaIndex (0,4,5),false,(176683/250000)⟩⟩, .regular ⟨.polynomial 29,[50, 90, 16],⟨areaIndex (0,1,8),false,(626593/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 89, 76],⟨areaIndex (0,1,8),true,(151317/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 89, 67],⟨areaIndex (0,2,9),true,(142929/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 78, 56],⟨areaIndex (1,5,8),true,(300061/1000000)⟩⟩, .regular ⟨.polynomial 33,[71, 7, 57],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩,
   .regular ⟨.polynomial 34,[72, 70, 7],⟨areaIndex (2,5,9),true,(59719/200000)⟩⟩, .regular ⟨.polynomial 35,[20, 60, 59],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (2,5,9),true,(59719/200000)⟩, ⟨areaIndex (2,5,8),true,(142819/500000)⟩,
   ⟨areaIndex (1,5,8),true,(300061/1000000)⟩, ⟨areaIndex (0,2,9),true,(142929/500000)⟩, ⟨areaIndex (0,1,8),true,(151317/500000)⟩,
   ⟨areaIndex (0,1,8),false,(626593/1000000)⟩, ⟨areaIndex (0,4,5),false,(176683/250000)⟩, ⟨areaIndex (0,1,3),true,(195293/500000)⟩,
   ⟨areaIndex (5,7,9),true,(22519/200000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (1,5,7),true,(114061/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[27],⟨areaIndex (1,2,5),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 37,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[59, 25, 99, 7, 58, 9],⟨areaIndex (0,5,8),false,(587751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[60, 26, 100, 8, 112, 48],⟨areaIndex (1,5,8),false,(324087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[61, 27, 101, 9, 8, 94, 32],⟨areaIndex (2,8,9),true,(62693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[62, 28, 102, 10, 31, 92, 73],⟨areaIndex (3,8,9),true,(13227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[12, 88, 101, 26, 62, 3],⟨areaIndex (0,5,7),false,(98067/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[13, 89, 102, 27, 117, 30],⟨areaIndex (1,4,7),true,(24919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[14, 90, 103, 28, 114, 37, 30],⟨areaIndex (2,4,7),true,(197049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[15, 91, 104, 29, 13, 99, 4],⟨areaIndex (2,7,9),true,(31913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[62, 1, 108, 23, 62],⟨areaIndex (0,4,7),false,(58467/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[62, 1, 105, 24, 111, 23, 5],⟨areaIndex (3,7,8),true,(102927/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(102927/1000000)⟩, ⟨areaIndex (0,4,7),false,(58467/100000)⟩, ⟨areaIndex (2,7,9),true,(31913/250000)⟩,
   ⟨areaIndex (2,4,7),true,(197049/1000000)⟩, ⟨areaIndex (1,4,7),true,(24919/200000)⟩, ⟨areaIndex (0,5,7),false,(98067/200000)⟩,
   ⟨areaIndex (3,8,9),true,(13227/125000)⟩, ⟨areaIndex (2,8,9),true,(62693/500000)⟩, ⟨areaIndex (1,5,8),false,(324087/500000)⟩,
   ⟨areaIndex (0,5,8),false,(587751/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101017/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[1, 73, 107, 109, 19, 5],⟨areaIndex (0,5,8),false,(69987/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[2, 74, 108, 110, 21, 102, 27],⟨areaIndex (1,3,8),true,(170447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[3, 75, 109, 111, 124, 6],⟨areaIndex (1,4,8),true,(130209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[4, 76, 110, 112, 121, 6],⟨areaIndex (2,4,8),true,(141733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[5, 77, 111, 113, 20, 44, 6],⟨areaIndex (2,8,9),true,(139759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[62, 38, 20, 2, 44, 97, 96],⟨areaIndex (2,3,8),true,(7781/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[14, 78, 100, 29, 74, 5],⟨areaIndex (0,5,7),false,(473717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,3, false⟩,[15, 79, 101, 30, 107, 5],⟨areaIndex (1,3,7),true,(129569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[16, 80, 102, 31, 47, 99, 2],⟨areaIndex (2,3,7),true,(202553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[17, 81, 103, 32, 50, 98, 5],⟨areaIndex (2,4,7),true,(198167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 82, 104, 33, 112, 23, 5],⟨areaIndex (2,7,9),true,(130727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[21, 90, 25, 5, 128, 124],⟨areaIndex (0,5,8),true,(487/5000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(487/5000)⟩, ⟨areaIndex (2,7,9),true,(130727/1000000)⟩, ⟨areaIndex (2,4,7),true,(198167/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(202553/1000000)⟩, ⟨areaIndex (1,3,7),true,(129569/1000000)⟩, ⟨areaIndex (0,5,7),false,(473717/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7781/40000)⟩, ⟨areaIndex (2,8,9),true,(139759/1000000)⟩, ⟨areaIndex (2,4,8),true,(141733/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(130209/1000000)⟩, ⟨areaIndex (1,3,8),true,(170447/1000000)⟩, ⟨areaIndex (0,5,8),false,(69987/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[22, 91, 26, 6, 51, 71],⟨areaIndex (1,3,8),false,(113291/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[23, 92, 27, 7, 102, 96],⟨areaIndex (4,5,8),true,(100447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[65, 26, 100, 4, 137, 136, 135],⟨areaIndex (0,1,7),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[66, 27, 101, 5, 25, 98],⟨areaIndex (3,5,7),false,(298813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[67, 28, 102, 6, 106, 96, 53],⟨areaIndex (3,7,9),true,(6293/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[68, 29, 103, 7, 68],⟨areaIndex (4,5,7),false,(59041/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 90, 91, 4, 37, 11],⟨areaIndex (0,5,8),false,(555767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 91, 92, 5, 120, 119, 11],⟨areaIndex (1,3,8),true,(110497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 92, 93, 6, 118, 24],⟨areaIndex (1,4,8),true,(65257/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 93, 94, 7, 113, 112, 12],⟨areaIndex (2,3,8),true,(223399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 94, 95, 8, 102, 59, 5],⟨areaIndex (3,8,9),true,(121617/1000000)⟩⟩, .regular ⟨.polynomial 38,[45, 96],⟨areaIndex (0,2,4),true,(21859/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(21859/31250)⟩, ⟨areaIndex (3,8,9),true,(121617/1000000)⟩, ⟨areaIndex (2,3,8),true,(223399/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(65257/500000)⟩, ⟨areaIndex (1,3,8),true,(110497/500000)⟩, ⟨areaIndex (0,5,8),false,(555767/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(59041/100000)⟩, ⟨areaIndex (3,7,9),true,(6293/50000)⟩, ⟨areaIndex (3,5,7),false,(298813/500000)⟩,
   ⟨areaIndex (0,1,7),true,(156401/1000000)⟩, ⟨areaIndex (4,5,8),true,(100447/1000000)⟩, ⟨areaIndex (1,3,8),false,(113291/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[118, 24],⟨areaIndex (1,3,5),true,(702777/1000000)⟩⟩, .regular ⟨.polynomial 40,[47, 25],⟨areaIndex (2,3,5),true,(141883/200000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 99],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩, .regular ⟨.polynomial 0,[96, 12, 31],⟨areaIndex (0,4,7),false,(554587/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[97, 13, 138],⟨areaIndex (1,4,7),false,(200091/500000)⟩⟩, .regular ⟨.polynomial 42,[98, 138, 8],⟨areaIndex (0,1,8),false,(612069/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 137, 124],⟨areaIndex (0,1,8),true,(342401/1000000)⟩⟩, .regular ⟨.polynomial 44,[143, 19, 110],⟨areaIndex (0,3,5),true,(1417/5000)⟩⟩,
   .regular ⟨.polynomial 45,[42, 10, 111],⟨areaIndex (2,5,8),false,(590601/1000000)⟩⟩, .regular ⟨.polynomial 46,[119, 22, 54],⟨areaIndex (2,5,9),true,(168161/500000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 107, 106],⟨areaIndex (4,5,7),true,(286447/1000000)⟩⟩, .regular ⟨.polynomial 5,[157, 129, 20, 14, 5],⟨areaIndex (1,4,7),true,(69399/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(69399/500000)⟩, ⟨areaIndex (4,5,7),true,(286447/1000000)⟩, ⟨areaIndex (2,5,9),true,(168161/500000)⟩,
   ⟨areaIndex (2,5,8),false,(590601/1000000)⟩, ⟨areaIndex (0,3,5),true,(1417/5000)⟩, ⟨areaIndex (0,1,8),true,(342401/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(612069/1000000)⟩, ⟨areaIndex (1,4,7),false,(200091/500000)⟩, ⟨areaIndex (0,4,7),false,(554587/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (2,3,5),true,(141883/200000)⟩, ⟨areaIndex (1,3,5),true,(702777/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[159, 76, 12, 138, 99],⟨areaIndex (1,2,4),true,(11111/100000)⟩⟩, .regular ⟨.polynomial 8,[48, 127, 139, 11, 86],⟨areaIndex (1,2,3),true,(4161/40000)⟩⟩,
   .regular ⟨.polynomial 48,[130, 4, 128, 11, 48],⟨areaIndex (2,4,9),true,(57817/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 119, 129, 122, 93],⟨areaIndex (3,5,9),true,(243871/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[162, 113, 149, 4, 12],⟨areaIndex (1,4,8),true,(139653/1000000)⟩⟩, .regular ⟨.polynomial 49,[162, 15, 9, 52, 100],⟨areaIndex (0,2,5),true,(47771/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 121, 56, 125, 52],⟨areaIndex (4,5,8),true,(10101/100000)⟩⟩, .regular ⟨.polynomial 50,[28, 116, 153, 137, 14],⟨areaIndex (0,7,8),true,(1581/15625)⟩⟩,
   .regular ⟨.polynomial 51,[67, 117, 138, 9, 15],⟨areaIndex (5,7,8),true,(3723/40000)⟩⟩, .regular ⟨.polynomial 52,[14, 124, 157, 60, 32],⟨areaIndex (0,5,8),true,(52739/500000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 57, 140, 20, 26, 132, 13],⟨areaIndex (1,3,7),true,(164113/1000000)⟩⟩, .regular ⟨.polynomial 53,[120, 58, 141, 20, 6, 133, 14],⟨areaIndex (1,4,7),true,(148043/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(148043/1000000)⟩, ⟨areaIndex (1,3,7),true,(164113/1000000)⟩, ⟨areaIndex (0,5,8),true,(52739/500000)⟩,
   ⟨areaIndex (5,7,8),true,(3723/40000)⟩, ⟨areaIndex (0,7,8),true,(1581/15625)⟩, ⟨areaIndex (4,5,8),true,(10101/100000)⟩,
   ⟨areaIndex (0,2,5),true,(47771/500000)⟩, ⟨areaIndex (1,4,8),true,(139653/1000000)⟩, ⟨areaIndex (3,5,9),true,(243871/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(57817/500000)⟩, ⟨areaIndex (1,2,3),true,(4161/40000)⟩, ⟨areaIndex (1,2,4),true,(11111/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[170, 134, 159, 152, 169, 38, 105],⟨areaIndex (0,2,7),true,(103927/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 128, 122, 24, 143, 132, 33],⟨areaIndex (1,4,8),true,(146873/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 129, 123, 24, 72, 133, 34],⟨areaIndex (2,4,8),true,(156739/1000000)⟩⟩, .regular ⟨.polynomial 24,[174, 16, 14, 159, 173, 137, 115],⟨areaIndex (1,5,7),true,(115151/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[175, 125, 15, 8, 28, 146, 121],⟨areaIndex (2,7,8),true,(50829/500000)⟩⟩, .regular ⟨.polynomial 56,[27, 159, 21, 42, 11, 36, 118],⟨areaIndex (5,7,9),true,(5117/40000)⟩⟩,
   .regular ⟨.polynomial 57,[123, 39, 6],⟨areaIndex (0,4,7),false,(531139/1000000)⟩⟩, .regular ⟨.polynomial 29,[124, 164, 5],⟨areaIndex (0,1,8),false,(59571/100000)⟩⟩,
   .regular ⟨.polynomial 30,[41, 12, 150],⟨areaIndex (0,1,8),true,(70117/200000)⟩⟩, .regular ⟨.polynomial 31,[8, 163, 46],⟨areaIndex (0,2,9),true,(163827/500000)⟩⟩,
   .regular ⟨.polynomial 58,[170, 12, 137],⟨areaIndex (0,3,5),true,(145739/500000)⟩⟩, .regular ⟨.polynomial 59,[168, 15, 132],⟨areaIndex (0,4,7),true,(17949/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17949/62500)⟩, ⟨areaIndex (0,3,5),true,(145739/500000)⟩, ⟨areaIndex (0,2,9),true,(163827/500000)⟩,
   ⟨areaIndex (0,1,8),true,(70117/200000)⟩, ⟨areaIndex (0,1,8),false,(59571/100000)⟩, ⟨areaIndex (0,4,7),false,(531139/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(5117/40000)⟩, ⟨areaIndex (2,7,8),true,(50829/500000)⟩, ⟨areaIndex (1,5,7),true,(115151/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(156739/1000000)⟩, ⟨areaIndex (1,4,8),true,(146873/1000000)⟩, ⟨areaIndex (0,2,7),true,(103927/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[8, 154, 15],⟨areaIndex (1,5,8),true,(150613/500000)⟩⟩, .regular ⟨.polynomial 33,[147, 8, 16],⟨areaIndex (2,5,8),true,(287733/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[148, 51, 8],⟨areaIndex (2,5,9),true,(87913/250000)⟩⟩, .regular ⟨.polynomial 35,[20, 136, 18],⟨areaIndex (4,5,7),true,(57417/200000)⟩⟩,
   .regular ⟨.polynomial 36,[26],⟨areaIndex (1,2,5),true,(4161/40000)⟩⟩, .regular ⟨.polynomial 60,[38],⟨areaIndex (2,3,4),false,(9391/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[135, 18, 6, 51, 135],⟨areaIndex (1,4,7),false,(195999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[136, 17, 176, 10, 136],⟨areaIndex (1,4,8),false,(195999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[137, 18, 177, 11, 189, 125],⟨areaIndex (1,5,8),false,(306077/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[138, 19, 178, 12, 11, 171, 30],⟨areaIndex (2,8,9),true,(71871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[14, 164, 26, 55, 138, 51],⟨areaIndex (0,5,7),false,(92557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[15, 165, 27, 56, 47, 34, 20],⟨areaIndex (2,4,7),true,(42989/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(42989/200000)⟩, ⟨areaIndex (0,5,7),false,(92557/200000)⟩, ⟨areaIndex (2,8,9),true,(71871/500000)⟩,
   ⟨areaIndex (1,5,8),false,(306077/500000)⟩, ⟨areaIndex (1,4,8),false,(195999/500000)⟩, ⟨areaIndex (1,4,7),false,(195999/500000)⟩,
   ⟨areaIndex (2,3,4),false,(9391/31250)⟩, ⟨areaIndex (1,2,5),true,(4161/40000)⟩, ⟨areaIndex (4,5,7),true,(57417/200000)⟩,
   ⟨areaIndex (2,5,9),true,(87913/250000)⟩, ⟨areaIndex (2,5,8),true,(287733/1000000)⟩, ⟨areaIndex (1,5,8),true,(150613/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[16, 166, 28, 57, 14, 174, 2],⟨areaIndex (2,7,9),true,(28591/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[136, 0, 179, 24, 185, 51, 50],⟨areaIndex (3,7,8),true,(115329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[19, 147, 30, 183, 93, 3],⟨areaIndex (0,5,8),false,(540273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[20, 148, 31, 184, 197, 27],⟨areaIndex (1,4,8),true,(147437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[21, 149, 32, 185, 18, 37, 3],⟨areaIndex (2,8,9),true,(157541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 32, 171, 25, 39, 51, 55],⟨areaIndex (2,3,7),true,(54613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[9, 33, 172, 26, 180, 15, 1],⟨areaIndex (2,7,9),true,(28887/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[89, 158, 17, 57, 41, 138],⟨areaIndex (1,3,8),false,(563859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[90, 159, 18, 58, 53, 163],⟨areaIndex (4,5,8),true,(4049/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[132, 17, 167, 9, 91, 164],⟨areaIndex (3,5,7),false,(145091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[133, 18, 168, 10, 172, 162, 42],⟨areaIndex (3,7,9),true,(25957/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[134, 19, 169, 11, 134],⟨areaIndex (4,5,7),false,(8963/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(8963/15625)⟩, ⟨areaIndex (3,7,9),true,(25957/200000)⟩, ⟨areaIndex (3,5,7),false,(145091/250000)⟩,
   ⟨areaIndex (4,5,8),true,(4049/40000)⟩, ⟨areaIndex (1,3,8),false,(563859/1000000)⟩, ⟨areaIndex (2,7,9),true,(28887/200000)⟩,
   ⟨areaIndex (2,3,7),true,(54613/250000)⟩, ⟨areaIndex (2,8,9),true,(157541/1000000)⟩, ⟨areaIndex (1,4,8),true,(147437/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(540273/1000000)⟩, ⟨areaIndex (3,7,8),true,(115329/1000000)⟩, ⟨areaIndex (2,7,9),true,(28591/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 39, 157, 3, 185, 59, 37],⟨areaIndex (1,3,8),true,(239167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 40, 158, 4, 177, 59, 7],⟨areaIndex (2,3,8),true,(14493/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 41, 159, 5, 47, 23, 7],⟨areaIndex (2,8,9),true,(7949/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 42, 160, 6, 167, 47, 4],⟨areaIndex (3,8,9),true,(123951/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 161],⟨areaIndex (0,2,4),true,(175377/250000)⟩⟩, .regular ⟨.polynomial 39,[183, 15],⟨areaIndex (1,3,5),true,(715179/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 16],⟨areaIndex (2,3,5),true,(723837/1000000)⟩⟩, .regular ⟨.polynomial 41,[38, 164],⟨areaIndex (2,4,5),true,(175377/250000)⟩⟩,
   .regular ⟨.polynomial 45,[102, 6, 171],⟨areaIndex (2,5,8),false,(18191/31250)⟩⟩, .regular ⟨.polynomial 46,[179, 14, 39],⟨areaIndex (2,5,9),true,(4567/12500)⟩⟩,
   .regular ⟨.polynomial 6,[217, 55, 5, 196, 157],⟨areaIndex (1,2,4),true,(112369/1000000)⟩⟩, .regular ⟨.polynomial 8,[30, 185, 197, 4, 144],⟨areaIndex (1,2,3),true,(53131/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(53131/500000)⟩, ⟨areaIndex (1,2,4),true,(112369/1000000)⟩, ⟨areaIndex (2,5,9),true,(4567/12500)⟩,
   ⟨areaIndex (2,5,8),false,(18191/31250)⟩, ⟨areaIndex (2,4,5),true,(175377/250000)⟩, ⟨areaIndex (2,3,5),true,(723837/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(715179/1000000)⟩, ⟨areaIndex (0,2,4),true,(175377/250000)⟩, ⟨areaIndex (3,8,9),true,(123951/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(7949/50000)⟩, ⟨areaIndex (2,3,8),true,(14493/62500)⟩, ⟨areaIndex (1,3,8),true,(239167/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[188, 2, 186, 4, 106],⟨areaIndex (2,4,9),true,(119633/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 177, 187, 180, 31],⟨areaIndex (3,5,9),true,(63197/250000)⟩⟩,
   .regular ⟨.polynomial 49,[219, 7, 39, 33, 157],⟨areaIndex (0,2,5),true,(98607/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 178, 37, 182, 109],⟨areaIndex (4,5,8),true,(12679/125000)⟩⟩,
   .regular ⟨.polynomial 50,[85, 173, 40, 194, 33],⟨areaIndex (0,7,8),true,(52619/500000)⟩⟩, .regular ⟨.polynomial 52,[44, 180, 213, 40, 21],⟨areaIndex (0,5,8),true,(53753/500000)⟩⟩,
   .regular ⟨.polynomial 61,[41, 175, 196, 2, 34],⟨areaIndex (5,7,8),true,(95529/1000000)⟩⟩, .regular ⟨.polynomial 62,[38, 43, 189, 225, 207, 214, 167],⟨areaIndex (1,5,7),true,(11691/100000)⟩⟩,
   .regular ⟨.polynomial 21,[30, 39, 198, 13, 19, 190, 11],⟨areaIndex (1,3,7),true,(87231/500000)⟩⟩, .regular ⟨.polynomial 53,[178, 40, 199, 13, 29, 191, 12],⟨areaIndex (1,4,7),true,(152249/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[228, 192, 217, 210, 227, 34, 163],⟨areaIndex (0,2,7),true,(105697/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 186, 180, 17, 201, 190, 25],⟨areaIndex (1,4,8),true,(153903/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(153903/1000000)⟩, ⟨areaIndex (0,2,7),true,(105697/1000000)⟩, ⟨areaIndex (1,4,7),true,(152249/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(87231/500000)⟩, ⟨areaIndex (1,5,7),true,(11691/100000)⟩, ⟨areaIndex (5,7,8),true,(95529/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(53753/500000)⟩, ⟨areaIndex (0,7,8),true,(52619/500000)⟩, ⟨areaIndex (4,5,8),true,(12679/125000)⟩,
   ⟨areaIndex (0,2,5),true,(98607/1000000)⟩, ⟨areaIndex (3,5,9),true,(63197/250000)⟩, ⟨areaIndex (2,4,9),true,(119633/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[36, 187, 181, 17, 55, 191, 26],⟨areaIndex (2,4,8),true,(41681/250000)⟩⟩, .regular ⟨.polynomial 25,[232, 182, 14, 8, 20, 203, 178],⟨areaIndex (2,7,8),true,(5129/50000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 216, 51, 31, 11, 27, 175],⟨areaIndex (5,7,9),true,(33973/250000)⟩⟩, .regular ⟨.polynomial 57,[180, 96, 5],⟨areaIndex (0,4,7),false,(526933/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 221, 4],⟨areaIndex (0,1,8),false,(14717/25000)⟩⟩, .regular ⟨.polynomial 30,[98, 12, 207],⟨areaIndex (0,1,8),true,(354639/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 220, 35],⟨areaIndex (0,2,9),true,(85783/250000)⟩⟩, .regular ⟨.polynomial 58,[227, 13, 194],⟨areaIndex (0,3,5),true,(146753/500000)⟩⟩,
   .regular ⟨.polynomial 59,[225, 15, 189],⟨areaIndex (0,4,7),true,(145619/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 211, 14],⟨areaIndex (1,5,8),true,(305439/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[204, 8, 15],⟨areaIndex (2,5,8),true,(291109/1000000)⟩⟩, .regular ⟨.polynomial 34,[205, 40, 8],⟨areaIndex (2,5,9),true,(373327/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(373327/1000000)⟩, ⟨areaIndex (2,5,8),true,(291109/1000000)⟩, ⟨areaIndex (1,5,8),true,(305439/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(145619/500000)⟩, ⟨areaIndex (0,3,5),true,(146753/500000)⟩, ⟨areaIndex (0,2,9),true,(85783/250000)⟩,
   ⟨areaIndex (0,1,8),true,(354639/1000000)⟩, ⟨areaIndex (0,1,8),false,(14717/25000)⟩, ⟨areaIndex (0,4,7),false,(526933/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(33973/250000)⟩, ⟨areaIndex (2,7,8),true,(5129/50000)⟩, ⟨areaIndex (2,4,8),true,(41681/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[20, 193, 17],⟨areaIndex (4,5,7),true,(289961/1000000)⟩⟩, .regular ⟨.polynomial 36,[25],⟨areaIndex (1,2,5),true,(53131/500000)⟩⟩,
   .regular ⟨.polynomial 60,[30],⟨areaIndex (2,3,4),false,(74623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[192, 17, 6, 108, 192],⟨areaIndex (1,4,7),false,(48493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[193, 16, 233, 10, 193],⟨areaIndex (1,4,8),false,(48493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[194, 17, 234, 11, 246, 182],⟨areaIndex (1,5,8),false,(120791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[13, 220, 25, 111, 194, 51],⟨areaIndex (0,5,7),false,(225573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[14, 221, 26, 112, 38, 32, 18],⟨areaIndex (2,4,7),true,(109941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[15, 222, 27, 113, 13, 230, 41],⟨areaIndex (2,7,9),true,(30009/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[192, 0, 235, 22, 241, 43, 41],⟨areaIndex (3,7,8),true,(14617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[18, 203, 29, 239, 149, 3],⟨areaIndex (0,5,8),false,(53689/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[5, 28, 225, 27, 35, 40, 45],⟨areaIndex (2,3,7),true,(225677/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(225677/1000000)⟩, ⟨areaIndex (0,5,8),false,(53689/100000)⟩, ⟨areaIndex (3,7,8),true,(14617/125000)⟩,
   ⟨areaIndex (2,7,9),true,(30009/200000)⟩, ⟨areaIndex (2,4,7),true,(109941/500000)⟩, ⟨areaIndex (0,5,7),false,(225573/500000)⟩,
   ⟨areaIndex (1,5,8),false,(120791/200000)⟩, ⟨areaIndex (1,4,8),false,(48493/125000)⟩, ⟨areaIndex (1,4,7),false,(48493/125000)⟩,
   ⟨areaIndex (2,3,4),false,(74623/250000)⟩, ⟨areaIndex (1,2,5),true,(53131/500000)⟩, ⟨areaIndex (4,5,7),true,(289961/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[142, 211, 13, 46, 36, 191],⟨areaIndex (1,3,8),false,(69993/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[143, 212, 14, 47, 41, 216],⟨areaIndex (4,5,8),true,(50889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[185, 13, 220, 6, 144, 217],⟨areaIndex (3,5,7),false,(115057/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[186, 14, 221, 7, 225, 215, 37],⟨areaIndex (3,7,9),true,(66427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[187, 15, 222, 8, 187],⟨areaIndex (4,5,7),false,(113739/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 34, 210, 3, 238, 47, 32],⟨areaIndex (1,3,8),true,(121939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 35, 211, 4, 230, 47, 6],⟨areaIndex (2,3,8),true,(118311/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 36, 212, 5, 42, 19, 10],⟨areaIndex (2,8,9),true,(83281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 37, 213, 6, 220, 42, 4],⟨areaIndex (3,8,9),true,(126263/1000000)⟩⟩, .regular ⟨.polynomial 38,[31, 214],⟨areaIndex (0,2,4),true,(70243/100000)⟩⟩,
   .regular ⟨.polynomial 39,[236, 12],⟨areaIndex (1,3,5),true,(358393/500000)⟩⟩, .regular ⟨.polynomial 40,[33, 13],⟨areaIndex (2,3,5),true,(363183/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(363183/500000)⟩, ⟨areaIndex (1,3,5),true,(358393/500000)⟩, ⟨areaIndex (0,2,4),true,(70243/100000)⟩,
   ⟨areaIndex (3,8,9),true,(126263/1000000)⟩, ⟨areaIndex (2,8,9),true,(83281/500000)⟩, ⟨areaIndex (2,3,8),true,(118311/500000)⟩,
   ⟨areaIndex (1,3,8),true,(121939/500000)⟩, ⟨areaIndex (4,5,7),false,(113739/200000)⟩, ⟨areaIndex (3,7,9),true,(66427/500000)⟩,
   ⟨areaIndex (3,5,7),false,(115057/200000)⟩, ⟨areaIndex (4,5,8),true,(50889/500000)⟩, ⟨areaIndex (1,3,8),false,(69993/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[34, 217],⟨areaIndex (2,4,5),true,(70243/100000)⟩⟩, .regular ⟨.polynomial 63,[38, 251, 16],⟨areaIndex (0,2,9),true,(174371/500000)⟩⟩,
   .regular ⟨.polynomial 45,[156, 7, 225],⟨areaIndex (2,5,8),false,(288689/500000)⟩⟩, .regular ⟨.polynomial 46,[233, 18, 36],⟨areaIndex (2,5,9),true,(378937/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[271, 51, 6, 250, 211],⟨areaIndex (1,2,4),true,(22609/200000)⟩⟩, .regular ⟨.polynomial 8,[27, 239, 251, 5, 198],⟨areaIndex (1,2,3),true,(53437/500000)⟩⟩,
   .regular ⟨.polynomial 48,[242, 2, 240, 5, 160],⟨areaIndex (2,4,9),true,(243/2000)⟩⟩, .regular ⟨.polynomial 10,[7, 231, 241, 234, 28],⟨areaIndex (3,5,9),true,(127643/500000)⟩⟩,
   .regular ⟨.polynomial 49,[273, 8, 36, 30, 211],⟨areaIndex (0,2,5),true,(2493/25000)⟩⟩, .regular ⟨.polynomial 14,[8, 232, 34, 236, 163],⟨areaIndex (4,5,8),true,(101873/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[139, 227, 37, 248, 30],⟨areaIndex (0,7,8),true,(10731/100000)⟩⟩, .regular ⟨.polynomial 52,[41, 234, 267, 37, 22],⟨areaIndex (0,5,8),true,(109631/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(109631/1000000)⟩, ⟨areaIndex (0,7,8),true,(10731/100000)⟩, ⟨areaIndex (4,5,8),true,(101873/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(2493/25000)⟩, ⟨areaIndex (3,5,9),true,(127643/500000)⟩, ⟨areaIndex (2,4,9),true,(243/2000)⟩,
   ⟨areaIndex (1,2,3),true,(53437/500000)⟩, ⟨areaIndex (1,2,4),true,(22609/200000)⟩, ⟨areaIndex (2,5,9),true,(378937/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(288689/500000)⟩, ⟨areaIndex (0,2,9),true,(174371/500000)⟩, ⟨areaIndex (2,4,5),true,(70243/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 61,[38, 229, 250, 2, 31],⟨areaIndex (5,7,8),true,(97643/1000000)⟩⟩, .regular ⟨.polynomial 62,[35, 40, 243, 279, 261, 268, 221],⟨areaIndex (1,5,7),true,(118127/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 36, 252, 14, 20, 244, 11],⟨areaIndex (1,3,7),true,(177801/1000000)⟩⟩, .regular ⟨.polynomial 53,[232, 37, 253, 14, 51, 245, 12],⟨areaIndex (1,4,7),true,(19381/125000)⟩⟩,
   .regular ⟨.polynomial 22,[282, 246, 271, 264, 281, 32, 217],⟨areaIndex (0,2,7),true,(53109/500000)⟩⟩, .regular ⟨.polynomial 54,[1, 240, 234, 18, 255, 244, 26],⟨areaIndex (1,4,8),true,(77987/500000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 241, 235, 18, 52, 245, 27],⟨areaIndex (2,4,8),true,(10597/62500)⟩⟩, .regular ⟨.polynomial 25,[286, 236, 14, 8, 21, 257, 232],⟨areaIndex (2,7,8),true,(12881/125000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 270, 48, 35, 11, 28, 229],⟨areaIndex (5,7,9),true,(138811/1000000)⟩⟩, .regular ⟨.polynomial 57,[234, 150, 5],⟨areaIndex (0,4,7),false,(262067/500000)⟩⟩,
   .regular ⟨.polynomial 29,[235, 275, 4],⟨areaIndex (0,1,8),false,(586609/1000000)⟩⟩, .regular ⟨.polynomial 30,[152, 12, 261],⟨areaIndex (0,1,8),true,(356711/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(356711/1000000)⟩, ⟨areaIndex (0,1,8),false,(586609/1000000)⟩, ⟨areaIndex (0,4,7),false,(262067/500000)⟩,
   ⟨areaIndex (5,7,9),true,(138811/1000000)⟩, ⟨areaIndex (2,7,8),true,(12881/125000)⟩, ⟨areaIndex (2,4,8),true,(10597/62500)⟩,
   ⟨areaIndex (1,4,8),true,(77987/500000)⟩, ⟨areaIndex (0,2,7),true,(53109/500000)⟩, ⟨areaIndex (1,4,7),true,(19381/125000)⟩,
   ⟨areaIndex (1,3,7),true,(177801/1000000)⟩, ⟨areaIndex (1,5,7),true,(118127/1000000)⟩, ⟨areaIndex (5,7,8),true,(97643/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 64,[232, 22, 218],⟨areaIndex (0,4,9),false,(167767/200000)⟩⟩, .regular ⟨.polynomial 31,[8, 275, 40],⟨areaIndex (0,2,9),true,(349263/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[282, 14, 249],⟨areaIndex (0,3,5),true,(295631/1000000)⟩⟩, .regular ⟨.polynomial 59,[280, 16, 244],⟨areaIndex (0,4,7),true,(29331/100000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 266, 15],⟨areaIndex (1,5,8),true,(30877/100000)⟩⟩, .regular ⟨.polynomial 33,[259, 9, 16],⟨areaIndex (2,5,8),true,(293691/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[260, 45, 9],⟨areaIndex (2,5,9),true,(11933/31250)⟩⟩, .regular ⟨.polynomial 35,[21, 248, 18],⟨areaIndex (4,5,7),true,(73129/250000)⟩⟩,
   .regular ⟨.polynomial 36,[26],⟨areaIndex (1,2,5),true,(53437/500000)⟩⟩, .regular ⟨.polynomial 60,[32],⟨areaIndex (2,3,4),false,(29757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[247, 18, 6, 163, 247],⟨areaIndex (1,4,7),false,(24117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[248, 17, 288, 11, 248],⟨areaIndex (1,4,8),false,(24117/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(24117/62500)⟩, ⟨areaIndex (1,4,7),false,(24117/62500)⟩, ⟨areaIndex (2,3,4),false,(29757/100000)⟩,
   ⟨areaIndex (1,2,5),true,(53437/500000)⟩, ⟨areaIndex (4,5,7),true,(73129/250000)⟩, ⟨areaIndex (2,5,9),true,(11933/31250)⟩,
   ⟨areaIndex (2,5,8),true,(293691/1000000)⟩, ⟨areaIndex (1,5,8),true,(30877/100000)⟩, ⟨areaIndex (0,4,7),true,(29331/100000)⟩,
   ⟨areaIndex (0,3,5),true,(295631/1000000)⟩, ⟨areaIndex (0,2,9),true,(349263/1000000)⟩, ⟨areaIndex (0,4,9),false,(167767/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[249, 18, 289, 12, 301, 237],⟨areaIndex (1,5,8),false,(601539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[14, 275, 26, 166, 249, 50],⟨areaIndex (0,5,7),false,(448529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[15, 276, 27, 167, 40, 33, 19],⟨areaIndex (2,4,7),true,(4431/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[16, 277, 28, 168, 13, 285, 43],⟨areaIndex (2,7,9),true,(3831/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[247, 0, 290, 23, 296, 45, 43],⟨areaIndex (3,7,8),true,(58987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[19, 258, 30, 294, 204, 3],⟨areaIndex (0,5,8),false,(535519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[5, 29, 280, 28, 36, 42, 47],⟨areaIndex (2,3,7),true,(7129/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[197, 266, 13, 48, 37, 246],⟨areaIndex (1,3,8),false,(557063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[198, 267, 14, 49, 43, 271],⟨areaIndex (4,5,8),true,(51069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[240, 13, 275, 6, 199, 272],⟨areaIndex (3,5,7),false,(573569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[241, 14, 276, 7, 280, 270, 38],⟨areaIndex (3,7,9),true,(16723/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[242, 15, 277, 8, 242],⟨areaIndex (4,5,7),false,(567027/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(567027/1000000)⟩, ⟨areaIndex (3,7,9),true,(16723/125000)⟩, ⟨areaIndex (3,5,7),false,(573569/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(51069/500000)⟩, ⟨areaIndex (1,3,8),false,(557063/1000000)⟩, ⟨areaIndex (2,3,7),true,(7129/31250)⟩,
   ⟨areaIndex (0,5,8),false,(535519/1000000)⟩, ⟨areaIndex (3,7,8),true,(58987/500000)⟩, ⟨areaIndex (2,7,9),true,(3831/25000)⟩,
   ⟨areaIndex (2,4,7),true,(4431/20000)⟩, ⟨areaIndex (0,5,7),false,(448529/1000000)⟩, ⟨areaIndex (1,5,8),false,(601539/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 35, 265, 3, 293, 49, 33],⟨areaIndex (1,3,8),true,(245051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 36, 266, 4, 285, 49, 6],⟨areaIndex (2,3,8),true,(118947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 37, 267, 5, 43, 19, 10],⟨areaIndex (2,8,9),true,(169919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 38, 268, 6, 275, 43, 4],⟨areaIndex (3,8,9),true,(126963/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 269],⟨areaIndex (0,2,4),true,(351449/500000)⟩⟩, .regular ⟨.polynomial 39,[291, 12],⟨areaIndex (1,3,5),true,(11216/15625)⟩⟩,
   .regular ⟨.polynomial 40,[34, 13],⟨areaIndex (2,3,5),true,(11373/15625)⟩⟩, .regular ⟨.polynomial 41,[35, 272],⟨areaIndex (2,4,5),true,(351449/500000)⟩⟩,
   .regular ⟨.polynomial 63,[39, 306, 16],⟨areaIndex (0,2,9),true,(176229/500000)⟩⟩, .regular ⟨.polynomial 45,[211, 7, 280],⟨areaIndex (2,5,8),false,(288053/500000)⟩⟩,
   .regular ⟨.polynomial 46,[288, 18, 37],⟨areaIndex (2,5,9),true,(385051/1000000)⟩⟩, .regular ⟨.polynomial 6,[326, 52, 6, 305, 266],⟨areaIndex (1,2,4),true,(56683/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(56683/500000)⟩, ⟨areaIndex (2,5,9),true,(385051/1000000)⟩, ⟨areaIndex (2,5,8),false,(288053/500000)⟩,
   ⟨areaIndex (0,2,9),true,(176229/500000)⟩, ⟨areaIndex (2,4,5),true,(351449/500000)⟩, ⟨areaIndex (2,3,5),true,(11373/15625)⟩,
   ⟨areaIndex (1,3,5),true,(11216/15625)⟩, ⟨areaIndex (0,2,4),true,(351449/500000)⟩, ⟨areaIndex (3,8,9),true,(126963/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(169919/1000000)⟩, ⟨areaIndex (2,3,8),true,(118947/500000)⟩, ⟨areaIndex (1,3,8),true,(245051/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[27, 294, 306, 5, 253],⟨areaIndex (1,2,3),true,(53573/500000)⟩⟩, .regular ⟨.polynomial 48,[297, 2, 295, 5, 215],⟨areaIndex (2,4,9),true,(61173/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 286, 296, 289, 28],⟨areaIndex (3,5,9),true,(64137/250000)⟩⟩, .regular ⟨.polynomial 65,[10, 287, 321, 1, 38],⟨areaIndex (2,3,4),true,(118621/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[329, 9, 37, 31, 267],⟨areaIndex (0,2,5),true,(100273/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 288, 35, 292, 219],⟨areaIndex (4,5,8),true,(51093/500000)⟩⟩,
   .regular ⟨.polynomial 50,[195, 283, 38, 304, 31],⟨areaIndex (0,7,8),true,(54193/500000)⟩⟩, .regular ⟨.polynomial 52,[43, 290, 323, 38, 23],⟨areaIndex (0,5,8),true,(1111/10000)⟩⟩,
   .regular ⟨.polynomial 61,[39, 285, 306, 2, 32],⟨areaIndex (5,7,8),true,(19809/200000)⟩⟩, .regular ⟨.polynomial 62,[36, 41, 299, 335, 317, 324, 277],⟨areaIndex (1,5,7),true,(5929/50000)⟩⟩,
   .regular ⟨.polynomial 21,[29, 37, 308, 15, 21, 300, 12],⟨areaIndex (1,3,7),true,(178943/1000000)⟩⟩, .regular ⟨.polynomial 53,[288, 38, 309, 15, 53, 301, 13],⟨areaIndex (1,4,7),true,(155899/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(155899/1000000)⟩, ⟨areaIndex (1,3,7),true,(178943/1000000)⟩, ⟨areaIndex (1,5,7),true,(5929/50000)⟩,
   ⟨areaIndex (5,7,8),true,(19809/200000)⟩, ⟨areaIndex (0,5,8),true,(1111/10000)⟩, ⟨areaIndex (0,7,8),true,(54193/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51093/500000)⟩, ⟨areaIndex (0,2,5),true,(100273/1000000)⟩, ⟨areaIndex (2,3,4),true,(118621/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(64137/250000)⟩, ⟨areaIndex (2,4,9),true,(61173/500000)⟩, ⟨areaIndex (1,2,3),true,(53573/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 22,[338, 302, 327, 320, 337, 33, 273],⟨areaIndex (0,2,7),true,(53197/500000)⟩⟩, .regular ⟨.polynomial 54,[1, 296, 290, 19, 311, 300, 27],⟨areaIndex (1,4,8),true,(156747/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[35, 297, 291, 19, 54, 301, 28],⟨areaIndex (2,4,8),true,(3413/20000)⟩⟩, .regular ⟨.polynomial 25,[342, 292, 15, 8, 22, 313, 288],⟨areaIndex (2,7,8),true,(12911/125000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 326, 49, 36, 11, 29, 285],⟨areaIndex (5,7,9),true,(140557/1000000)⟩⟩, .regular ⟨.polynomial 57,[290, 206, 5],⟨areaIndex (0,4,7),false,(523283/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[291, 331, 4],⟨areaIndex (0,1,8),false,(146459/250000)⟩⟩, .regular ⟨.polynomial 30,[208, 12, 317],⟨areaIndex (0,1,8),true,(357787/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[288, 23, 274],⟨areaIndex (0,4,9),false,(835119/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 331, 41],⟨areaIndex (0,2,9),true,(176317/500000)⟩⟩,
   .regular ⟨.polynomial 58,[338, 14, 305],⟨areaIndex (0,3,5),true,(2971/10000)⟩⟩, .regular ⟨.polynomial 59,[336, 16, 300],⟨areaIndex (0,4,7),true,(147193/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(147193/500000)⟩, ⟨areaIndex (0,3,5),true,(2971/10000)⟩, ⟨areaIndex (0,2,9),true,(176317/500000)⟩,
   ⟨areaIndex (0,4,9),false,(835119/1000000)⟩, ⟨areaIndex (0,1,8),true,(357787/1000000)⟩, ⟨areaIndex (0,1,8),false,(146459/250000)⟩,
   ⟨areaIndex (0,4,7),false,(523283/1000000)⟩, ⟨areaIndex (5,7,9),true,(140557/1000000)⟩, ⟨areaIndex (2,7,8),true,(12911/125000)⟩,
   ⟨areaIndex (2,4,8),true,(3413/20000)⟩, ⟨areaIndex (1,4,8),true,(156747/1000000)⟩, ⟨areaIndex (0,2,7),true,(53197/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[14, 322, 15],⟨areaIndex (1,5,8),true,(497/1600)⟩⟩, .regular ⟨.polynomial 33,[315, 9, 16],⟨areaIndex (2,5,8),true,(295333/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[316, 46, 9],⟨areaIndex (2,5,9),true,(386797/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 304, 18],⟨areaIndex (4,5,7),true,(294231/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[27],⟨areaIndex (1,2,5),true,(53573/500000)⟩⟩, .regular ⟨.polynomial 60,[25],⟨areaIndex (2,4,5),false,(881379/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[34],⟨areaIndex (2,3,4),false,(148551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[304, 19, 7, 220, 306, 296],⟨areaIndex (1,2,7),false,(239853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[305, 18, 345, 12, 305],⟨areaIndex (1,4,8),false,(96199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[306, 19, 346, 13, 358, 294],⟨areaIndex (1,5,8),false,(600637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[15, 332, 27, 223, 306, 52],⟨areaIndex (0,5,7),false,(11187/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[16, 333, 28, 224, 360, 1],⟨areaIndex (1,5,7),false,(1897/5000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(1897/5000)⟩, ⟨areaIndex (0,5,7),false,(11187/25000)⟩, ⟨areaIndex (1,5,8),false,(600637/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(96199/250000)⟩, ⟨areaIndex (1,2,7),false,(239853/500000)⟩, ⟨areaIndex (2,3,4),false,(148551/500000)⟩,
   ⟨areaIndex (2,4,5),false,(881379/1000000)⟩, ⟨areaIndex (1,2,5),true,(53573/500000)⟩, ⟨areaIndex (4,5,7),true,(294231/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(386797/1000000)⟩, ⟨areaIndex (2,5,8),true,(295333/1000000)⟩, ⟨areaIndex (1,5,8),true,(497/1600)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[17, 334, 29, 225, 43, 36, 21],⟨areaIndex (2,4,7),true,(44449/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[18, 335, 30, 226, 15, 343, 46],⟨areaIndex (2,7,9),true,(154751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[305, 0, 348, 25, 354, 48, 46],⟨areaIndex (3,7,8),true,(29567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[21, 316, 32, 352, 262, 4],⟨areaIndex (0,5,8),false,(267527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 31, 338, 30, 39, 45, 50],⟨areaIndex (2,3,7),true,(229069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[255, 324, 15, 51, 40, 304],⟨areaIndex (1,3,8),false,(277621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[256, 325, 16, 52, 46, 329],⟨areaIndex (4,5,8),true,(51177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 15, 333, 6, 370, 369, 368],⟨areaIndex (0,1,7),true,(31283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 16, 334, 7, 258, 331],⟨areaIndex (3,5,7),false,(572779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 17, 335, 8, 339, 329, 42],⟨areaIndex (3,7,9),true,(134239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 18, 336, 9, 16],⟨areaIndex (4,5,7),false,(283067/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 38, 324, 4, 352, 53, 36],⟨areaIndex (1,3,8),true,(245597/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(245597/1000000)⟩, ⟨areaIndex (4,5,7),false,(283067/500000)⟩, ⟨areaIndex (3,7,9),true,(134239/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(572779/1000000)⟩, ⟨areaIndex (0,1,7),true,(31283/200000)⟩, ⟨areaIndex (4,5,8),true,(51177/500000)⟩,
   ⟨areaIndex (1,3,8),false,(277621/500000)⟩, ⟨areaIndex (2,3,7),true,(229069/1000000)⟩, ⟨areaIndex (0,5,8),false,(267527/500000)⟩,
   ⟨areaIndex (3,7,8),true,(29567/250000)⟩, ⟨areaIndex (2,7,9),true,(154751/1000000)⟩, ⟨areaIndex (2,4,7),true,(44449/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 39, 325, 5, 44, 53, 7],⟨areaIndex (2,3,8),true,(14917/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 40, 326, 6, 47, 22, 11],⟨areaIndex (2,8,9),true,(85823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 41, 327, 7, 334, 47, 4],⟨areaIndex (3,8,9),true,(63661/500000)⟩⟩, .regular ⟨.polynomial 38,[35, 328],⟨areaIndex (0,2,4),true,(351569/500000)⟩⟩,
   .regular ⟨.polynomial 39,[350, 13],⟨areaIndex (1,3,5),true,(359059/500000)⟩⟩, .regular ⟨.polynomial 40,[37, 14],⟨areaIndex (2,3,5),true,(364203/500000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 331],⟨areaIndex (2,4,5),true,(351569/500000)⟩⟩, .regular ⟨.polynomial 0,[328, 11, 31],⟨areaIndex (1,4,7),false,(192391/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 49, 354],⟨areaIndex (0,1,8),true,(357801/1000000)⟩⟩, .regular ⟨.polynomial 63,[44, 367, 19],⟨areaIndex (0,2,9),true,(70829/200000)⟩⟩,
   .regular ⟨.polynomial 45,[272, 9, 341],⟨areaIndex (2,5,8),false,(17979/31250)⟩⟩, .regular ⟨.polynomial 46,[349, 21, 42],⟨areaIndex (2,5,9),true,(97077/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(97077/250000)⟩, ⟨areaIndex (2,5,8),false,(17979/31250)⟩, ⟨areaIndex (0,2,9),true,(70829/200000)⟩,
   ⟨areaIndex (0,1,8),true,(357801/1000000)⟩, ⟨areaIndex (1,4,7),false,(192391/500000)⟩, ⟨areaIndex (2,4,5),true,(351569/500000)⟩,
   ⟨areaIndex (2,3,5),true,(364203/500000)⟩, ⟨areaIndex (1,3,5),true,(359059/500000)⟩, ⟨areaIndex (0,2,4),true,(351569/500000)⟩,
   ⟨areaIndex (3,8,9),true,(63661/500000)⟩, ⟨areaIndex (2,8,9),true,(85823/500000)⟩, ⟨areaIndex (2,3,8),true,(14917/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 6,[387, 58, 8, 366, 327],⟨areaIndex (1,2,4),true,(28379/250000)⟩⟩, .regular ⟨.polynomial 8,[32, 355, 367, 7, 314],⟨areaIndex (1,2,3),true,(107249/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[58, 2, 356, 7, 276],⟨areaIndex (2,4,9),true,(122881/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 347, 357, 350, 32],⟨areaIndex (3,5,9),true,(257119/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 348, 382, 1, 43],⟨areaIndex (2,3,4),true,(23871/200000)⟩⟩, .regular ⟨.polynomial 49,[390, 11, 42, 36, 328],⟨areaIndex (0,2,5),true,(100563/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 349, 40, 353, 280],⟨areaIndex (4,5,8),true,(102379/1000000)⟩⟩, .regular ⟨.polynomial 50,[23, 344, 43, 365, 11],⟨areaIndex (0,7,8),true,(27239/250000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 351, 384, 43, 26],⟨areaIndex (0,5,8),true,(111957/1000000)⟩⟩, .regular ⟨.polynomial 61,[44, 346, 367, 2, 36],⟨areaIndex (5,7,8),true,(99817/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[41, 46, 360, 396, 378, 385, 338],⟨areaIndex (1,5,7),true,(59401/500000)⟩⟩, .regular ⟨.polynomial 21,[32, 42, 369, 17, 23, 361, 12],⟨areaIndex (1,3,7),true,(17947/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(17947/100000)⟩, ⟨areaIndex (1,5,7),true,(59401/500000)⟩, ⟨areaIndex (5,7,8),true,(99817/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(111957/1000000)⟩, ⟨areaIndex (0,7,8),true,(27239/250000)⟩, ⟨areaIndex (4,5,8),true,(102379/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(100563/1000000)⟩, ⟨areaIndex (2,3,4),true,(23871/200000)⟩, ⟨areaIndex (3,5,9),true,(257119/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(122881/1000000)⟩, ⟨areaIndex (1,2,3),true,(107249/1000000)⟩, ⟨areaIndex (1,2,4),true,(28379/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[349, 43, 370, 17, 58, 362, 13],⟨areaIndex (1,4,7),true,(156317/1000000)⟩⟩, .regular ⟨.polynomial 22,[399, 363, 388, 381, 398, 36, 334],⟨areaIndex (0,2,7),true,(26617/250000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 357, 351, 21, 372, 361, 29],⟨areaIndex (1,4,8),true,(78539/500000)⟩⟩, .regular ⟨.polynomial 55,[38, 358, 352, 21, 59, 362, 30],⟨areaIndex (2,4,8),true,(42781/250000)⟩⟩,
   .regular ⟨.polynomial 25,[403, 353, 15, 8, 24, 374, 349],⟨areaIndex (2,7,8),true,(103411/1000000)⟩⟩, .regular ⟨.polynomial 56,[23, 387, 54, 39, 11, 31, 346],⟨areaIndex (5,7,9),true,(8841/62500)⟩⟩,
   .regular ⟨.polynomial 57,[351, 34, 5],⟨areaIndex (0,4,7),false,(522851/1000000)⟩⟩, .regular ⟨.polynomial 29,[352, 392, 4],⟨areaIndex (0,1,8),false,(117101/200000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 12, 378],⟨areaIndex (0,1,8),true,(358371/1000000)⟩⟩, .regular ⟨.polynomial 64,[349, 23, 335],⟨areaIndex (0,4,9),false,(104179/125000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 392, 44],⟨areaIndex (0,2,9),true,(354219/1000000)⟩⟩, .regular ⟨.polynomial 58,[399, 14, 366],⟨areaIndex (0,3,5),true,(297957/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(297957/1000000)⟩, ⟨areaIndex (0,2,9),true,(354219/1000000)⟩, ⟨areaIndex (0,4,9),false,(104179/125000)⟩,
   ⟨areaIndex (0,1,8),true,(358371/1000000)⟩, ⟨areaIndex (0,1,8),false,(117101/200000)⟩, ⟨areaIndex (0,4,7),false,(522851/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(8841/62500)⟩, ⟨areaIndex (2,7,8),true,(103411/1000000)⟩, ⟨areaIndex (2,4,8),true,(42781/250000)⟩,
   ⟨areaIndex (1,4,8),true,(78539/500000)⟩, ⟨areaIndex (0,2,7),true,(26617/250000)⟩, ⟨areaIndex (1,4,7),true,(156317/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 59,[397, 16, 361],⟨areaIndex (0,4,7),true,(73739/250000)⟩⟩, .regular ⟨.polynomial 66,[53, 49, 375],⟨areaIndex (1,2,5),false,(383053/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 384, 16],⟨areaIndex (1,5,8),true,(311619/1000000)⟩⟩, .regular ⟨.polynomial 33,[377, 10, 17],⟨areaIndex (2,5,8),true,(74057/250000)⟩⟩,
   .regular ⟨.polynomial 34,[378, 50, 10],⟨areaIndex (2,5,9),true,(389207/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 366, 19],⟨areaIndex (4,5,7),true,(73799/250000)⟩⟩,
   .regular ⟨.polynomial 36,[28],⟨areaIndex (1,2,5),true,(107249/1000000)⟩⟩, .regular ⟨.polynomial 60,[26],⟨areaIndex (2,4,5),false,(176129/200000)⟩⟩,
   .regular ⟨.polynomial 60,[37],⟨areaIndex (2,3,4),false,(148431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[366, 18, 406, 12, 418, 354],⟨areaIndex (1,5,8),false,(600251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[14, 392, 26, 50, 366, 54],⟨areaIndex (0,5,7),false,(447109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[15, 393, 27, 51, 420, 1],⟨areaIndex (1,5,7),false,(378437/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(378437/1000000)⟩, ⟨areaIndex (0,5,7),false,(447109/1000000)⟩, ⟨areaIndex (1,5,8),false,(600251/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(148431/500000)⟩, ⟨areaIndex (2,4,5),false,(176129/200000)⟩, ⟨areaIndex (1,2,5),true,(107249/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(73799/250000)⟩, ⟨areaIndex (2,5,9),true,(389207/1000000)⟩, ⟨areaIndex (2,5,8),true,(74057/250000)⟩,
   ⟨areaIndex (1,5,8),true,(311619/1000000)⟩, ⟨areaIndex (1,2,5),false,(383053/500000)⟩, ⟨areaIndex (0,4,7),true,(73739/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[16, 394, 28, 52, 44, 35, 20],⟨areaIndex (2,4,7),true,(222559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[17, 395, 29, 53, 14, 403, 47],⟨areaIndex (2,7,9),true,(155501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[365, 0, 408, 24, 14, 44, 34],⟨areaIndex (3,5,7),true,(331317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[366, 1, 409, 25, 415, 50, 48],⟨areaIndex (3,7,8),true,(23687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[21, 377, 32, 413, 323, 5],⟨areaIndex (0,5,8),false,(267423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 31, 399, 30, 39, 47, 52],⟨areaIndex (2,3,7),true,(229499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[316, 3, 392, 0, 368, 16],⟨areaIndex (1,2,7),false,(478863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[317, 386, 15, 54, 41, 366],⟨areaIndex (1,3,8),false,(277127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[318, 387, 16, 55, 49, 391],⟨areaIndex (4,5,8),true,(10247/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 15, 395, 8, 432, 431, 430],⟨areaIndex (0,1,7),true,(39117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 16, 396, 9, 320, 393],⟨areaIndex (3,5,7),false,(572177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 17, 397, 10, 401, 391, 43],⟨areaIndex (3,7,9),true,(33619/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(33619/250000)⟩, ⟨areaIndex (3,5,7),false,(572177/1000000)⟩, ⟨areaIndex (0,1,7),true,(39117/250000)⟩,
   ⟨areaIndex (4,5,8),true,(10247/100000)⟩, ⟨areaIndex (1,3,8),false,(277127/500000)⟩, ⟨areaIndex (1,2,7),false,(478863/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(229499/1000000)⟩, ⟨areaIndex (0,5,8),false,(267423/500000)⟩, ⟨areaIndex (3,7,8),true,(23687/200000)⟩,
   ⟨areaIndex (3,5,7),true,(331317/1000000)⟩, ⟨areaIndex (2,7,9),true,(155501/1000000)⟩, ⟨areaIndex (2,4,7),true,(222559/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 18, 398, 11, 16],⟨areaIndex (4,5,7),false,(282543/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 39, 386, 4, 414, 56, 37],⟨areaIndex (1,3,8),true,(122967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 40, 387, 5, 45, 56, 8],⟨areaIndex (2,3,8),true,(239563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 41, 388, 6, 48, 22, 13],⟨areaIndex (2,8,9),true,(172627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 42, 389, 7, 396, 48, 4],⟨areaIndex (3,8,9),true,(127531/1000000)⟩⟩, .regular ⟨.polynomial 38,[36, 390],⟨areaIndex (0,2,4),true,(703261/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[412, 14],⟨areaIndex (1,3,5),true,(143657/200000)⟩⟩, .regular ⟨.polynomial 40,[38, 15],⟨areaIndex (2,3,5),true,(91087/125000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 393],⟨areaIndex (2,4,5),true,(703261/1000000)⟩⟩, .regular ⟨.polynomial 0,[390, 11, 32],⟨areaIndex (1,4,7),false,(384159/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 50, 416],⟨areaIndex (0,1,8),true,(44803/125000)⟩⟩, .regular ⟨.polynomial 63,[45, 429, 21],⟨areaIndex (0,2,9),true,(354969/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(354969/1000000)⟩, ⟨areaIndex (0,1,8),true,(44803/125000)⟩, ⟨areaIndex (1,4,7),false,(384159/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(703261/1000000)⟩, ⟨areaIndex (2,3,5),true,(91087/125000)⟩, ⟨areaIndex (1,3,5),true,(143657/200000)⟩,
   ⟨areaIndex (0,2,4),true,(703261/1000000)⟩, ⟨areaIndex (3,8,9),true,(127531/1000000)⟩, ⟨areaIndex (2,8,9),true,(172627/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(239563/1000000)⟩, ⟨areaIndex (1,3,8),true,(122967/500000)⟩, ⟨areaIndex (4,5,7),false,(282543/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 45,[334, 9, 403],⟨areaIndex (2,5,8),false,(574437/1000000)⟩⟩, .regular ⟨.polynomial 46,[411, 23, 43],⟨areaIndex (2,5,9),true,(389957/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 399, 52],⟨areaIndex (4,5,7),true,(295287/1000000)⟩⟩, .regular ⟨.polynomial 6,[450, 60, 9, 429, 390],⟨areaIndex (1,2,4),true,(56803/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 418, 430, 8, 377],⟨areaIndex (1,2,3),true,(1073/10000)⟩⟩, .regular ⟨.polynomial 48,[60, 3, 419, 8, 339],⟨areaIndex (2,4,9),true,(4937/40000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 410, 420, 413, 33],⟨areaIndex (3,5,9),true,(128709/500000)⟩⟩, .regular ⟨.polynomial 65,[13, 411, 445, 1, 45],⟨areaIndex (2,3,4),true,(7487/62500)⟩⟩,
   .regular ⟨.polynomial 49,[453, 12, 44, 37, 391],⟨areaIndex (0,2,5),true,(50357/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 412, 41, 416, 343],⟨areaIndex (4,5,8),true,(102483/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 407, 45, 428, 12],⟨areaIndex (0,7,8),true,(109283/1000000)⟩⟩, .regular ⟨.polynomial 51,[60, 408, 429, 8, 13],⟨areaIndex (5,7,8),true,(20049/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20049/200000)⟩, ⟨areaIndex (0,7,8),true,(109283/1000000)⟩, ⟨areaIndex (4,5,8),true,(102483/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50357/500000)⟩, ⟨areaIndex (2,3,4),true,(7487/62500)⟩, ⟨areaIndex (3,5,9),true,(128709/500000)⟩,
   ⟨areaIndex (2,4,9),true,(4937/40000)⟩, ⟨areaIndex (1,2,3),true,(1073/10000)⟩, ⟨areaIndex (1,2,4),true,(56803/500000)⟩,
   ⟨areaIndex (4,5,7),true,(295287/1000000)⟩, ⟨areaIndex (2,5,9),true,(389957/1000000)⟩, ⟨areaIndex (2,5,8),false,(574437/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 52,[13, 415, 448, 45, 28],⟨areaIndex (0,5,8),true,(28107/250000)⟩⟩, .regular ⟨.polynomial 62,[42, 48, 423, 459, 441, 448, 401],⟨areaIndex (1,5,7),true,(23781/200000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 43, 432, 18, 24, 424, 13],⟨areaIndex (1,3,7),true,(89951/500000)⟩⟩, .regular ⟨.polynomial 53,[412, 44, 433, 18, 60, 425, 14],⟨areaIndex (1,4,7),true,(3133/20000)⟩⟩,
   .regular ⟨.polynomial 22,[462, 426, 451, 444, 461, 39, 397],⟨areaIndex (0,2,7),true,(106501/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 420, 414, 22, 435, 424, 30],⟨areaIndex (1,4,8),true,(6293/40000)⟩⟩,
   .regular ⟨.polynomial 55,[41, 421, 415, 22, 61, 425, 31],⟨areaIndex (2,4,8),true,(85711/500000)⟩⟩, .regular ⟨.polynomial 25,[466, 416, 15, 8, 25, 437, 412],⟨areaIndex (2,7,8),true,(103481/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 450, 56, 42, 11, 32, 409],⟨areaIndex (5,7,9),true,(141931/1000000)⟩⟩, .regular ⟨.polynomial 57,[414, 35, 5],⟨areaIndex (0,4,7),false,(104493/200000)⟩⟩,
   .regular ⟨.polynomial 29,[415, 455, 4],⟨areaIndex (0,1,8),false,(292629/500000)⟩⟩, .regular ⟨.polynomial 30,[37, 12, 441],⟨areaIndex (0,1,8),true,(358751/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(358751/1000000)⟩, ⟨areaIndex (0,1,8),false,(292629/500000)⟩, ⟨areaIndex (0,4,7),false,(104493/200000)⟩,
   ⟨areaIndex (5,7,9),true,(141931/1000000)⟩, ⟨areaIndex (2,7,8),true,(103481/1000000)⟩, ⟨areaIndex (2,4,8),true,(85711/500000)⟩,
   ⟨areaIndex (1,4,8),true,(6293/40000)⟩, ⟨areaIndex (0,2,7),true,(106501/1000000)⟩, ⟨areaIndex (1,4,7),true,(3133/20000)⟩,
   ⟨areaIndex (1,3,7),true,(89951/500000)⟩, ⟨areaIndex (1,5,7),true,(23781/200000)⟩, ⟨areaIndex (0,5,8),true,(28107/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 64,[412, 24, 398],⟨areaIndex (0,4,9),false,(26019/31250)⟩⟩, .regular ⟨.polynomial 31,[8, 455, 47],⟨areaIndex (0,2,9),true,(177501/500000)⟩⟩,
   .regular ⟨.polynomial 58,[462, 13, 429],⟨areaIndex (0,3,5),true,(74607/250000)⟩⟩, .regular ⟨.polynomial 59,[460, 16, 424],⟨areaIndex (0,4,7),true,(295283/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[45, 52, 438],⟨areaIndex (1,2,5),false,(7643/10000)⟩⟩, .regular ⟨.polynomial 32,[15, 447, 17],⟨areaIndex (1,5,8),true,(6243/20000)⟩⟩,
   .regular ⟨.polynomial 33,[440, 10, 18],⟨areaIndex (2,5,8),true,(148363/500000)⟩⟩, .regular ⟨.polynomial 34,[441, 53, 10],⟨areaIndex (2,5,9),true,(12201/31250)⟩⟩,
   .regular ⟨.polynomial 35,[22, 429, 20],⟨areaIndex (4,5,7),true,(18483/62500)⟩⟩, .regular ⟨.polynomial 36,[28],⟨areaIndex (1,2,5),true,(1073/10000)⟩⟩,
   .regular ⟨.polynomial 60,[26],⟨areaIndex (2,4,5),false,(55013/62500)⟩⟩, .regular ⟨.polynomial 60,[38],⟨areaIndex (2,3,4),false,(296739/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(296739/1000000)⟩, ⟨areaIndex (2,4,5),false,(55013/62500)⟩, ⟨areaIndex (1,2,5),true,(1073/10000)⟩,
   ⟨areaIndex (4,5,7),true,(18483/62500)⟩, ⟨areaIndex (2,5,9),true,(12201/31250)⟩, ⟨areaIndex (2,5,8),true,(148363/500000)⟩,
   ⟨areaIndex (1,5,8),true,(6243/20000)⟩, ⟨areaIndex (1,2,5),false,(7643/10000)⟩, ⟨areaIndex (0,4,7),true,(295283/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(74607/250000)⟩, ⟨areaIndex (0,2,9),true,(177501/500000)⟩, ⟨areaIndex (0,4,9),false,(26019/31250)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[429, 18, 469, 12, 481, 417],⟨areaIndex (1,5,8),false,(599963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[14, 455, 26, 51, 429, 56],⟨areaIndex (0,5,7),false,(446927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[15, 456, 27, 52, 483, 1],⟨areaIndex (1,5,7),false,(18891/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[16, 457, 28, 53, 45, 35, 20],⟨areaIndex (2,4,7),true,(222761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[17, 458, 29, 54, 14, 466, 48],⟨areaIndex (2,7,9),true,(155921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[428, 0, 471, 24, 14, 45, 34],⟨areaIndex (3,5,7),true,(2073/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[429, 1, 472, 25, 478, 51, 49],⟨areaIndex (3,7,8),true,(1853/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[21, 440, 32, 476, 386, 5],⟨areaIndex (0,5,8),false,(534687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 32, 462, 30, 39, 48, 53],⟨areaIndex (2,3,7),true,(45967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[379, 3, 455, 0, 431, 16],⟨areaIndex (1,2,7),false,(119399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[380, 449, 15, 55, 41, 429],⟨areaIndex (1,3,8),false,(276853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[381, 450, 16, 56, 50, 454],⟨areaIndex (4,5,8),true,(51267/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(51267/500000)⟩, ⟨areaIndex (1,3,8),false,(276853/500000)⟩, ⟨areaIndex (1,2,7),false,(119399/250000)⟩,
   ⟨areaIndex (2,3,7),true,(45967/200000)⟩, ⟨areaIndex (0,5,8),false,(534687/1000000)⟩, ⟨areaIndex (3,7,8),true,(1853/15625)⟩,
   ⟨areaIndex (3,5,7),true,(2073/6250)⟩, ⟨areaIndex (2,7,9),true,(155921/1000000)⟩, ⟨areaIndex (2,4,7),true,(222761/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(18891/50000)⟩, ⟨areaIndex (0,5,7),false,(446927/1000000)⟩, ⟨areaIndex (1,5,8),false,(599963/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 15, 458, 8, 495, 494, 493],⟨areaIndex (0,1,7),true,(156499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 16, 459, 9, 383, 456],⟨areaIndex (3,5,7),false,(285901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 17, 460, 10, 464, 454, 43],⟨areaIndex (3,7,9),true,(13461/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 18, 461, 11, 16],⟨areaIndex (4,5,7),false,(564447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 40, 449, 4, 477, 57, 37],⟨areaIndex (1,3,8),true,(246157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 41, 450, 5, 45, 57, 8],⟨areaIndex (2,3,8),true,(120053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 42, 451, 6, 48, 22, 13],⟨areaIndex (2,8,9),true,(4333/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 43, 452, 7, 459, 48, 4],⟨areaIndex (3,8,9),true,(3989/31250)⟩⟩,
   .regular ⟨.polynomial 38,[36, 453],⟨areaIndex (0,2,4),true,(703331/1000000)⟩⟩, .regular ⟨.polynomial 39,[475, 14],⟨areaIndex (1,3,5),true,(359221/500000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 15],⟨areaIndex (2,3,5),true,(728923/1000000)⟩⟩, .regular ⟨.polynomial 41,[39, 456],⟨areaIndex (2,4,5),true,(703331/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(703331/1000000)⟩, ⟨areaIndex (2,3,5),true,(728923/1000000)⟩, ⟨areaIndex (1,3,5),true,(359221/500000)⟩,
   ⟨areaIndex (0,2,4),true,(703331/1000000)⟩, ⟨areaIndex (3,8,9),true,(3989/31250)⟩, ⟨areaIndex (2,8,9),true,(4333/25000)⟩,
   ⟨areaIndex (2,3,8),true,(120053/500000)⟩, ⟨areaIndex (1,3,8),true,(246157/1000000)⟩, ⟨areaIndex (4,5,7),false,(564447/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(13461/100000)⟩, ⟨areaIndex (3,5,7),false,(285901/500000)⟩, ⟨areaIndex (0,1,7),true,(156499/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 0,[453, 11, 32],⟨areaIndex (1,4,7),false,(383801/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 50, 479],⟨areaIndex (0,1,8),true,(179391/500000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 492, 21],⟨areaIndex (0,2,9),true,(177711/500000)⟩⟩, .regular ⟨.polynomial 45,[397, 9, 466],⟨areaIndex (2,5,8),false,(286947/500000)⟩⟩,
   .regular ⟨.polynomial 46,[474, 23, 43],⟨areaIndex (2,5,9),true,(97713/250000)⟩⟩, .regular ⟨.polynomial 47,[17, 462, 53],⟨areaIndex (4,5,7),true,(295779/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[513, 60, 9, 492, 453],⟨areaIndex (1,2,4),true,(113691/1000000)⟩⟩, .regular ⟨.polynomial 8,[33, 481, 493, 8, 440],⟨areaIndex (1,2,3),true,(21467/200000)⟩⟩,
   .regular ⟨.polynomial 48,[60, 3, 482, 8, 402],⟨areaIndex (2,4,9),true,(61869/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 473, 483, 476, 33],⟨areaIndex (3,5,9),true,(64399/250000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 474, 508, 1, 45],⟨areaIndex (2,3,4),true,(120023/1000000)⟩⟩, .regular ⟨.polynomial 49,[516, 12, 44, 37, 454],⟨areaIndex (0,2,5),true,(50401/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(50401/500000)⟩, ⟨areaIndex (2,3,4),true,(120023/1000000)⟩, ⟨areaIndex (3,5,9),true,(64399/250000)⟩,
   ⟨areaIndex (2,4,9),true,(61869/500000)⟩, ⟨areaIndex (1,2,3),true,(21467/200000)⟩, ⟨areaIndex (1,2,4),true,(113691/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(295779/1000000)⟩, ⟨areaIndex (2,5,9),true,(97713/250000)⟩, ⟨areaIndex (2,5,8),false,(286947/500000)⟩,
   ⟨areaIndex (0,2,9),true,(177711/500000)⟩, ⟨areaIndex (0,1,8),true,(179391/500000)⟩, ⟨areaIndex (1,4,7),false,(383801/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 14,[12, 475, 41, 479, 406],⟨areaIndex (4,5,8),true,(102541/1000000)⟩⟩, .regular ⟨.polynomial 50,[24, 470, 45, 491, 12],⟨areaIndex (0,7,8),true,(3421/31250)⟩⟩,
   .regular ⟨.polynomial 51,[60, 471, 492, 8, 13],⟨areaIndex (5,7,8),true,(100483/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 478, 511, 45, 28],⟨areaIndex (0,5,8),true,(112689/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[42, 48, 486, 522, 504, 511, 464],⟨areaIndex (1,5,7),true,(59481/500000)⟩⟩, .regular ⟨.polynomial 21,[34, 43, 495, 18, 24, 487, 13],⟨areaIndex (1,3,7),true,(36037/200000)⟩⟩,
   .regular ⟨.polynomial 53,[475, 44, 496, 18, 60, 488, 14],⟨areaIndex (1,4,7),true,(78429/500000)⟩⟩, .regular ⟨.polynomial 22,[525, 489, 514, 507, 524, 39, 460],⟨areaIndex (0,2,7),true,(53261/500000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 483, 477, 22, 498, 487, 30],⟨areaIndex (1,4,8),true,(157487/1000000)⟩⟩, .regular ⟨.polynomial 55,[41, 484, 478, 22, 61, 488, 31],⟨areaIndex (2,4,8),true,(34323/200000)⟩⟩,
   .regular ⟨.polynomial 25,[529, 479, 15, 8, 25, 500, 475],⟨areaIndex (2,7,8),true,(51763/500000)⟩⟩, .regular ⟨.polynomial 56,[24, 513, 56, 42, 11, 32, 472],⟨areaIndex (5,7,9),true,(142203/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(142203/1000000)⟩, ⟨areaIndex (2,7,8),true,(51763/500000)⟩, ⟨areaIndex (2,4,8),true,(34323/200000)⟩,
   ⟨areaIndex (1,4,8),true,(157487/1000000)⟩, ⟨areaIndex (0,2,7),true,(53261/500000)⟩, ⟨areaIndex (1,4,7),true,(78429/500000)⟩,
   ⟨areaIndex (1,3,7),true,(36037/200000)⟩, ⟨areaIndex (1,5,7),true,(59481/500000)⟩, ⟨areaIndex (0,5,8),true,(112689/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(100483/1000000)⟩, ⟨areaIndex (0,7,8),true,(3421/31250)⟩, ⟨areaIndex (4,5,8),true,(102541/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 57,[477, 35, 5],⟨areaIndex (0,4,7),false,(261113/500000)⟩⟩, .regular ⟨.polynomial 29,[478, 518, 4],⟨areaIndex (0,1,8),false,(73137/125000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 12, 504],⟨areaIndex (0,1,8),true,(358971/1000000)⟩⟩, .regular ⟨.polynomial 67,[475, 525, 51],⟨areaIndex (0,2,3),false,(224829/250000)⟩⟩,
   .regular ⟨.polynomial 64,[476, 25, 462],⟨areaIndex (0,4,9),false,(166431/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 519, 48],⟨areaIndex (0,2,9),true,(355443/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[526, 14, 493],⟨areaIndex (0,3,5),true,(298689/1000000)⟩⟩, .regular ⟨.polynomial 59,[524, 17, 488],⟨areaIndex (0,4,7),true,(18467/62500)⟩⟩,
   .regular ⟨.polynomial 66,[46, 53, 502],⟨areaIndex (1,2,5),false,(47651/62500)⟩⟩, .regular ⟨.polynomial 32,[16, 511, 18],⟨areaIndex (1,5,8),true,(62489/200000)⟩⟩,
   .regular ⟨.polynomial 33,[504, 11, 19],⟨areaIndex (2,5,8),true,(297009/1000000)⟩⟩, .regular ⟨.polynomial 34,[505, 54, 11],⟨areaIndex (2,5,9),true,(97781/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(97781/250000)⟩, ⟨areaIndex (2,5,8),true,(297009/1000000)⟩, ⟨areaIndex (1,5,8),true,(62489/200000)⟩,
   ⟨areaIndex (1,2,5),false,(47651/62500)⟩, ⟨areaIndex (0,4,7),true,(18467/62500)⟩, ⟨areaIndex (0,3,5),true,(298689/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(355443/1000000)⟩, ⟨areaIndex (0,4,9),false,(166431/200000)⟩, ⟨areaIndex (0,2,3),false,(224829/250000)⟩,
   ⟨areaIndex (0,1,8),true,(358971/1000000)⟩, ⟨areaIndex (0,1,8),false,(73137/125000)⟩, ⟨areaIndex (0,4,7),false,(261113/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 35,[23, 493, 21],⟨areaIndex (4,5,7),true,(37003/125000)⟩⟩, .regular ⟨.polynomial 36,[29],⟨areaIndex (1,2,5),true,(21467/200000)⟩⟩,
   .regular ⟨.polynomial 60,[27],⟨areaIndex (2,4,5),false,(879977/1000000)⟩⟩, .regular ⟨.polynomial 60,[39],⟨areaIndex (2,3,4),false,(296669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[493, 19, 533, 13, 545, 481],⟨areaIndex (1,5,8),false,(299887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[15, 519, 27, 52, 493, 57],⟨areaIndex (0,5,7),false,(223397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[16, 520, 28, 53, 547, 1],⟨areaIndex (1,5,7),false,(377441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[17, 521, 29, 54, 46, 36, 21],⟨areaIndex (2,4,7),true,(111453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[18, 522, 30, 55, 14, 530, 49],⟨areaIndex (2,7,9),true,(78099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[492, 0, 535, 25, 14, 46, 35],⟨areaIndex (3,5,7),true,(331901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[493, 1, 536, 26, 542, 52, 50],⟨areaIndex (3,7,8),true,(59343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[22, 504, 33, 540, 450, 5],⟨areaIndex (0,5,8),false,(66823/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(66823/125000)⟩, ⟨areaIndex (3,7,8),true,(59343/500000)⟩, ⟨areaIndex (3,5,7),true,(331901/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(78099/500000)⟩, ⟨areaIndex (2,4,7),true,(111453/500000)⟩, ⟨areaIndex (1,5,7),false,(377441/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(223397/500000)⟩, ⟨areaIndex (1,5,8),false,(299887/500000)⟩, ⟨areaIndex (2,3,4),false,(296669/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(879977/1000000)⟩, ⟨areaIndex (1,2,5),true,(21467/200000)⟩, ⟨areaIndex (4,5,7),true,(37003/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 33, 526, 31, 40, 49, 54],⟨areaIndex (2,3,7),true,(230051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[443, 3, 519, 0, 495, 16],⟨areaIndex (1,2,7),false,(59551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[444, 513, 15, 56, 42, 493],⟨areaIndex (1,3,8),false,(553393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[445, 514, 16, 57, 51, 518],⟨areaIndex (4,5,8),true,(10257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 15, 522, 8, 559, 558, 557],⟨areaIndex (0,1,7),true,(39129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 16, 523, 9, 447, 520],⟨areaIndex (3,5,7),false,(114313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 17, 524, 10, 528, 518, 44],⟨areaIndex (3,7,9),true,(134693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 18, 525, 11, 16],⟨areaIndex (4,5,7),false,(564071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 41, 513, 4, 541, 58, 38],⟨areaIndex (1,3,8),true,(7697/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 42, 514, 5, 46, 58, 8],⟨areaIndex (2,3,8),true,(240421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[2, 43, 515, 6, 49, 22, 13],⟨areaIndex (2,8,9),true,(6949/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 44, 516, 7, 523, 49, 4],⟨areaIndex (3,8,9),true,(63859/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(63859/500000)⟩, ⟨areaIndex (2,8,9),true,(6949/40000)⟩, ⟨areaIndex (2,3,8),true,(240421/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7697/31250)⟩, ⟨areaIndex (4,5,7),false,(564071/1000000)⟩, ⟨areaIndex (3,7,9),true,(134693/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(114313/200000)⟩, ⟨areaIndex (0,1,7),true,(39129/250000)⟩, ⟨areaIndex (4,5,8),true,(10257/100000)⟩,
   ⟨areaIndex (1,3,8),false,(553393/1000000)⟩, ⟨areaIndex (1,2,7),false,(59551/125000)⟩, ⟨areaIndex (2,3,7),true,(230051/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[37, 517],⟨areaIndex (0,2,4),true,(43961/62500)⟩⟩, .regular ⟨.polynomial 39,[539, 14],⟨areaIndex (1,3,5),true,(89817/125000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 15],⟨areaIndex (2,3,5),true,(364531/500000)⟩⟩, .regular ⟨.polynomial 41,[40, 520],⟨areaIndex (2,4,5),true,(43961/62500)⟩⟩,
   .regular ⟨.polynomial 0,[517, 11, 32],⟨areaIndex (1,4,7),false,(76719/200000)⟩⟩, .regular ⟨.polynomial 43,[12, 51, 543],⟨areaIndex (0,1,8),true,(89747/250000)⟩⟩,
   .regular ⟨.polynomial 63,[46, 556, 21],⟨areaIndex (0,2,9),true,(8893/25000)⟩⟩, .regular ⟨.polynomial 45,[461, 9, 530],⟨areaIndex (2,5,8),false,(573579/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[538, 23, 44],⟨areaIndex (2,5,9),true,(391401/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 526, 54],⟨areaIndex (4,5,7),true,(296053/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[577, 61, 9, 556, 517],⟨areaIndex (1,2,4),true,(5687/50000)⟩⟩, .regular ⟨.polynomial 8,[33, 545, 557, 8, 504],⟨areaIndex (1,2,3),true,(53679/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(53679/500000)⟩, ⟨areaIndex (1,2,4),true,(5687/50000)⟩, ⟨areaIndex (4,5,7),true,(296053/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(391401/1000000)⟩, ⟨areaIndex (2,5,8),false,(573579/1000000)⟩, ⟨areaIndex (0,2,9),true,(8893/25000)⟩,
   ⟨areaIndex (0,1,8),true,(89747/250000)⟩, ⟨areaIndex (1,4,7),false,(76719/200000)⟩, ⟨areaIndex (2,4,5),true,(43961/62500)⟩,
   ⟨areaIndex (2,3,5),true,(364531/500000)⟩, ⟨areaIndex (1,3,5),true,(89817/125000)⟩, ⟨areaIndex (0,2,4),true,(43961/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 48,[61, 3, 546, 8, 466],⟨areaIndex (2,4,9),true,(24783/200000)⟩⟩, .regular ⟨.polynomial 10,[10, 537, 547, 540, 33],⟨areaIndex (3,5,9),true,(2577/10000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 538, 572, 1, 45],⟨areaIndex (2,3,4),true,(120153/1000000)⟩⟩, .regular ⟨.polynomial 49,[580, 12, 44, 37, 518],⟨areaIndex (0,2,5),true,(100853/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 539, 41, 543, 470],⟨areaIndex (4,5,8),true,(4103/40000)⟩⟩, .regular ⟨.polynomial 50,[24, 534, 45, 555, 12],⟨areaIndex (0,7,8),true,(109581/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[61, 535, 556, 8, 13],⟨areaIndex (5,7,8),true,(100617/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 542, 575, 45, 28],⟨areaIndex (0,5,8),true,(112837/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[42, 48, 550, 586, 568, 575, 528],⟨areaIndex (1,5,7),true,(118997/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 571, 545, 61, 555, 49, 515],⟨areaIndex (0,3,7),true,(158691/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[35, 44, 560, 19, 25, 552, 14],⟨areaIndex (1,3,7),true,(36071/200000)⟩⟩, .regular ⟨.polynomial 53,[540, 45, 561, 19, 62, 553, 15],⟨areaIndex (1,4,7),true,(156983/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(156983/1000000)⟩, ⟨areaIndex (1,3,7),true,(36071/200000)⟩, ⟨areaIndex (0,3,7),true,(158691/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(118997/1000000)⟩, ⟨areaIndex (0,5,8),true,(112837/1000000)⟩, ⟨areaIndex (5,7,8),true,(100617/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(109581/1000000)⟩, ⟨areaIndex (4,5,8),true,(4103/40000)⟩, ⟨areaIndex (0,2,5),true,(100853/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(120153/1000000)⟩, ⟨areaIndex (3,5,9),true,(2577/10000)⟩, ⟨areaIndex (2,4,9),true,(24783/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 22,[590, 554, 579, 572, 589, 40, 525],⟨areaIndex (0,2,7),true,(106537/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 548, 542, 23, 563, 552, 31],⟨areaIndex (1,4,8),true,(39397/250000)⟩⟩,
   .regular ⟨.polynomial 55,[42, 549, 543, 23, 63, 553, 32],⟨areaIndex (2,4,8),true,(8587/50000)⟩⟩, .regular ⟨.polynomial 25,[594, 544, 16, 9, 26, 565, 540],⟨areaIndex (2,7,8),true,(1618/15625)⟩⟩,
   .regular ⟨.polynomial 56,[25, 578, 57, 43, 12, 33, 60],⟨areaIndex (5,7,9),true,(17797/125000)⟩⟩, .regular ⟨.polynomial 57,[542, 36, 5],⟨areaIndex (0,4,7),false,(130521/250000)⟩⟩,
   .regular ⟨.polynomial 29,[543, 583, 4],⟨areaIndex (0,1,8),false,(116999/200000)⟩⟩, .regular ⟨.polynomial 30,[38, 13, 569],⟨areaIndex (0,1,8),true,(359097/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[540, 590, 52],⟨areaIndex (0,2,3),false,(449623/500000)⟩⟩, .regular ⟨.polynomial 64,[541, 26, 527],⟨areaIndex (0,4,9),false,(831857/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 16, 6],⟨areaIndex (0,2,8),true,(31967/100000)⟩⟩, .regular ⟨.polynomial 31,[10, 585, 50],⟨areaIndex (0,2,9),true,(71147/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(71147/200000)⟩, ⟨areaIndex (0,2,8),true,(31967/100000)⟩, ⟨areaIndex (0,4,9),false,(831857/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(449623/500000)⟩, ⟨areaIndex (0,1,8),true,(359097/1000000)⟩, ⟨areaIndex (0,1,8),false,(116999/200000)⟩,
   ⟨areaIndex (0,4,7),false,(130521/250000)⟩, ⟨areaIndex (5,7,9),true,(17797/125000)⟩, ⟨areaIndex (2,7,8),true,(1618/15625)⟩,
   ⟨areaIndex (2,4,8),true,(8587/50000)⟩, ⟨areaIndex (1,4,8),true,(39397/250000)⟩, ⟨areaIndex (0,2,7),true,(106537/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 58,[592, 16, 559],⟨areaIndex (0,3,5),true,(298837/1000000)⟩⟩, .regular ⟨.polynomial 59,[590, 19, 554],⟨areaIndex (0,4,7),true,(295581/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[48, 55, 568],⟨areaIndex (1,2,5),false,(760849/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 577, 20],⟨areaIndex (1,5,8),true,(156307/500000)⟩⟩,
   .regular ⟨.polynomial 33,[570, 12, 21],⟨areaIndex (2,5,8),true,(297169/1000000)⟩⟩, .regular ⟨.polynomial 34,[571, 56, 12],⟨areaIndex (2,5,9),true,(195787/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 559, 23],⟨areaIndex (4,5,7),true,(4628/15625)⟩⟩, .regular ⟨.polynomial 36,[31],⟨areaIndex (1,2,5),true,(53679/500000)⟩⟩,
   .regular ⟨.polynomial 37,[41],⟨areaIndex (3,4,5),false,(135469/500000)⟩⟩, .regular ⟨.polynomial 60,[30],⟨areaIndex (2,4,5),false,(879847/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[42],⟨areaIndex (2,3,4),false,(18539/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[560, 21, 600, 15, 614, 555],⟨areaIndex (0,2,8),false,(121369/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(121369/200000)⟩, ⟨areaIndex (2,3,4),false,(18539/62500)⟩, ⟨areaIndex (2,4,5),false,(879847/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(135469/500000)⟩, ⟨areaIndex (1,2,5),true,(53679/500000)⟩, ⟨areaIndex (4,5,7),true,(4628/15625)⟩,
   ⟨areaIndex (2,5,9),true,(195787/500000)⟩, ⟨areaIndex (2,5,8),true,(297169/1000000)⟩, ⟨areaIndex (1,5,8),true,(156307/500000)⟩,
   ⟨areaIndex (1,2,5),false,(760849/1000000)⟩, ⟨areaIndex (0,4,7),true,(295581/1000000)⟩, ⟨areaIndex (0,3,5),true,(298837/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[561, 22, 601, 16, 613, 549],⟨areaIndex (1,5,8),false,(599657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[18, 587, 31, 56, 561, 61],⟨areaIndex (0,5,7),false,(111677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[19, 588, 32, 57, 615, 1],⟨areaIndex (1,5,7),false,(188607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[20, 589, 33, 58, 50, 40, 24],⟨areaIndex (2,4,7),true,(44599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[21, 590, 34, 59, 16, 598, 53],⟨areaIndex (2,7,9),true,(78183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[561, 1, 15, 28, 561],⟨areaIndex (0,2,7),false,(363001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[562, 27, 607, 19, 564, 600, 554],⟨areaIndex (1,8,9),false,(725761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[562, 2, 605, 30, 18, 52, 41],⟨areaIndex (3,5,7),true,(33203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[563, 3, 606, 31, 612, 58, 56],⟨areaIndex (3,7,8),true,(118741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[27, 574, 39, 610, 520, 7],⟨areaIndex (0,5,8),false,(267261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 39, 596, 37, 46, 55, 60],⟨areaIndex (2,3,7),true,(115091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[513, 3, 589, 0, 565, 20],⟨areaIndex (1,2,7),false,(475467/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(475467/1000000)⟩, ⟨areaIndex (2,3,7),true,(115091/500000)⟩, ⟨areaIndex (0,5,8),false,(267261/500000)⟩,
   ⟨areaIndex (3,7,8),true,(118741/1000000)⟩, ⟨areaIndex (3,5,7),true,(33203/100000)⟩, ⟨areaIndex (1,8,9),false,(725761/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(363001/1000000)⟩, ⟨areaIndex (2,7,9),true,(78183/500000)⟩, ⟨areaIndex (2,4,7),true,(44599/200000)⟩,
   ⟨areaIndex (1,5,7),false,(188607/500000)⟩, ⟨areaIndex (0,5,7),false,(111677/250000)⟩, ⟨areaIndex (1,5,8),false,(599657/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[514, 4, 590, 1, 48, 563],⟨areaIndex (1,3,7),false,(97373/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[515, 5, 591, 2, 515],⟨areaIndex (2,3,7),false,(48197/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[516, 6, 592, 3, 47, 16],⟨areaIndex (2,4,7),false,(227611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[517, 586, 22, 65, 51, 566],⟨areaIndex (1,3,8),false,(8644/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[518, 587, 23, 66, 518],⟨areaIndex (2,3,8),false,(516831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[519, 588, 24, 67, 61, 592],⟨areaIndex (4,5,8),true,(102591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[20, 23, 596, 14, 633, 632, 631],⟨areaIndex (0,1,7),true,(6261/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[21, 24, 597, 15, 20, 22],⟨areaIndex (3,4,7),false,(258761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[22, 25, 598, 16, 522, 595],⟨areaIndex (3,5,7),false,(571423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[23, 26, 599, 17, 603, 593, 55],⟨areaIndex (3,7,9),true,(67371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[24, 27, 600, 18, 24],⟨areaIndex (4,5,7),false,(140963/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[25, 28, 601, 19, 564, 589],⟨areaIndex (5,7,9),false,(87041/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(87041/200000)⟩, ⟨areaIndex (4,5,7),false,(140963/250000)⟩, ⟨areaIndex (3,7,9),true,(67371/500000)⟩,
   ⟨areaIndex (3,5,7),false,(571423/1000000)⟩, ⟨areaIndex (3,4,7),false,(258761/1000000)⟩, ⟨areaIndex (0,1,7),true,(6261/40000)⟩,
   ⟨areaIndex (4,5,8),true,(102591/1000000)⟩, ⟨areaIndex (2,3,8),false,(516831/1000000)⟩, ⟨areaIndex (1,3,8),false,(8644/15625)⟩,
   ⟨areaIndex (2,4,7),false,(227611/500000)⟩, ⟨areaIndex (2,3,7),false,(48197/100000)⟩, ⟨areaIndex (1,3,7),false,(97373/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 53, 589, 6, 617, 70, 49],⟨areaIndex (1,3,8),true,(246391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 54, 590, 7, 58, 70, 14],⟨areaIndex (2,3,8),true,(240603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[3, 55, 591, 8, 61, 32, 21],⟨areaIndex (2,8,9),true,(86983/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 56, 592, 9, 599, 61, 5],⟨areaIndex (3,8,9),true,(127759/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 593],⟨areaIndex (0,2,4),true,(351701/500000)⟩⟩, .regular ⟨.polynomial 39,[615, 20],⟨areaIndex (1,3,5),true,(718591/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[50, 21],⟨areaIndex (2,3,5),true,(729143/1000000)⟩⟩, .regular ⟨.polynomial 40,[533, 51],⟨areaIndex (3,7,8),false,(148299/500000)⟩⟩,
   .regular ⟨.polynomial 41,[52, 597],⟨areaIndex (2,4,5),true,(351701/500000)⟩⟩, .regular ⟨.polynomial 0,[594, 14, 43],⟨areaIndex (1,4,7),false,(383477/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 64, 620],⟨areaIndex (0,1,8),true,(179553/500000)⟩⟩, .regular ⟨.polynomial 69,[58, 61, 24],⟨areaIndex (0,2,3),true,(49541/100000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(49541/100000)⟩, ⟨areaIndex (0,1,8),true,(179553/500000)⟩, ⟨areaIndex (1,4,7),false,(383477/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351701/500000)⟩, ⟨areaIndex (3,7,8),false,(148299/500000)⟩, ⟨areaIndex (2,3,5),true,(729143/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(718591/1000000)⟩, ⟨areaIndex (0,2,4),true,(351701/500000)⟩, ⟨areaIndex (3,8,9),true,(127759/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(86983/500000)⟩, ⟨areaIndex (2,3,8),true,(240603/1000000)⟩, ⟨areaIndex (1,3,8),true,(246391/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 63,[59, 634, 31],⟨areaIndex (0,2,9),true,(355903/1000000)⟩⟩, .regular ⟨.polynomial 45,[539, 11, 608],⟨areaIndex (2,5,8),false,(573397/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[616, 33, 57],⟨areaIndex (2,5,9),true,(195871/500000)⟩⟩, .regular ⟨.polynomial 47,[21, 604, 68],⟨areaIndex (4,5,7),true,(18513/62500)⟩⟩,
   .regular ⟨.polynomial 6,[655, 75, 11, 634, 595],⟨areaIndex (1,2,4),true,(14221/125000)⟩⟩, .regular ⟨.polynomial 8,[45, 623, 635, 10, 582],⟨areaIndex (1,2,3),true,(107371/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[75, 3, 624, 9, 544],⟨areaIndex (2,4,9),true,(124019/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 615, 649, 625, 44],⟨areaIndex (0,3,9),true,(242799/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[2, 78, 14, 626, 546],⟨areaIndex (1,3,9),true,(104187/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 617, 627, 620, 46],⟨areaIndex (3,5,9),true,(51553/200000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 618, 652, 3, 60],⟨areaIndex (2,3,4),true,(60117/500000)⟩⟩, .regular ⟨.polynomial 49,[660, 16, 58, 51, 598],⟨areaIndex (0,2,5),true,(25221/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(25221/250000)⟩, ⟨areaIndex (2,3,4),true,(60117/500000)⟩, ⟨areaIndex (3,5,9),true,(51553/200000)⟩,
   ⟨areaIndex (1,3,9),true,(104187/1000000)⟩, ⟨areaIndex (0,3,9),true,(242799/1000000)⟩, ⟨areaIndex (2,4,9),true,(124019/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(107371/1000000)⟩, ⟨areaIndex (1,2,4),true,(14221/125000)⟩, ⟨areaIndex (4,5,7),true,(18513/62500)⟩,
   ⟨areaIndex (2,5,9),true,(195871/500000)⟩, ⟨areaIndex (2,5,8),false,(573397/1000000)⟩, ⟨areaIndex (0,2,9),true,(355903/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 14,[15, 619, 55, 623, 550],⟨areaIndex (4,5,8),true,(51297/500000)⟩⟩, .regular ⟨.polynomial 50,[30, 614, 59, 635, 15],⟨areaIndex (0,7,8),true,(109643/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[77, 615, 636, 10, 16],⟨areaIndex (5,7,8),true,(50347/500000)⟩⟩, .regular ⟨.polynomial 52,[16, 622, 655, 59, 35],⟨areaIndex (0,5,8),true,(112921/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[56, 62, 630, 666, 648, 655, 608],⟨areaIndex (1,5,7),true,(59509/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 651, 625, 76, 635, 63, 595],⟨areaIndex (0,3,7),true,(79377/500000)⟩⟩,
   .regular ⟨.polynomial 71,[626, 67, 11, 658, 636, 655, 55],⟨areaIndex (0,8,9),true,(168267/1000000)⟩⟩, .regular ⟨.polynomial 72,[9, 14, 16, 648, 637, 645, 557],⟨areaIndex (1,4,9),true,(166357/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 37, 1, 652, 19, 642, 56],⟨areaIndex (1,7,9),true,(125201/1000000)⟩⟩, .regular ⟨.polynomial 74,[43, 56, 26, 643, 635, 32, 49],⟨areaIndex (1,2,8),false,(149303/250000)⟩⟩,
   .regular ⟨.polynomial 21,[49, 62, 644, 27, 33, 636, 20],⟨areaIndex (1,3,7),true,(36091/200000)⟩⟩, .regular ⟨.polynomial 53,[624, 63, 645, 26, 81, 637, 21],⟨areaIndex (1,4,7),true,(157057/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(157057/1000000)⟩, ⟨areaIndex (1,3,7),true,(36091/200000)⟩, ⟨areaIndex (1,2,8),false,(149303/250000)⟩,
   ⟨areaIndex (1,7,9),true,(125201/1000000)⟩, ⟨areaIndex (1,4,9),true,(166357/1000000)⟩, ⟨areaIndex (0,8,9),true,(168267/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(79377/500000)⟩, ⟨areaIndex (1,5,7),true,(59509/500000)⟩, ⟨areaIndex (0,5,8),true,(112921/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(50347/500000)⟩, ⟨areaIndex (0,7,8),true,(109643/1000000)⟩, ⟨areaIndex (4,5,8),true,(51297/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 22,[674, 638, 663, 656, 673, 56, 609],⟨areaIndex (0,2,7),true,(106547/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 632, 626, 31, 647, 636, 40],⟨areaIndex (1,4,8),true,(9853/62500)⟩⟩,
   .regular ⟨.polynomial 55,[58, 633, 627, 31, 82, 637, 41],⟨areaIndex (2,4,8),true,(34363/200000)⟩⟩, .regular ⟨.polynomial 75,[15, 35, 24, 667, 26, 634, 46],⟨areaIndex (0,5,9),true,(159471/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[18, 1, 25, 637, 646, 15, 566],⟨areaIndex (4,8,9),true,(24879/250000)⟩⟩, .regular ⟨.polynomial 25,[680, 630, 24, 15, 36, 651, 626],⟨areaIndex (2,7,8),true,(103567/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[19, 664, 672, 61, 37, 44, 81],⟨areaIndex (4,7,9),true,(33269/200000)⟩⟩, .regular ⟨.polynomial 56,[36, 665, 78, 62, 19, 45, 82],⟨areaIndex (5,7,9),true,(142487/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[49, 14, 9],⟨areaIndex (0,1,3),true,(247867/500000)⟩⟩, .regular ⟨.polynomial 57,[630, 50, 9],⟨areaIndex (0,4,7),false,(522001/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[631, 671, 8],⟨areaIndex (0,1,8),false,(116987/200000)⟩⟩, .regular ⟨.polynomial 30,[0, 21, 657],⟨areaIndex (0,1,7),false,(95573/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(95573/250000)⟩, ⟨areaIndex (0,1,8),false,(116987/200000)⟩, ⟨areaIndex (0,4,7),false,(522001/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(247867/500000)⟩, ⟨areaIndex (5,7,9),true,(142487/1000000)⟩, ⟨areaIndex (4,7,9),true,(33269/200000)⟩,
   ⟨areaIndex (2,7,8),true,(103567/1000000)⟩, ⟨areaIndex (4,8,9),true,(24879/250000)⟩, ⟨areaIndex (0,5,9),true,(159471/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(34363/200000)⟩, ⟨areaIndex (1,4,8),true,(9853/62500)⟩, ⟨areaIndex (0,2,7),true,(106547/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 30,[53, 1, 658],⟨areaIndex (0,7,8),false,(33541/100000)⟩⟩, .regular ⟨.polynomial 30,[54, 23, 659],⟨areaIndex (0,1,8),true,(5612/15625)⟩⟩,
   .regular ⟨.polynomial 78,[55, 672, 17],⟨areaIndex (0,1,9),true,(187363/500000)⟩⟩, .regular ⟨.polynomial 67,[631, 681, 76],⟨areaIndex (0,2,3),false,(899201/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 22, 65],⟨areaIndex (0,2,3),true,(495483/1000000)⟩⟩, .regular ⟨.polynomial 80,[1, 40, 621],⟨areaIndex (0,3,9),false,(392081/500000)⟩⟩,
   .regular ⟨.polynomial 64,[634, 41, 620],⟨areaIndex (0,4,9),false,(415837/500000)⟩⟩, .regular ⟨.polynomial 81,[73, 77, 657],⟨areaIndex (0,2,5),false,(716709/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 30, 14],⟨areaIndex (0,2,8),true,(319757/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 679, 76],⟨areaIndex (0,2,9),true,(355913/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[28, 80, 61],⟨areaIndex (0,3,5),false,(859377/1000000)⟩⟩, .regular ⟨.polynomial 58,[687, 31, 654],⟨areaIndex (0,3,5),true,(298921/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(298921/1000000)⟩, ⟨areaIndex (0,3,5),false,(859377/1000000)⟩, ⟨areaIndex (0,2,9),true,(355913/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(319757/1000000)⟩, ⟨areaIndex (0,2,5),false,(716709/1000000)⟩, ⟨areaIndex (0,4,9),false,(415837/500000)⟩,
   ⟨areaIndex (0,3,9),false,(392081/500000)⟩, ⟨areaIndex (0,2,3),true,(495483/1000000)⟩, ⟨areaIndex (0,2,3),false,(899201/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(187363/500000)⟩, ⟨areaIndex (0,1,8),true,(5612/15625)⟩, ⟨areaIndex (0,7,8),false,(33541/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 59,[685, 34, 649],⟨areaIndex (0,4,7),true,(295643/1000000)⟩⟩, .regular ⟨.polynomial 83,[686, 30, 20],⟨areaIndex (0,4,9),true,(360783/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[84, 684, 62],⟨areaIndex (0,5,9),false,(788913/1000000)⟩⟩, .regular ⟨.polynomial 85,[75, 27, 72],⟨areaIndex (1,2,4),false,(12088/15625)⟩⟩,
   .regular ⟨.polynomial 66,[76, 85, 666],⟨areaIndex (1,2,5),false,(759681/1000000)⟩⟩, .regular ⟨.polynomial 32,[36, 675, 38],⟨areaIndex (1,5,8),true,(39089/125000)⟩⟩,
   .regular ⟨.polynomial 86,[37, 33, 22],⟨areaIndex (1,5,9),true,(193353/500000)⟩⟩, .regular ⟨.polynomial 87,[593, 635, 52],⟨areaIndex (3,5,9),false,(378061/500000)⟩⟩,
   .regular ⟨.polynomial 88,[94, 634, 53],⟨areaIndex (4,5,9),false,(158821/200000)⟩⟩, .regular ⟨.polynomial 33,[671, 27, 42],⟨areaIndex (2,5,8),true,(297261/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[672, 89, 26],⟨areaIndex (2,5,9),true,(391853/1000000)⟩⟩, .regular ⟨.polynomial 35,[46, 660, 44],⟨areaIndex (4,5,7),true,(9259/31250)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9259/31250)⟩, ⟨areaIndex (2,5,9),true,(391853/1000000)⟩, ⟨areaIndex (2,5,8),true,(297261/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(158821/200000)⟩, ⟨areaIndex (3,5,9),false,(378061/500000)⟩, ⟨areaIndex (1,5,9),true,(193353/500000)⟩,
   ⟨areaIndex (1,5,8),true,(39089/125000)⟩, ⟨areaIndex (1,2,5),false,(759681/1000000)⟩, ⟨areaIndex (1,2,4),false,(12088/15625)⟩,
   ⟨areaIndex (0,5,9),false,(788913/1000000)⟩, ⟨areaIndex (0,4,9),true,(360783/1000000)⟩, ⟨areaIndex (0,4,7),true,(295643/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.support 89 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [76, 26] ⟨areaIndex (0,3,4),false,(52837/100000)⟩, .support 90 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [77, 84] ⟨areaIndex (1,3,4),false,(493743/1000000)⟩,
   .regular ⟨.polynomial 36,[56],⟨areaIndex (1,2,5),true,(107371/1000000)⟩⟩, .regular ⟨.polynomial 37,[68],⟨areaIndex (3,4,5),false,(270857/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[53],⟨areaIndex (2,4,5),false,(439883/500000)⟩⟩, .regular ⟨.polynomial 60,[68],⟨areaIndex (2,3,4),false,(148299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,4, true⟩,[663, 42, 17, 83, 663],⟨areaIndex (1,4,7),false,(76683/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[664, 41, 704, 29, 718, 659],⟨areaIndex (0,2,8),false,(303391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,4, false⟩,[665, 42, 705, 30, 665],⟨areaIndex (0,4,8),false,(318767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[666, 43, 706, 31, 666],⟨areaIndex (1,4,8),false,(76683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[667, 44, 707, 32, 719, 655],⟨areaIndex (1,5,8),false,(599587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[36, 693, 57, 88, 667, 97],⟨areaIndex (0,5,7),false,(446657/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(446657/1000000)⟩, ⟨areaIndex (1,5,8),false,(599587/1000000)⟩, ⟨areaIndex (1,4,8),false,(76683/200000)⟩,
   ⟨areaIndex (0,4,8),false,(318767/1000000)⟩, ⟨areaIndex (0,2,8),false,(303391/500000)⟩, ⟨areaIndex (1,4,7),false,(76683/200000)⟩,
   ⟨areaIndex (2,3,4),false,(148299/500000)⟩, ⟨areaIndex (2,4,5),false,(439883/500000)⟩, ⟨areaIndex (3,4,5),false,(270857/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(107371/1000000)⟩, ⟨areaIndex (1,3,4),false,(493743/1000000)⟩, ⟨areaIndex (0,3,4),false,(52837/100000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[37, 694, 58, 89, 721, 1],⟨areaIndex (1,5,7),false,(188541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[38, 695, 59, 90, 80, 68, 46],⟨areaIndex (2,4,7),true,(27881/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[39, 696, 60, 91, 28, 704, 83],⟨areaIndex (2,7,9),true,(156467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[40, 697, 61, 92, 712, 5],⟨areaIndex (4,7,8),false,(20507/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[668, 2, 27, 51, 668],⟨areaIndex (0,2,7),false,(181443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[669, 3, 28, 52, 671, 707, 661],⟨areaIndex (1,7,9),false,(64329/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[670, 4, 29, 53, 66, 13],⟨areaIndex (2,5,7),false,(42077/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[671, 5, 30, 54, 670, 657],⟨areaIndex (2,7,9),false,(20237/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[672, 53, 717, 35, 671, 658],⟨areaIndex (2,8,9),false,(5883/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[672, 6, 715, 56, 723, 70, 689],⟨areaIndex (3,4,7),true,(69889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[673, 7, 716, 57, 34, 87, 72],⟨areaIndex (3,5,7),true,(83027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[674, 8, 717, 58, 723, 93, 91],⟨areaIndex (3,7,8),true,(118773/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(118773/1000000)⟩, ⟨areaIndex (3,5,7),true,(83027/250000)⟩, ⟨areaIndex (3,4,7),true,(69889/500000)⟩,
   ⟨areaIndex (2,8,9),false,(5883/12500)⟩, ⟨areaIndex (2,7,9),false,(20237/50000)⟩, ⟨areaIndex (2,5,7),false,(42077/125000)⟩,
   ⟨areaIndex (1,7,9),false,(64329/125000)⟩, ⟨areaIndex (0,2,7),false,(181443/500000)⟩, ⟨areaIndex (4,7,8),false,(20507/100000)⟩,
   ⟨areaIndex (2,7,9),true,(156467/1000000)⟩, ⟨areaIndex (2,4,7),true,(27881/125000)⟩, ⟨areaIndex (1,5,7),false,(188541/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[23, 693, 721, 724, 735, 78, 79],⟨areaIndex (1,2,8),true,(6199/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[24, 694, 722, 725, 719, 99, 54],⟨areaIndex (7,8,9),true,(14157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, true⟩,[52, 687, 72, 723, 25, 68],⟨areaIndex (0,3,8),false,(311817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[53, 688, 73, 724, 634, 15],⟨areaIndex (0,5,8),false,(267243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[54, 689, 74, 725, 45, 722],⟨areaIndex (0,8,9),false,(518763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[55, 690, 75, 726, 106, 22],⟨areaIndex (1,7,8),false,(21891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[56, 691, 76, 727, 51, 70, 69],⟨areaIndex (1,8,9),true,(178301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,7, false⟩,[57, 692, 77, 728, 66, 112],⟨areaIndex (2,7,8),false,(54807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,5,7, true⟩,[58, 693, 78, 729, 728, 105],⟨areaIndex (5,7,8),false,(346371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[22, 78, 715, 76, 87, 98, 103],⟨areaIndex (2,3,7),true,(115129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[632, 11, 708, 0, 684, 41],⟨areaIndex (1,2,7),false,(474781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[633, 12, 709, 1, 89, 682],⟨areaIndex (1,3,7),false,(243383/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(243383/500000)⟩, ⟨areaIndex (1,2,7),false,(474781/1000000)⟩, ⟨areaIndex (2,3,7),true,(115129/500000)⟩,
   ⟨areaIndex (5,7,8),false,(346371/1000000)⟩, ⟨areaIndex (2,7,8),false,(54807/200000)⟩, ⟨areaIndex (1,8,9),true,(178301/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(21891/100000)⟩, ⟨areaIndex (0,8,9),false,(518763/1000000)⟩, ⟨areaIndex (0,5,8),false,(267243/500000)⟩,
   ⟨areaIndex (0,3,8),false,(311817/1000000)⟩, ⟨areaIndex (7,8,9),true,(14157/125000)⟩, ⟨areaIndex (1,2,8),true,(6199/62500)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[634, 13, 710, 2, 634],⟨areaIndex (2,3,7),false,(120473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[635, 14, 711, 3, 86, 32],⟨areaIndex (2,4,7),false,(91019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[636, 15, 712, 4, 678, 42],⟨areaIndex (3,7,9),false,(244963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[637, 16, 713, 5, 677, 707, 42],⟨areaIndex (4,7,9),false,(26221/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[638, 707, 42, 110, 94, 687],⟨areaIndex (1,3,8),false,(276557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[639, 708, 43, 111, 639],⟨areaIndex (2,3,8),false,(516739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[640, 709, 44, 112, 91, 37],⟨areaIndex (2,4,8),false,(230909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[641, 710, 45, 113, 683, 47],⟨areaIndex (3,8,9),false,(227739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[642, 711, 46, 114, 107, 715],⟨areaIndex (4,5,8),true,(102603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[643, 712, 47, 115, 683, 713, 48],⟨areaIndex (4,8,9),false,(453317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[41, 46, 720, 32, 757, 756, 755],⟨areaIndex (0,1,7),true,(156531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[42, 47, 721, 33, 67, 749, 59],⟨areaIndex (0,3,7),false,(470893/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(470893/1000000)⟩, ⟨areaIndex (0,1,7),true,(156531/1000000)⟩, ⟨areaIndex (4,8,9),false,(453317/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102603/1000000)⟩, ⟨areaIndex (3,8,9),false,(227739/500000)⟩, ⟨areaIndex (2,4,8),false,(230909/500000)⟩,
   ⟨areaIndex (2,3,8),false,(516739/1000000)⟩, ⟨areaIndex (1,3,8),false,(276557/500000)⟩, ⟨areaIndex (4,7,9),false,(26221/50000)⟩,
   ⟨areaIndex (3,7,9),false,(244963/500000)⟩, ⟨areaIndex (2,4,7),false,(91019/200000)⟩, ⟨areaIndex (2,3,7),false,(120473/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,9, false⟩,[43, 48, 722, 34, 699, 58, 80],⟨areaIndex (0,7,9),false,(354771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[44, 49, 723, 35, 43, 45],⟨areaIndex (3,4,7),false,(258719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[45, 50, 724, 36, 648, 721],⟨areaIndex (3,5,7),false,(285669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[46, 51, 725, 37, 729, 719, 101],⟨areaIndex (3,7,9),true,(134773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[47, 52, 726, 38, 47],⟨areaIndex (4,5,7),false,(281859/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[48, 53, 727, 39, 690, 715],⟨areaIndex (5,7,9),false,(87027/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[49, 9, 56, 87, 48, 50],⟨areaIndex (3,4,8),false,(38271/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[4, 100, 31, 722, 4],⟨areaIndex (3,5,8),false,(351871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,7,9, true⟩,[5, 101, 32, 723, 17, 2],⟨areaIndex (7,8,9),false,(99697/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[4, 102, 718, 12, 746, 123, 94],⟨areaIndex (1,3,8),true,(246443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[5, 103, 719, 13, 107, 123, 24],⟨areaIndex (2,3,8),true,(48143/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[6, 104, 720, 14, 112, 60, 44],⟨areaIndex (2,8,9),true,(174111/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(174111/1000000)⟩, ⟨areaIndex (2,3,8),true,(48143/200000)⟩, ⟨areaIndex (1,3,8),true,(246443/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(99697/250000)⟩, ⟨areaIndex (3,5,8),false,(351871/1000000)⟩, ⟨areaIndex (3,4,8),false,(38271/200000)⟩,
   ⟨areaIndex (5,7,9),false,(87027/200000)⟩, ⟨areaIndex (4,5,7),false,(281859/500000)⟩, ⟨areaIndex (3,7,9),true,(134773/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(285669/500000)⟩, ⟨areaIndex (3,4,7),false,(258719/1000000)⟩, ⟨areaIndex (0,7,9),false,(354771/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[7, 105, 721, 15, 728, 110, 8],⟨areaIndex (3,8,9),true,(25557/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[8, 106, 722, 16, 8],⟨areaIndex (4,5,8),false,(46253/125000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(46253/125000)⟩, ⟨areaIndex (3,8,9),true,(25557/200000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(247867/500000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(156531/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(95573/250000)⟩, ⟨areaIndex (0,1,8),true,(5612/15625)⟩, ⟨areaIndex (0,1,8),false,(116987/200000)⟩,
   ⟨areaIndex (0,1,9),true,(187363/500000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(495483/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(899201/1000000)⟩, ⟨areaIndex (0,2,4),true,(351701/500000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(25221/250000)⟩, ⟨areaIndex (0,2,5),false,(716709/1000000)⟩, ⟨areaIndex (0,2,7),true,(106547/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(181443/500000)⟩, ⟨areaIndex (0,2,8),true,(319757/1000000)⟩, ⟨areaIndex (0,2,8),false,(303391/500000)⟩,
   ⟨areaIndex (0,2,9),true,(355913/1000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),false,(52837/100000)⟩, ⟨areaIndex (0,3,5),true,(298921/1000000)⟩, ⟨areaIndex (0,3,5),false,(859377/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(79377/500000)⟩, ⟨areaIndex (0,3,7),false,(470893/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),false,(311817/1000000)⟩, ⟨areaIndex (0,3,9),true,(242799/1000000)⟩, ⟨areaIndex (0,3,9),false,(392081/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(176683/250000)⟩, ⟨areaIndex (0,4,7),true,(295643/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(522001/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(318767/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(360783/1000000)⟩, ⟨areaIndex (0,4,9),false,(415837/500000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),false,(446657/1000000)⟩, ⟨areaIndex (0,5,8),true,(112921/1000000)⟩, ⟨areaIndex (0,5,8),false,(267243/500000)⟩,
   ⟨areaIndex (0,5,9),true,(159471/1000000)⟩, ⟨areaIndex (0,5,9),false,(788913/1000000)⟩, ⟨areaIndex (0,7,8),true,(109643/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(33541/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(354771/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(168267/1000000)⟩, ⟨areaIndex (0,8,9),false,(518763/1000000)⟩, ⟨areaIndex (1,2,3),true,(107371/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(14221/125000)⟩, ⟨areaIndex (1,2,4),false,(12088/15625)⟩,
   ⟨areaIndex (1,2,5),true,(107371/1000000)⟩, ⟨areaIndex (1,2,5),false,(759681/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(474781/1000000)⟩, ⟨areaIndex (1,2,8),true,(6199/62500)⟩, ⟨areaIndex (1,2,8),false,(149303/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(493743/1000000)⟩, ⟨areaIndex (1,3,5),true,(718591/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(36091/200000)⟩, ⟨areaIndex (1,3,7),false,(243383/500000)⟩, ⟨areaIndex (1,3,8),true,(246443/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(276557/500000)⟩, ⟨areaIndex (1,3,9),true,(104187/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(157057/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(76683/200000)⟩, ⟨areaIndex (1,4,8),true,(9853/62500)⟩, ⟨areaIndex (1,4,8),false,(76683/200000)⟩,
   ⟨areaIndex (1,4,9),true,(166357/1000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(59509/500000)⟩,
   ⟨areaIndex (1,5,7),false,(188541/500000)⟩, ⟨areaIndex (1,5,8),true,(39089/125000)⟩, ⟨areaIndex (1,5,8),false,(599587/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(193353/500000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(21891/100000)⟩, ⟨areaIndex (1,7,9),true,(125201/1000000)⟩, ⟨areaIndex (1,7,9),false,(64329/125000)⟩,
   ⟨areaIndex (1,8,9),true,(178301/1000000)⟩, ⟨areaIndex (1,8,9),false,(725761/1000000)⟩, ⟨areaIndex (2,3,4),true,(60117/500000)⟩,
   ⟨areaIndex (2,3,4),false,(148299/500000)⟩, ⟨areaIndex (2,3,5),true,(729143/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(115129/500000)⟩, ⟨areaIndex (2,3,7),false,(120473/250000)⟩, ⟨areaIndex (2,3,8),true,(48143/200000)⟩,
   ⟨areaIndex (2,3,8),false,(516739/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(351701/500000)⟩, ⟨areaIndex (2,4,5),false,(439883/500000)⟩, ⟨areaIndex (2,4,7),true,(27881/125000)⟩,
   ⟨areaIndex (2,4,7),false,(91019/200000)⟩, ⟨areaIndex (2,4,8),true,(34363/200000)⟩, ⟨areaIndex (2,4,8),false,(230909/500000)⟩,
   ⟨areaIndex (2,4,9),true,(124019/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(42077/125000)⟩, ⟨areaIndex (2,5,8),true,(297261/1000000)⟩, ⟨areaIndex (2,5,8),false,(573397/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(391853/1000000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(103567/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(54807/200000)⟩, ⟨areaIndex (2,7,9),true,(156467/1000000)⟩, ⟨areaIndex (2,7,9),false,(20237/50000)⟩,
   ⟨areaIndex (2,8,9),true,(174111/1000000)⟩, ⟨areaIndex (2,8,9),false,(5883/12500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(270857/1000000)⟩, ⟨areaIndex (3,4,7),true,(69889/500000)⟩, ⟨areaIndex (3,4,7),false,(258719/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(38271/200000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(83027/250000)⟩, ⟨areaIndex (3,5,7),false,(285669/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(351871/1000000)⟩, ⟨areaIndex (3,5,9),true,(51553/200000)⟩,
   ⟨areaIndex (3,5,9),false,(378061/500000)⟩, ⟨areaIndex (3,7,8),true,(118773/1000000)⟩, ⟨areaIndex (3,7,8),false,(148299/500000)⟩,
   ⟨areaIndex (3,7,9),true,(134773/1000000)⟩, ⟨areaIndex (3,7,9),false,(244963/500000)⟩, ⟨areaIndex (3,8,9),true,(25557/200000)⟩,
   ⟨areaIndex (3,8,9),false,(227739/500000)⟩, ⟨areaIndex (4,5,7),true,(9259/31250)⟩, ⟨areaIndex (4,5,7),false,(281859/500000)⟩,
   ⟨areaIndex (4,5,8),true,(102603/1000000)⟩, ⟨areaIndex (4,5,8),false,(46253/125000)⟩, ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩,
   ⟨areaIndex (4,5,9),false,(158821/200000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(20507/100000)⟩,
   ⟨areaIndex (4,7,9),true,(33269/200000)⟩, ⟨areaIndex (4,7,9),false,(26221/50000)⟩, ⟨areaIndex (4,8,9),true,(24879/250000)⟩,
   ⟨areaIndex (4,8,9),false,(453317/1000000)⟩, ⟨areaIndex (5,7,8),true,(50347/500000)⟩, ⟨areaIndex (5,7,8),false,(346371/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(142487/1000000)⟩, ⟨areaIndex (5,7,9),false,(87027/200000)⟩, ⟨areaIndex (7,8,9),true,(14157/125000)⟩,
   ⟨areaIndex (7,8,9),false,(99697/250000)⟩]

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
  have hsub : exported.all (state58.contains) = true := by decide +kernel
  intro e he
  exact hb59 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmppStage0
