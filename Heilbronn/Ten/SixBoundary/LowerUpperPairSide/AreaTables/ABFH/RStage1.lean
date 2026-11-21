module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/r-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79943/500000),(41623/62500)), ((150807/1000000),(341761/500000)), ((79943/500000),(91587/125000)), ((34341/100000),(900223/1000000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩,
   ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (1,8,9),false,(399289217091/500000000000)⟩,
   ⟨areaIndex (1,7,9),false,(604781646377/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,2,7),false,(132583104101/250000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(80609107419/125000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩,
   ⟨areaIndex (0,1,8),false,(81415140897/125000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(29800516971/100000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩, ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (399289217091/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (604781646377/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (80609107419/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (81415140897/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (175426260319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (29800516971/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .fan (1,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,5) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (2,4,5) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 1 2 3

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 1 2 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 3 1 4 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 1 3 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[(7,8,9),(2,8,9)]), ((1023/1000),[(7,8,9)]), ((-1023/1000),[(2,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 41],⟨areaIndex (1,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 42],⟨areaIndex (2,7,8),false,(281727/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 74, 60],⟨areaIndex (0,1,7),false,(232661/500000)⟩⟩, .regular ⟨.polynomial 3,[15, 65, 63],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 65, 47],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 55, 49],⟨areaIndex (2,4,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 58, 49],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 65, 68, 67, 2],⟨areaIndex (1,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[95, 59, 89, 76, 27],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 8,[96, 60, 90, 77, 37],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 9,[0, 54, 2, 63, 22],⟨areaIndex (2,4,7),true,(29271/250000)⟩⟩, .regular ⟨.polynomial 10,[74, 52, 3, 54, 7],⟨areaIndex (1,4,8),true,(106857/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(106857/1000000)⟩, ⟨areaIndex (2,4,7),true,(29271/250000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,4,7),true,(105223/1000000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(232661/500000)⟩, ⟨areaIndex (2,7,8),false,(281727/1000000)⟩, ⟨areaIndex (1,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[65, 53, 1, 55, 8],⟨areaIndex (2,4,8),true,(108443/1000000)⟩⟩, .regular ⟨.polynomial 12,[83, 57, 76, 63, 19],⟨areaIndex (1,5,7),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 13,[55, 84, 72, 67, 2, 64, 7],⟨areaIndex (1,4,7),true,(11951/100000)⟩⟩, .regular ⟨.polynomial 14,[102, 60, 86, 87, 97, 73, 13],⟨areaIndex (0,1,3),true,(170593/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[103, 57, 6, 88, 97, 74, 14],⟨areaIndex (0,1,4),true,(295519/1000000)⟩⟩, .regular ⟨.polynomial 15,[104, 58, 7, 89, 98, 75, 52],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 6, 61],⟨areaIndex (1,5,8),false,(17043/25000)⟩⟩, .regular ⟨.polynomial 17,[5, 77, 58],⟨areaIndex (1,5,8),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 2, 59],⟨areaIndex (2,5,8),true,(142819/500000)⟩⟩, .regular ⟨.polynomial 19,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[55, 80, 94, 107, 56, 44],⟨areaIndex (0,5,7),false,(534843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[56, 81, 95, 108, 104, 13, 10],⟨areaIndex (2,4,7),true,(23987/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(23987/125000)⟩, ⟨areaIndex (0,5,7),false,(534843/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (1,5,8),true,(72161/250000)⟩, ⟨areaIndex (1,5,8),false,(17043/25000)⟩,
   ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (0,1,4),true,(295519/1000000)⟩, ⟨areaIndex (0,1,3),true,(170593/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(11951/100000)⟩, ⟨areaIndex (1,5,7),true,(25661/250000)⟩, ⟨areaIndex (2,4,8),true,(108443/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[57, 82, 96, 109, 103, 91, 72],⟨areaIndex (3,4,7),true,(101597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[37, 68, 5, 13, 44, 43],⟨areaIndex (1,2,8),false,(694033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[38, 69, 6, 14, 97, 82, 81],⟨areaIndex (2,3,8),true,(70709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[39, 70, 7, 15, 97, 33],⟨areaIndex (2,5,8),false,(67191/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 67, 86, 14, 99, 83, 1],⟨areaIndex (2,3,7),true,(29083/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, true⟩,[35, 73, 79, 5, 100, 44, 43],⟨areaIndex (1,3,7),false,(610957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[36, 74, 80, 6, 20, 42],⟨areaIndex (1,4,7),false,(475327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[37, 75, 81, 7, 36, 35],⟨areaIndex (2,7,9),false,(90217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, false⟩,[38, 76, 82, 8, 39, 34, 33],⟨areaIndex (3,7,9),false,(566989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[39, 77, 83, 9, 39],⟨areaIndex (4,5,7),false,(596681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[40, 78, 84, 10, 39, 34],⟨areaIndex (4,7,9),false,(36549/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,3, true⟩,[41, 78, 14, 22, 106, 50, 49],⟨areaIndex (1,3,8),false,(764063/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(764063/1000000)⟩, ⟨areaIndex (4,7,9),false,(36549/62500)⟩, ⟨areaIndex (4,5,7),false,(596681/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(566989/1000000)⟩, ⟨areaIndex (2,7,9),false,(90217/200000)⟩, ⟨areaIndex (1,4,7),false,(475327/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(610957/1000000)⟩, ⟨areaIndex (2,3,7),true,(29083/200000)⟩, ⟨areaIndex (2,5,8),false,(67191/100000)⟩,
   ⟨areaIndex (2,3,8),true,(70709/500000)⟩, ⟨areaIndex (1,2,8),false,(694033/1000000)⟩, ⟨areaIndex (3,4,7),true,(101597/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[42, 79, 15, 23, 26, 48],⟨areaIndex (1,4,8),false,(491523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[43, 80, 16, 24, 43],⟨areaIndex (2,4,8),false,(502939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[44, 81, 17, 25, 43, 42],⟨areaIndex (2,8,9),false,(102499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, false⟩,[45, 82, 18, 26, 46, 41, 40],⟨areaIndex (3,8,9),false,(22643/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[46, 83, 19, 27, 45, 40],⟨areaIndex (4,8,9),false,(256933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 80, 23, 91, 128, 127, 125],⟨areaIndex (0,1,7),true,(14843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[8, 81, 83, 85, 66, 19],⟨areaIndex (0,5,8),false,(617401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[9, 82, 84, 86, 110, 109, 108],⟨areaIndex (1,3,8),true,(152747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[10, 83, 85, 87, 107, 29],⟨areaIndex (1,4,8),true,(25359/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[11, 84, 86, 88, 101, 100, 16],⟨areaIndex (2,3,8),true,(10639/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[12, 85, 87, 89, 99, 22],⟨areaIndex (2,4,8),true,(138077/1000000)⟩⟩, .regular ⟨.polynomial 1,[29, 88],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (2,4,8),true,(138077/1000000)⟩, ⟨areaIndex (2,3,8),true,(10639/62500)⟩,
   ⟨areaIndex (1,4,8),true,(25359/200000)⟩, ⟨areaIndex (1,3,8),true,(152747/1000000)⟩, ⟨areaIndex (0,5,8),false,(617401/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14843/125000)⟩, ⟨areaIndex (4,8,9),false,(256933/500000)⟩, ⟨areaIndex (3,8,9),false,(22643/40000)⟩,
   ⟨areaIndex (2,8,9),false,(102499/200000)⟩, ⟨areaIndex (2,4,8),false,(502939/1000000)⟩, ⟨areaIndex (1,4,8),false,(491523/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[54, 30],⟨areaIndex (4,7,8),false,(275089/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 121, 107],⟨areaIndex (0,1,8),true,(38093/125000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 5, 93],⟨areaIndex (1,5,8),false,(330891/500000)⟩⟩, .regular ⟨.polynomial 6,[57, 4, 94],⟨areaIndex (2,5,8),false,(1301/2000)⟩⟩,
   .regular ⟨.polynomial 20,[122, 103, 120, 4, 71],⟨areaIndex (2,5,9),true,(9499/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 94, 29, 96, 19],⟨areaIndex (2,4,8),true,(138933/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[117, 108, 96, 125, 113, 110, 32],⟨areaIndex (1,4,9),true,(122309/1000000)⟩⟩, .regular ⟨.polynomial 22,[100, 125, 113, 110, 11, 105, 3],⟨areaIndex (1,3,7),true,(2393/25000)⟩⟩,
   .regular ⟨.polynomial 13,[97, 126, 114, 8, 11, 106, 4],⟨areaIndex (1,4,7),true,(131427/1000000)⟩⟩, .regular ⟨.polynomial 23,[63, 3, 100],⟨areaIndex (2,5,8),false,(162411/250000)⟩⟩,
   .support 24 ⟨areaIndex (7,8,9), areaIndex (2,8,9), areaIndex (2,7,8), (1023/1000)⟩ [56, 19] ⟨areaIndex (7,8,9),false,(564553/1000000)⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (2,3,4),false,(9391/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(9391/31250)⟩, ⟨areaIndex (7,8,9),false,(564553/1000000)⟩, ⟨areaIndex (2,5,8),false,(162411/250000)⟩,
   ⟨areaIndex (1,4,7),true,(131427/1000000)⟩, ⟨areaIndex (1,3,7),true,(2393/25000)⟩, ⟨areaIndex (1,4,9),true,(122309/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(138933/1000000)⟩, ⟨areaIndex (2,5,9),true,(9499/100000)⟩, ⟨areaIndex (2,5,8),false,(1301/2000)⟩,
   ⟨areaIndex (1,5,8),false,(330891/500000)⟩, ⟨areaIndex (0,1,8),true,(38093/125000)⟩, ⟨areaIndex (4,7,8),false,(275089/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[93, 118, 132, 18, 94, 17],⟨areaIndex (0,5,7),false,(515217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[94, 119, 133, 19, 142, 51, 7],⟨areaIndex (2,4,7),true,(197463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[95, 120, 134, 20, 138, 7, 102],⟨areaIndex (4,7,9),true,(15807/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[75, 106, 43, 18, 131, 114, 10],⟨areaIndex (2,8,9),true,(46643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 103, 122, 50, 135, 119, 18],⟨areaIndex (2,3,7),true,(75731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[14, 104, 123, 51, 133, 12, 1],⟨areaIndex (2,7,9),true,(23331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[72, 110, 116, 4, 6, 44],⟨areaIndex (2,3,7),false,(22239/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[73, 111, 117, 5, 7, 70],⟨areaIndex (3,4,7),false,(26761/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[74, 112, 118, 6, 74],⟨areaIndex (4,5,7),false,(295557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[75, 112, 48, 15, 9, 47],⟨areaIndex (2,3,8),false,(153703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[76, 113, 49, 16, 10, 73],⟨areaIndex (3,4,8),false,(360433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 110, 53, 121, 158, 157, 21],⟨areaIndex (0,1,7),true,(7707/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7707/62500)⟩, ⟨areaIndex (3,4,8),false,(360433/1000000)⟩, ⟨areaIndex (2,3,8),false,(153703/250000)⟩,
   ⟨areaIndex (4,5,7),false,(295557/500000)⟩, ⟨areaIndex (3,4,7),false,(26761/62500)⟩, ⟨areaIndex (2,3,7),false,(22239/40000)⟩,
   ⟨areaIndex (2,7,9),true,(23331/250000)⟩, ⟨areaIndex (2,3,7),true,(75731/500000)⟩, ⟨areaIndex (2,8,9),true,(46643/500000)⟩,
   ⟨areaIndex (4,7,9),true,(15807/125000)⟩, ⟨areaIndex (2,4,7),true,(197463/1000000)⟩, ⟨areaIndex (0,5,7),false,(515217/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 111, 113, 115, 96, 11],⟨areaIndex (0,5,8),false,(612821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[4, 112, 114, 116, 140, 139, 17],⟨areaIndex (1,3,8),true,(77587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[5, 113, 115, 117, 137, 17],⟨areaIndex (1,4,8),true,(16233/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[6, 114, 116, 118, 131, 130, 10],⟨areaIndex (2,3,8),true,(171663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[7, 115, 117, 119, 28, 14],⟨areaIndex (2,4,8),true,(141117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[8, 116, 118, 120, 128, 24, 11],⟨areaIndex (2,8,9),true,(23341/250000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 150, 136],⟨areaIndex (0,1,8),true,(4833/15625)⟩⟩, .regular ⟨.polynomial 4,[91, 4, 122],⟨areaIndex (1,5,8),false,(658713/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 3, 123],⟨areaIndex (2,5,8),false,(32373/50000)⟩⟩, .regular ⟨.polynomial 26,[163, 128, 160, 135, 21],⟨areaIndex (0,3,9),true,(133519/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[137, 129, 136, 131, 22],⟨areaIndex (3,5,9),true,(15993/100000)⟩⟩, .regular ⟨.polynomial 22,[128, 153, 141, 138, 9, 133, 2],⟨areaIndex (1,3,7),true,(48259/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(48259/500000)⟩, ⟨areaIndex (3,5,9),true,(15993/100000)⟩, ⟨areaIndex (0,3,9),true,(133519/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(32373/50000)⟩, ⟨areaIndex (1,5,8),false,(658713/1000000)⟩, ⟨areaIndex (0,1,8),true,(4833/15625)⟩,
   ⟨areaIndex (2,8,9),true,(23341/250000)⟩, ⟨areaIndex (2,4,8),true,(141117/1000000)⟩, ⟨areaIndex (2,3,8),true,(171663/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(16233/125000)⟩, ⟨areaIndex (1,3,8),true,(77587/500000)⟩, ⟨areaIndex (0,5,8),false,(612821/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[125, 154, 142, 36, 9, 134, 3],⟨areaIndex (1,4,7),true,(33121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[118, 143, 157, 13, 119, 12],⟨areaIndex (0,5,7),false,(102389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[119, 144, 158, 14, 167, 76, 9],⟨areaIndex (2,4,7),true,(49523/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 126, 145, 73, 158, 142, 11],⟨areaIndex (2,3,7),true,(151959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[8, 127, 146, 74, 156, 35, 10],⟨areaIndex (2,7,9),true,(93337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[95, 133, 139, 2, 95],⟨areaIndex (4,5,7),false,(118097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 129, 72, 140, 177, 176, 11],⟨areaIndex (0,1,7),true,(12407/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 130, 132, 134, 115, 5],⟨areaIndex (0,5,8),false,(153033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 131, 133, 135, 159, 158, 8],⟨areaIndex (1,3,8),true,(19473/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 132, 134, 136, 156, 8],⟨areaIndex (1,4,8),true,(130169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 133, 135, 137, 150, 149, 6],⟨areaIndex (2,3,8),true,(85899/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[5, 134, 136, 138, 47, 8],⟨areaIndex (2,4,8),true,(70683/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(70683/500000)⟩, ⟨areaIndex (2,3,8),true,(85899/500000)⟩, ⟨areaIndex (1,4,8),true,(130169/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(19473/125000)⟩, ⟨areaIndex (0,5,8),false,(153033/250000)⟩, ⟨areaIndex (0,1,7),true,(12407/100000)⟩,
   ⟨areaIndex (4,5,7),false,(118097/200000)⟩, ⟨areaIndex (2,7,9),true,(93337/1000000)⟩, ⟨areaIndex (2,3,7),true,(151959/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(49523/250000)⟩, ⟨areaIndex (0,5,7),false,(102389/200000)⟩, ⟨areaIndex (1,4,7),true,(33121/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[6, 135, 137, 139, 147, 43, 7],⟨areaIndex (2,8,9),true,(46683/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 169, 155],⟨areaIndex (0,1,8),true,(31007/100000)⟩⟩,
   .regular ⟨.polynomial 4,[110, 4, 141],⟨areaIndex (1,5,8),false,(82301/125000)⟩⟩, .regular ⟨.polynomial 6,[105, 3, 142],⟨areaIndex (2,5,8),false,(647211/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[145, 170, 158, 155, 7, 150, 0],⟨areaIndex (1,3,7),true,(96643/1000000)⟩⟩, .regular ⟨.polynomial 13,[142, 171, 159, 53, 7, 151, 1],⟨areaIndex (1,4,7),true,(132579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[135, 160, 174, 11, 136, 10],⟨areaIndex (0,5,7),false,(127863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[136, 161, 175, 12, 184, 93, 7],⟨areaIndex (2,4,7),true,(99089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[5, 143, 162, 90, 175, 159, 9],⟨areaIndex (2,3,7),true,(152007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[6, 144, 163, 91, 173, 52, 8],⟨areaIndex (2,7,9),true,(46669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[112, 150, 156, 2, 112],⟨areaIndex (4,5,7),false,(590399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 146, 89, 157, 194, 193, 9],⟨areaIndex (0,1,7),true,(124191/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(124191/1000000)⟩, ⟨areaIndex (4,5,7),false,(590399/1000000)⟩, ⟨areaIndex (2,7,9),true,(46669/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152007/1000000)⟩, ⟨areaIndex (2,4,7),true,(99089/500000)⟩, ⟨areaIndex (0,5,7),false,(127863/250000)⟩,
   ⟨areaIndex (1,4,7),true,(132579/1000000)⟩, ⟨areaIndex (1,3,7),true,(96643/1000000)⟩, ⟨areaIndex (2,5,8),false,(647211/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(82301/125000)⟩, ⟨areaIndex (0,1,8),true,(31007/100000)⟩, ⟨areaIndex (2,8,9),true,(46683/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 147, 149, 151, 132, 5],⟨areaIndex (0,5,8),false,(61203/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 148, 150, 152, 99, 179, 178],⟨areaIndex (1,2,8),true,(47699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[3, 149, 151, 153, 177, 176, 9],⟨areaIndex (1,3,8),true,(77939/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 150, 152, 154, 174, 9],⟨areaIndex (1,4,8),true,(130203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[5, 151, 153, 155, 168, 167, 7],⟨areaIndex (2,3,8),true,(171813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[6, 152, 154, 156, 65, 9],⟨areaIndex (2,4,8),true,(707/5000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 186, 172],⟨areaIndex (0,1,8),true,(310191/1000000)⟩⟩, .regular ⟨.polynomial 4,[127, 3, 158],⟨areaIndex (1,5,8),false,(329187/500000)⟩⟩,
   .regular ⟨.polynomial 6,[122, 2, 159],⟨areaIndex (2,5,8),false,(647177/1000000)⟩⟩, .regular ⟨.polynomial 22,[162, 187, 175, 172, 6, 167, 0],⟨areaIndex (1,3,7),true,(48331/500000)⟩⟩,
   .regular ⟨.polynomial 13,[159, 188, 176, 70, 6, 168, 1],⟨areaIndex (1,4,7),true,(132591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[152, 177, 191, 11, 153, 10],⟨areaIndex (0,5,7),false,(511379/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(511379/1000000)⟩, ⟨areaIndex (1,4,7),true,(132591/1000000)⟩, ⟨areaIndex (1,3,7),true,(48331/500000)⟩,
   ⟨areaIndex (2,5,8),false,(647177/1000000)⟩, ⟨areaIndex (1,5,8),false,(329187/500000)⟩, ⟨areaIndex (0,1,8),true,(310191/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(707/5000)⟩, ⟨areaIndex (2,3,8),true,(171813/1000000)⟩, ⟨areaIndex (1,4,8),true,(130203/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(77939/500000)⟩, ⟨areaIndex (1,2,8),true,(47699/500000)⟩, ⟨areaIndex (0,5,8),false,(61203/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[153, 178, 192, 12, 201, 110, 6],⟨areaIndex (2,4,7),true,(19819/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[133, 164, 101, 9, 208, 151, 150],⟨areaIndex (0,2,8),false,(19079/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 161, 180, 108, 193, 177, 9],⟨areaIndex (2,3,7),true,(38003/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[129, 167, 173, 2, 204, 203],⟨areaIndex (0,2,7),true,(94119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[130, 168, 174, 3, 178, 171, 41],⟨areaIndex (3,7,9),true,(54023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[131, 169, 175, 4, 131],⟨areaIndex (4,5,7),false,(590387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 165, 108, 176, 213, 212, 11],⟨areaIndex (0,1,7),true,(12421/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 166, 168, 170, 151, 7],⟨areaIndex (0,5,8),false,(122403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 167, 169, 171, 195, 194, 10],⟨areaIndex (1,3,8),true,(38973/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 168, 170, 172, 192, 10],⟨areaIndex (1,4,8),true,(130207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 169, 171, 173, 186, 185, 7],⟨areaIndex (2,3,8),true,(34363/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[5, 170, 172, 174, 83, 10],⟨areaIndex (2,4,8),true,(28281/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(28281/200000)⟩, ⟨areaIndex (2,3,8),true,(34363/200000)⟩, ⟨areaIndex (1,4,8),true,(130207/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(38973/250000)⟩, ⟨areaIndex (0,5,8),false,(122403/200000)⟩, ⟨areaIndex (0,1,7),true,(12421/100000)⟩,
   ⟨areaIndex (4,5,7),false,(590387/1000000)⟩, ⟨areaIndex (3,7,9),true,(54023/500000)⟩, ⟨areaIndex (0,2,7),true,(94119/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(38003/250000)⟩, ⟨areaIndex (0,2,8),false,(19079/25000)⟩, ⟨areaIndex (2,4,7),true,(19819/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 171, 173, 175, 179, 49, 7],⟨areaIndex (3,8,9),true,(105913/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 205, 191],⟨areaIndex (0,1,8),true,(31021/100000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 206, 116],⟨areaIndex (0,2,8),true,(286757/1000000)⟩⟩, .regular ⟨.polynomial 4,[147, 5, 178],⟨areaIndex (1,5,8),false,(65837/100000)⟩⟩,
   .regular ⟨.polynomial 6,[142, 4, 179],⟨areaIndex (2,5,8),false,(161793/250000)⟩⟩, .regular ⟨.polynomial 22,[182, 207, 195, 192, 8, 187, 0],⟨areaIndex (1,3,7),true,(12083/125000)⟩⟩,
   .regular ⟨.polynomial 13,[179, 208, 196, 90, 8, 188, 1],⟨areaIndex (1,4,7),true,(132593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[172, 197, 211, 12, 226, 17],⟨areaIndex (0,2,7),false,(531943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[173, 198, 212, 13, 174, 12],⟨areaIndex (0,5,7),false,(511369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[174, 199, 213, 14, 227, 5],⟨areaIndex (1,5,7),false,(228539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[175, 200, 214, 15, 223, 132, 10],⟨areaIndex (2,4,7),true,(12387/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 182, 201, 129, 214, 198, 12],⟨areaIndex (2,3,7),true,(152013/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152013/1000000)⟩, ⟨areaIndex (2,4,7),true,(12387/62500)⟩, ⟨areaIndex (1,5,7),false,(228539/500000)⟩,
   ⟨areaIndex (0,5,7),false,(511369/1000000)⟩, ⟨areaIndex (0,2,7),false,(531943/1000000)⟩, ⟨areaIndex (1,4,7),true,(132593/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12083/125000)⟩, ⟨areaIndex (2,5,8),false,(161793/250000)⟩, ⟨areaIndex (1,5,8),false,(65837/100000)⟩,
   ⟨areaIndex (0,2,8),true,(286757/1000000)⟩, ⟨areaIndex (0,1,8),true,(31021/100000)⟩, ⟨areaIndex (3,8,9),true,(105913/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[150, 188, 194, 1, 150],⟨areaIndex (4,5,7),false,(118077/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 184, 127, 195, 232, 231, 11],⟨areaIndex (0,1,7),true,(124213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 185, 187, 189, 170, 5],⟨areaIndex (0,5,8),false,(612013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 186, 188, 190, 214, 213, 9],⟨areaIndex (1,3,8),true,(77947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 187, 189, 191, 211, 9],⟨areaIndex (1,4,8),true,(4069/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[4, 188, 190, 192, 94, 208, 206],⟨areaIndex (1,8,9),true,(110601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[5, 189, 191, 193, 206, 205, 6],⟨areaIndex (2,3,8),true,(21477/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[6, 190, 192, 194, 103, 8],⟨areaIndex (2,4,8),true,(70703/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 224, 210],⟨areaIndex (0,1,8),true,(310213/1000000)⟩⟩, .regular ⟨.polynomial 4,[165, 4, 196],⟨areaIndex (1,5,8),false,(658369/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[160, 2, 197],⟨areaIndex (2,5,8),false,(647171/1000000)⟩⟩, .regular ⟨.polynomial 22,[200, 225, 213, 210, 7, 205, 0],⟨areaIndex (1,3,7),true,(19333/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(19333/200000)⟩, ⟨areaIndex (2,5,8),false,(647171/1000000)⟩, ⟨areaIndex (1,5,8),false,(658369/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(310213/1000000)⟩, ⟨areaIndex (2,4,8),true,(70703/500000)⟩, ⟨areaIndex (2,3,8),true,(21477/125000)⟩,
   ⟨areaIndex (1,8,9),true,(110601/1000000)⟩, ⟨areaIndex (1,4,8),true,(4069/31250)⟩, ⟨areaIndex (1,3,8),true,(77947/500000)⟩,
   ⟨areaIndex (0,5,8),false,(612013/1000000)⟩, ⟨areaIndex (0,1,7),true,(124213/1000000)⟩, ⟨areaIndex (4,5,7),false,(118077/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[189, 214, 228, 10, 190, 9],⟨areaIndex (0,5,7),false,(511367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[190, 215, 229, 11, 238, 147, 5],⟨areaIndex (2,4,7),true,(198193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[164, 202, 208, 0, 164],⟨areaIndex (2,5,7),false,(12637/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[165, 203, 209, 1, 137, 208],⟨areaIndex (3,5,7),false,(597599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[166, 204, 210, 2, 166],⟨areaIndex (4,5,7),false,(36899/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,7, false⟩,[167, 204, 140, 9, 17, 93, 1],⟨areaIndex (3,7,8),false,(231813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 201, 144, 212, 249, 248, 9],⟨areaIndex (0,1,7),true,(62107/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 202, 204, 206, 230, 229, 7],⟨areaIndex (1,3,8),true,(31179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[3, 203, 205, 207, 3],⟨areaIndex (4,5,8),false,(12637/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[4, 204, 206, 208, 4],⟨areaIndex (5,7,8),false,(12637/31250)⟩⟩,
   .regular ⟨.polynomial 2,[3, 238, 224],⟨areaIndex (0,1,8),true,(155107/500000)⟩⟩, .regular ⟨.polynomial 2,[200, 4, 225],⟨areaIndex (0,7,8),false,(108527/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(108527/250000)⟩, ⟨areaIndex (0,1,8),true,(155107/500000)⟩, ⟨areaIndex (5,7,8),false,(12637/31250)⟩,
   ⟨areaIndex (4,5,8),false,(12637/31250)⟩, ⟨areaIndex (1,3,8),true,(31179/200000)⟩, ⟨areaIndex (0,1,7),true,(62107/500000)⟩,
   ⟨areaIndex (3,7,8),false,(231813/500000)⟩, ⟨areaIndex (4,5,7),false,(36899/62500)⟩, ⟨areaIndex (3,5,7),false,(597599/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(12637/31250)⟩, ⟨areaIndex (2,4,7),true,(198193/1000000)⟩, ⟨areaIndex (0,5,7),false,(511367/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(65355256447/100000000000)⟩, ⟨areaIndex (0,1,3),true,(170593/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(295519/1000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(62107/500000)⟩,
   ⟨areaIndex (0,1,7),false,(232661/500000)⟩, ⟨areaIndex (0,1,8),true,(155107/500000)⟩, ⟨areaIndex (0,1,8),false,(81415140897/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,9),false,(20426170927/25000000000)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(94119/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(531943/1000000)⟩, ⟨areaIndex (0,2,8),true,(286757/1000000)⟩, ⟨areaIndex (0,2,8),false,(19079/25000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩,
   ⟨areaIndex (0,3,4),false,(334607913/500000000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(133519/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(29800516971/100000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),false,(511367/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),false,(612013/1000000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),false,(108527/250000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(132583104101/250000000000)⟩, ⟨areaIndex (1,2,8),true,(47699/500000)⟩, ⟨areaIndex (1,2,8),false,(694033/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(233959070339/500000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(16124768847/25000000000)⟩, ⟨areaIndex (1,3,5),true,(52973/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(19333/200000)⟩, ⟨areaIndex (1,3,7),false,(610957/1000000)⟩, ⟨areaIndex (1,3,8),true,(31179/200000)⟩,
   ⟨areaIndex (1,3,8),false,(764063/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(132593/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(475327/1000000)⟩, ⟨areaIndex (1,4,8),true,(4069/31250)⟩, ⟨areaIndex (1,4,8),false,(491523/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(122309/1000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,7),true,(25661/250000)⟩,
   ⟨areaIndex (1,5,7),false,(228539/500000)⟩, ⟨areaIndex (1,5,8),true,(72161/250000)⟩, ⟨areaIndex (1,5,8),false,(658369/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(175426260319/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(191609486981/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(281727/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(604781646377/1000000000000)⟩,
   ⟨areaIndex (1,8,9),true,(110601/1000000)⟩, ⟨areaIndex (1,8,9),false,(399289217091/500000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(9391/31250)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(152013/1000000)⟩, ⟨areaIndex (2,3,7),false,(22239/40000)⟩, ⟨areaIndex (2,3,8),true,(21477/125000)⟩,
   ⟨areaIndex (2,3,8),false,(153703/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(198193/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(509577/1000000)⟩, ⟨areaIndex (2,4,8),true,(70703/500000)⟩, ⟨areaIndex (2,4,8),false,(502939/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(12637/31250)⟩, ⟨areaIndex (2,5,8),true,(142819/500000)⟩, ⟨areaIndex (2,5,8),false,(647171/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9499/100000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩,
   ⟨areaIndex (2,7,8),false,(281727/1000000)⟩, ⟨areaIndex (2,7,9),true,(46669/500000)⟩, ⟨areaIndex (2,7,9),false,(90217/200000)⟩,
   ⟨areaIndex (2,8,9),true,(46683/500000)⟩, ⟨areaIndex (2,8,9),false,(102499/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (3,4,7),true,(101597/1000000)⟩, ⟨areaIndex (3,4,7),false,(26761/62500)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(360433/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(597599/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(15993/100000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(231813/500000)⟩, ⟨areaIndex (3,7,9),true,(54023/500000)⟩, ⟨areaIndex (3,7,9),false,(566989/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(105913/1000000)⟩, ⟨areaIndex (3,8,9),false,(22643/40000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),false,(36899/62500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(12637/31250)⟩,
   ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩, ⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(275089/1000000)⟩, ⟨areaIndex (4,7,9),true,(15807/125000)⟩, ⟨areaIndex (4,7,9),false,(36549/62500)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(256933/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),false,(12637/31250)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(564553/1000000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage1
