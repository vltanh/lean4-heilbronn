module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(118799/250000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((171753/500000),(1165687/2000000)), ((644667/1000000),(1)), ((21133/200000),(323581/500000)), ((119863/1000000),(560531/1000000)), ((514651/1000000),(429103/500000)), ((47859/250000),(606293/1000000)), ((8261/62500),(185757/500000)), ((627749/1000000),(420219/500000)), ((746931/1000000),(1)), ((119863/1000000),(137507/250000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(1138223309893/2000000000000)⟩, ⟨areaIndex (3,5,9),false,(810672417/1000000000)⟩, ⟨areaIndex (2,4,9),false,(70896932243/125000000000)⟩,
   ⟨areaIndex (2,4,5),false,(1377986741511/2000000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(319016843/500000000)⟩,
   ⟨areaIndex (1,8,9),false,(748433813487/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(865800260107/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,8),false,(186835095291/250000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(28823/40000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(178281267453/250000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(1691539812979/2000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(213966118727/250000000000)⟩, ⟨areaIndex (0,1,8),false,(653332061/1953125000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(244078787557/500000000000)⟩, ⟨areaIndex (0,1,3),false,(81120428661/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(171753/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(29877678147/200000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(64060247289/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(157282774067/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(867871399/2000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(136564922663/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(55959818049/125000000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (1138223309893/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (810672417/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (70896932243/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (1377986741511/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (319016843/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (748433813487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (865800260107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (186835095291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (28823/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (1025964259119/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (178281267453/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (1691539812979/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (213966118727/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (653332061/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (244078787557/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (81120428661/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (171753/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (598947447487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (29877678147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (64060247289/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (157282774067/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (867871399/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (136564922663/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (55959818049/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,8) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,4) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,8,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,5,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,4,5,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,0,5,6,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨6,0,1,4,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨6,0,1,5,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,0,1,6,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,1,4,5,6⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨8,4,5,6,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨8,4,5,6,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 2 1 3 4 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 8 1 4 5 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 4 3 5 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 6 0 4 5 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 4 0 1 5 6

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 5 0 2 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 6 0 1 2 3

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 6 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 7 1 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 6 0 1 2 4

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 8 0 1 3 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,4,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,4,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,1,5,6)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,1,6,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,4,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,5,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,5,6,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,5,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,5,6,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,5,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,5,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,5,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[(0,1,5)]), ((1),[(1,4,5)]), ((-93/125),[])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,4,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((1),[(0,1,5),(0,1,8)]), ((-2697/5000),[(0,1,5)]), ((-2697/5000),[(0,5,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 1) (c := 8) (d := 5) (sg := true) (ps := [6]) (i := 0) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-1),[(0,5,6)]), ((1),[(4,5,6)]), ((-449/1000),[])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,6,4,5)) (ps := [8]) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((1),[(0,1,8),(0,7,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,7)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((1),[(1,4,5),(4,5,7)]), ((-1023/1000),[(1,4,5)]), ((-1023/1000),[(1,5,7)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1901641/1000000),[(0,1,4)]), ((1901641/1000000),[(0,1,3)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (2,3,4) true true
          [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (598947447487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((547/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (547/1000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms65 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-20164/15625),[(0,1,8)]), ((20164/15625),[(0,1,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 8) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms66 : SignedPoly := [((1),[(1,3,4),(1,3,6)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(3,4,6)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 6) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 6) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,5,6) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 6) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms67 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (0,2,8) 6

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,2,3) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,3,4) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,4,5) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (3,5,7) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (4,5,7) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨1,0,3,5,6⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨1,0,5,6,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 8 1 2 5 6

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 8 1 3 4 5

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 1 5 0 2 6 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 1 6 4 5 8 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 3 4 5 7 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 5 8 2 3 4 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 6 8 0 1 3 4

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (0,2,3,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,2,6,8)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (0,3,5,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,3,7,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,4,5,6)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,4,5,8)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (1,4,5,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (2,3,4,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (3,5,6,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def terms101 : SignedPoly := [((-1),[(1,2,5),(1,5,8)]), ((-1023/1000),[(1,2,5)]), ((1023/1000),[(1,2,8)])]

def clause101 : Clause := [(terms101.index facts).getD []]

theorem clause101_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause101).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms101 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms101,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms102 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause102 : Clause := [(terms102.index facts).getD []]

theorem clause102_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause102).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms102 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms102,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation103 : Relation := .fan (0,2,3) 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (0,3,9) 7

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .fan (0,4,5) 8

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (1,4,5) 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (4,5,6) 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨1,0,4,5,6⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨1,2,3,4,5⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨5,0,1,4,7⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .affine (1,5,7,8)

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (4,5,6,8)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (0,2,5,8)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .fan (1,3,5) 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .affine (1,3,5,8)

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .fan (2,3,5) 7

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .affine (2,3,5,7)

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 0 8 2 3 4 5

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .six 6 8 2 3 4 5

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .affine (0,1,5,8)

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .fan (2,8,9) 7

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .six 8 9 2 4 5 6

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .affine (1,2,5,8)

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .fan (2,3,8) 7

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .plucker ⟨1,0,2,6,8⟩

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .plucker ⟨6,1,2,5,8⟩

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .plucker ⟨8,2,4,5,6⟩

def clause141 : Clause := [(relation141.index facts true).getD []]

def relation142 : Relation := .six 1 6 0 2 5 8

def clause142 : Clause := [(relation142.index facts false).getD []]

def relation143 : Relation := .six 1 6 0 5 7 8

def clause143 : Clause := [(relation143.index facts true).getD []]

def relation144 : Relation := .six 2 5 3 4 6 8

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .six 4 8 2 3 5 6

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .six 5 6 0 1 2 3

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .six 5 7 0 1 2 9

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .six 5 8 0 1 4 7

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .six 5 8 2 3 7 9

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .six 6 8 0 1 2 3

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .six 6 8 0 1 2 9

def clause151 : Clause := [(relation151.index facts true).getD []]

def relation152 : Relation := .six 7 8 0 1 2 9

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .six 7 9 0 1 2 8

def clause153 : Clause := [(relation153.index facts false).getD []]

def relation154 : Relation := .affine (1,3,7,9)

def clause154 : Clause := [(relation154.index facts true).getD []]

def relation155 : Relation := .affine (2,4,7,9)

def clause155 : Clause := [(relation155.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hbox hs,
   clause65_holds S hs,
   clause66_holds S hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   clause101_holds S hs,
   clause102_holds S hs,
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[24, 79, 69],⟨areaIndex (1,4,6),false,(151079/500000)⟩⟩, .regular ⟨.polynomial 1,[24, 80, 56],⟨areaIndex (0,5,6),false,(168187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 81, 68],⟨areaIndex (1,6,8),false,(148507/1000000)⟩⟩, .regular ⟨.polynomial 3,[23, 77, 72],⟨areaIndex (2,4,6),false,(65977/100000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 69, 30],⟨areaIndex (0,7,8),false,(21383/40000)⟩⟩, .regular ⟨.polynomial 5,[59, 57, 34],⟨areaIndex (1,5,9),true,(83847/250000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 75, 85, 76, 4],⟨areaIndex (0,1,4),true,(308549/1000000)⟩⟩, .regular ⟨.polynomial 7,[88, 67, 0, 70, 32],⟨areaIndex (1,2,4),true,(38967/200000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 67, 88, 71, 33],⟨areaIndex (1,2,5),true,(26263/125000)⟩⟩, .regular ⟨.polynomial 9,[90, 66, 86, 72, 34],⟨areaIndex (1,2,8),true,(165847/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 7, 87, 65, 89],⟨areaIndex (1,5,8),false,(286583/1000000)⟩⟩, .regular ⟨.polynomial 11,[87, 56, 86, 59, 16],⟨areaIndex (0,2,7),true,(24227/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(24227/200000)⟩, ⟨areaIndex (1,5,8),false,(286583/1000000)⟩, ⟨areaIndex (1,2,8),true,(165847/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26263/125000)⟩, ⟨areaIndex (1,2,4),true,(38967/200000)⟩, ⟨areaIndex (0,1,4),true,(308549/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(83847/250000)⟩, ⟨areaIndex (0,7,8),false,(21383/40000)⟩, ⟨areaIndex (2,4,6),false,(65977/100000)⟩,
   ⟨areaIndex (1,6,8),false,(148507/1000000)⟩, ⟨areaIndex (0,5,6),false,(168187/1000000)⟩, ⟨areaIndex (1,4,6),false,(151079/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 57, 60, 58, 17],⟨areaIndex (2,5,7),true,(151227/1000000)⟩⟩, .regular ⟨.polynomial 13,[73, 61, 71, 63, 25],⟨areaIndex (3,4,7),true,(98281/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[89, 49, 84, 59, 17],⟨areaIndex (0,4,7),true,(218941/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 54, 74, 2, 19],⟨areaIndex (1,5,7),true,(80961/500000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 44, 10, 54, 17],⟨areaIndex (1,5,8),true,(110649/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 45, 61, 55, 18],⟨areaIndex (2,5,8),true,(55811/500000)⟩⟩,
   .regular ⟨.polynomial 18,[97, 54, 87, 73, 16],⟨areaIndex (1,4,6),true,(205699/1000000)⟩⟩, .regular ⟨.polynomial 19,[98, 50, 85, 74, 16],⟨areaIndex (0,5,6),true,(116479/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[99, 51, 86, 75, 18],⟨areaIndex (1,6,8),true,(102849/1000000)⟩⟩, .regular ⟨.polynomial 19,[19, 18, 87, 76, 100],⟨areaIndex (5,6,8),false,(17557/100000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 73, 86, 1, 44],⟨areaIndex (6,8,9),true,(3267/20000)⟩⟩, .regular ⟨.polynomial 21,[80, 51, 74, 61, 12],⟨areaIndex (3,8,9),true,(194481/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(194481/1000000)⟩, ⟨areaIndex (6,8,9),true,(3267/20000)⟩, ⟨areaIndex (5,6,8),false,(17557/100000)⟩,
   ⟨areaIndex (1,6,8),true,(102849/1000000)⟩, ⟨areaIndex (0,5,6),true,(116479/1000000)⟩, ⟨areaIndex (1,4,6),true,(205699/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55811/500000)⟩, ⟨areaIndex (1,5,8),true,(110649/1000000)⟩, ⟨areaIndex (1,5,7),true,(80961/500000)⟩,
   ⟨areaIndex (0,4,7),true,(218941/1000000)⟩, ⟨areaIndex (3,4,7),true,(98281/1000000)⟩, ⟨areaIndex (2,5,7),true,(151227/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[7, 57, 3, 58, 2],⟨areaIndex (1,4,8),true,(11309/100000)⟩⟩, .regular ⟨.polynomial 23,[59, 52, 58, 55, 3],⟨areaIndex (4,7,8),true,(24631/250000)⟩⟩,
   .regular ⟨.polynomial 24,[60, 3, 59, 54, 4],⟨areaIndex (4,8,9),true,(135789/1000000)⟩⟩, .regular ⟨.polynomial 25,[87, 15, 13, 108, 85, 102, 48],⟨areaIndex (1,4,7),true,(60371/500000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 105, 12, 96, 0, 95, 36],⟨areaIndex (0,7,8),true,(5583/31250)⟩⟩, .regular ⟨.polynomial 27,[68, 4, 59, 89, 67, 1, 37],⟨areaIndex (3,7,8),true,(1783/12500)⟩⟩,
   .regular ⟨.polynomial 28,[100, 83, 65, 109, 15, 85, 29],⟨areaIndex (0,5,7),true,(239131/1000000)⟩⟩, .regular ⟨.polynomial 29,[86, 102, 11, 91, 110, 73, 54],⟨areaIndex (3,4,6),true,(238841/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[107, 70, 100, 81, 105, 74, 49],⟨areaIndex (2,4,8),true,(37529/250000)⟩⟩, .regular ⟨.polynomial 31,[114, 1, 96, 102, 109, 14, 29],⟨areaIndex (0,1,3),true,(192523/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[97, 70, 83, 15, 25, 2, 45],⟨areaIndex (2,4,6),true,(54693/200000)⟩⟩, .regular ⟨.polynomial 33,[98, 70, 94, 80, 26, 21, 39],⟨areaIndex (1,4,7),true,(165333/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(165333/1000000)⟩, ⟨areaIndex (2,4,6),true,(54693/200000)⟩, ⟨areaIndex (0,1,3),true,(192523/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(37529/250000)⟩, ⟨areaIndex (3,4,6),true,(238841/1000000)⟩, ⟨areaIndex (0,5,7),true,(239131/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1783/12500)⟩, ⟨areaIndex (0,7,8),true,(5583/31250)⟩, ⟨areaIndex (1,4,7),true,(60371/500000)⟩,
   ⟨areaIndex (4,8,9),true,(135789/1000000)⟩, ⟨areaIndex (4,7,8),true,(24631/250000)⟩, ⟨areaIndex (1,4,8),true,(11309/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[117, 72, 28, 16, 111, 91, 60],⟨areaIndex (2,5,6),true,(18493/100000)⟩⟩, .regular ⟨.polynomial 35,[3, 67, 95, 104, 115, 75, 26],⟨areaIndex (0,3,7),true,(24567/200000)⟩⟩,
   .regular ⟨.polynomial 36,[117, 107, 19],⟨areaIndex (0,1,4),true,(391699/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 61, 107],⟨areaIndex (1,4,8),true,(9387/62500)⟩⟩,
   .regular ⟨.polynomial 38,[119, 20, 95],⟨areaIndex (0,1,5),true,(302479/1000000)⟩⟩, .regular ⟨.polynomial 39,[120, 107, 20],⟨areaIndex (0,1,8),true,(288849/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[116, 111, 7],⟨areaIndex (0,2,4),true,(91893/200000)⟩⟩, .regular ⟨.polynomial 41,[117, 23, 6],⟨areaIndex (0,2,5),true,(394409/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[29, 109, 76],⟨areaIndex (0,4,9),true,(404941/1000000)⟩⟩, .regular ⟨.polynomial 43,[43, 111, 23],⟨areaIndex (0,5,8),false,(250757/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 111, 75],⟨areaIndex (0,5,9),true,(425131/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 60, 75],⟨areaIndex (0,5,9),false,(219583/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),false,(219583/250000)⟩, ⟨areaIndex (0,5,9),true,(425131/1000000)⟩, ⟨areaIndex (0,5,8),false,(250757/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(404941/1000000)⟩, ⟨areaIndex (0,2,5),true,(394409/1000000)⟩, ⟨areaIndex (0,2,4),true,(91893/200000)⟩,
   ⟨areaIndex (0,1,8),true,(288849/1000000)⟩, ⟨areaIndex (0,1,5),true,(302479/1000000)⟩, ⟨areaIndex (1,4,8),true,(9387/62500)⟩,
   ⟨areaIndex (0,1,4),true,(391699/1000000)⟩, ⟨areaIndex (0,3,7),true,(24567/200000)⟩, ⟨areaIndex (2,5,6),true,(18493/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[12, 100, 80],⟨areaIndex (1,4,9),true,(351333/1000000)⟩⟩, .regular ⟨.polynomial 47,[104, 46, 27],⟨areaIndex (1,5,8),false,(231077/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 56, 78],⟨areaIndex (1,5,9),false,(886511/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 33, 85],⟨areaIndex (2,4,5),true,(177369/500000)⟩⟩,
   .regular ⟨.polynomial 50,[39, 95, 81],⟨areaIndex (2,5,9),true,(337227/1000000)⟩⟩, .regular ⟨.polynomial 51,[91, 23, 83],⟨areaIndex (3,5,7),true,(1027/3125)⟩⟩,
   .regular ⟨.polynomial 52,[92, 30, 82],⟨areaIndex (3,5,9),true,(380481/1000000)⟩⟩, .regular ⟨.polynomial 53,[89, 29, 85],⟨areaIndex (4,5,7),true,(71131/250000)⟩⟩,
   .regular ⟨.polynomial 54,[90, 29, 84],⟨areaIndex (4,5,9),true,(321789/1000000)⟩⟩, .regular ⟨.polynomial 55,[80],⟨areaIndex (1,4,5),true,(389813/1000000)⟩⟩,
   .support 56 ⟨areaIndex (0,1,5), areaIndex (0,1,8), areaIndex (0,5,8), (2697/5000)⟩ [17, 80] ⟨areaIndex (0,5,8),true,(57449/500000)⟩, .regular ⟨.polynomial 57,[81],⟨areaIndex (1,8,9),true,(409493/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(409493/1000000)⟩, ⟨areaIndex (0,5,8),true,(57449/500000)⟩, ⟨areaIndex (1,4,5),true,(389813/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(321789/1000000)⟩, ⟨areaIndex (4,5,7),true,(71131/250000)⟩, ⟨areaIndex (3,5,9),true,(380481/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1027/3125)⟩, ⟨areaIndex (2,5,9),true,(337227/1000000)⟩, ⟨areaIndex (2,4,5),true,(177369/500000)⟩,
   ⟨areaIndex (1,5,9),false,(886511/1000000)⟩, ⟨areaIndex (1,5,8),false,(231077/1000000)⟩, ⟨areaIndex (1,4,9),true,(351333/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[58],⟨areaIndex (4,5,6),true,(280813/1000000)⟩⟩, .support 59 ⟨areaIndex (0,1,8), areaIndex (0,7,8), areaIndex (0,1,7), (1023/1000)⟩ [19, 56] ⟨areaIndex (0,1,7),true,(137909/1000000)⟩,
   .support 60 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [4, 62] ⟨areaIndex (1,5,7),true,(172953/1000000)⟩, .regular ⟨.polynomial 61,[126],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 62,[23],⟨areaIndex (0,4,5),true,(302479/1000000)⟩⟩, .regular ⟨.polynomial 63,[107],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 63,[115],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[90, 122, 47, 146, 148, 3],⟨areaIndex (1,2,6),true,(97677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[91, 123, 48, 147, 34, 127],⟨areaIndex (1,3,6),true,(3371/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,8, false⟩,[92, 124, 49, 148, 27, 52],⟨areaIndex (1,6,8),true,(104897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[93, 125, 50, 149, 146, 133, 119],⟨areaIndex (2,3,6),true,(25961/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[94, 126, 51, 150, 28, 63, 19],⟨areaIndex (2,4,6),true,(153153/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(153153/500000)⟩, ⟨areaIndex (2,3,6),true,(25961/62500)⟩, ⟨areaIndex (1,6,8),true,(104897/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(3371/15625)⟩, ⟨areaIndex (1,2,6),true,(97677/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,5),true,(302479/1000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(172953/1000000)⟩, ⟨areaIndex (0,1,7),true,(137909/1000000)⟩, ⟨areaIndex (4,5,6),true,(280813/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[95, 127, 52, 151, 28, 8],⟨areaIndex (2,5,6),true,(97657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[96, 128, 53, 152, 61, 135, 60],⟨areaIndex (2,6,7),true,(28919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,9, false⟩,[97, 129, 54, 153, 146, 135, 21],⟨areaIndex (2,6,9),true,(157127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[98, 130, 55, 154, 146, 135, 117],⟨areaIndex (3,4,6),true,(126209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[99, 131, 56, 155, 38, 134, 22],⟨areaIndex (3,6,7),true,(81353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[100, 132, 57, 156, 92, 85],⟨areaIndex (4,5,6),false,(411461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,9, true⟩,[101, 133, 58, 157, 33, 29, 21],⟨areaIndex (4,6,9),true,(176669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, true⟩,[101, 9, 145, 158, 104, 89],⟨areaIndex (1,3,6),false,(254357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[96, 117, 145, 42, 161, 143, 141],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[96, 115, 22, 149, 95, 33],⟨areaIndex (0,8,9),false,(90031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[97, 116, 23, 150, 20, 46, 19],⟨areaIndex (1,7,8),true,(37601/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 109, 148, 54, 154, 124, 123],⟨areaIndex (3,4,7),true,(58129/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58129/500000)⟩, ⟨areaIndex (1,7,8),true,(37601/250000)⟩, ⟨areaIndex (0,8,9),false,(90031/125000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,3,6),false,(254357/500000)⟩, ⟨areaIndex (4,6,9),true,(176669/500000)⟩,
   ⟨areaIndex (4,5,6),false,(411461/1000000)⟩, ⟨areaIndex (3,6,7),true,(81353/500000)⟩, ⟨areaIndex (3,4,6),true,(126209/500000)⟩,
   ⟨areaIndex (2,6,9),true,(157127/1000000)⟩, ⟨areaIndex (2,6,7),true,(28919/250000)⟩, ⟨areaIndex (2,5,6),true,(97657/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[93, 121, 136, 142, 65, 8, 5],⟨areaIndex (4,6,7),true,(14461/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,9, true⟩,[93, 119, 68, 45, 92, 34],⟨areaIndex (1,8,9),false,(370563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[94, 120, 69, 46, 146, 128],⟨areaIndex (3,4,8),true,(23301/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[95, 121, 70, 47, 145, 3, 33],⟨areaIndex (3,7,8),true,(158137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[96, 122, 71, 48, 144, 128, 33],⟨areaIndex (3,8,9),true,(196759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 115, 141, 6, 149, 2, 129],⟨areaIndex (3,4,7),true,(135807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[95, 0, 135, 138, 171, 56, 51],⟨areaIndex (0,1,7),true,(37761/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[96, 1, 136, 139, 27, 150, 33],⟨areaIndex (1,5,7),true,(346187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[97, 2, 137, 140, 24, 23, 73],⟨areaIndex (1,6,7),true,(130631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[98, 3, 138, 141, 142, 41],⟨areaIndex (2,5,7),true,(4777/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[99, 4, 139, 142, 28, 136],⟨areaIndex (3,5,7),false,(157259/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[100, 5, 140, 143, 98, 28],⟨areaIndex (4,5,7),false,(532741/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(532741/1000000)⟩, ⟨areaIndex (3,5,7),false,(157259/250000)⟩, ⟨areaIndex (2,5,7),true,(4777/31250)⟩,
   ⟨areaIndex (1,6,7),true,(130631/1000000)⟩, ⟨areaIndex (1,5,7),true,(346187/1000000)⟩, ⟨areaIndex (0,1,7),true,(37761/250000)⟩,
   ⟨areaIndex (3,4,7),true,(135807/1000000)⟩, ⟨areaIndex (3,8,9),true,(196759/1000000)⟩, ⟨areaIndex (3,7,8),true,(158137/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23301/250000)⟩, ⟨areaIndex (1,8,9),false,(370563/500000)⟩, ⟨areaIndex (4,6,7),true,(14461/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[98, 128, 139, 141, 52, 31, 49],⟨areaIndex (0,5,7),true,(5276/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[99, 129, 140, 142, 87, 57, 37],⟨areaIndex (1,7,8),true,(48819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[3, 128, 10, 136, 158, 106, 62],⟨areaIndex (1,4,8),false,(20119/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 129, 11, 137, 158, 7],⟨areaIndex (1,5,8),true,(36049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 130, 12, 138, 149, 6],⟨areaIndex (2,5,8),true,(31301/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[102, 129, 12, 139, 30, 28, 26],⟨areaIndex (2,6,8),true,(196021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,1,3, false⟩,[24, 133, 135, 136, 162, 161, 33],⟨areaIndex (1,3,8),true,(71699/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[25, 134, 136, 137, 148, 9, 29],⟨areaIndex (2,7,8),true,(13957/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[26, 135, 137, 138, 14, 50, 27],⟨areaIndex (3,7,8),true,(185471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,4,7, true⟩,[27, 136, 138, 139, 49, 20],⟨areaIndex (4,7,8),true,(23321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[10, 136, 0, 140, 87, 161, 13],⟨areaIndex (1,6,8),true,(59621/500000)⟩⟩, .support 64 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1901641/1000000)⟩ [68, 125] ⟨areaIndex (0,1,3),true,(244809/1000000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(244809/1000000)⟩, ⟨areaIndex (1,6,8),true,(59621/500000)⟩, ⟨areaIndex (4,7,8),true,(23321/200000)⟩,
   ⟨areaIndex (3,7,8),true,(185471/1000000)⟩, ⟨areaIndex (2,7,8),true,(13957/125000)⟩, ⟨areaIndex (1,3,8),true,(71699/200000)⟩,
   ⟨areaIndex (2,6,8),true,(196021/1000000)⟩, ⟨areaIndex (2,5,8),true,(31301/250000)⟩, ⟨areaIndex (1,5,8),true,(36049/250000)⟩,
   ⟨areaIndex (1,4,8),false,(20119/62500)⟩, ⟨areaIndex (1,7,8),true,(48819/250000)⟩, ⟨areaIndex (0,5,7),true,(5276/15625)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 65 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (20164/15625)⟩ [66, 26] ⟨areaIndex (0,1,9),true,(127637/1000000)⟩, .support 66 ⟨areaIndex (1,3,4), areaIndex (1,3,6), areaIndex (3,4,6), (20164/15625)⟩ [169, 29] ⟨areaIndex (3,4,6),true,(131439/500000)⟩,
   .regular ⟨.polynomial 67,[6, 140],⟨areaIndex (2,3,5),true,(355753/500000)⟩⟩, .regular ⟨.polynomial 2,[190, 177, 4],⟨areaIndex (0,1,8),true,(152621/500000)⟩⟩,
   .regular ⟨.polynomial 3,[186, 181, 40],⟨areaIndex (0,2,4),true,(246153/500000)⟩⟩, .regular ⟨.polynomial 68,[187, 179, 11],⟨areaIndex (0,2,8),true,(382021/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[33, 172, 162],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 5,[23, 167, 144],⟨areaIndex (1,5,9),true,(532187/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[164, 161, 26],⟨areaIndex (2,3,4),true,(321807/1000000)⟩⟩, .regular ⟨.polynomial 71,[84, 16, 151],⟨areaIndex (2,4,5),true,(1151/3125)⟩⟩,
   .regular ⟨.polynomial 72,[156, 13, 148],⟨areaIndex (3,5,7),true,(371471/1000000)⟩⟩, .regular ⟨.polynomial 73,[153, 13, 149],⟨areaIndex (4,5,7),true,(60521/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(60521/200000)⟩, ⟨areaIndex (3,5,7),true,(371471/1000000)⟩, ⟨areaIndex (2,4,5),true,(1151/3125)⟩,
   ⟨areaIndex (2,3,4),true,(321807/1000000)⟩, ⟨areaIndex (1,5,9),true,(532187/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩,
   ⟨areaIndex (0,2,8),true,(382021/1000000)⟩, ⟨areaIndex (0,2,4),true,(246153/500000)⟩, ⟨areaIndex (0,1,8),true,(152621/500000)⟩,
   ⟨areaIndex (2,3,5),true,(355753/500000)⟩, ⟨areaIndex (3,4,6),true,(131439/500000)⟩, ⟨areaIndex (0,1,9),true,(127637/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 7,[201, 180, 81, 5, 145],⟨areaIndex (1,2,4),true,(121923/500000)⟩⟩, .regular ⟨.polynomial 74,[13, 176, 200, 180, 144],⟨areaIndex (1,3,6),true,(229473/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[201, 6, 13, 177, 145],⟨areaIndex (1,6,9),true,(43313/250000)⟩⟩, .regular ⟨.polynomial 11,[199, 168, 10, 171, 128],⟨areaIndex (0,2,7),true,(3191/25000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 169, 172, 6, 129],⟨areaIndex (2,5,7),true,(31479/200000)⟩⟩, .regular ⟨.polynomial 76,[8, 6, 173, 167, 59],⟨areaIndex (3,4,7),true,(28267/200000)⟩⟩,
   .regular ⟨.polynomial 77,[87, 168, 61, 186, 134],⟨areaIndex (0,3,4),true,(2877/10000)⟩⟩, .regular ⟨.polynomial 78,[77, 61, 63, 165, 186],⟨areaIndex (2,5,8),false,(58379/200000)⟩⟩,
   .regular ⟨.polynomial 79,[17, 158, 3, 166, 33],⟨areaIndex (2,5,8),true,(64231/500000)⟩⟩, .regular ⟨.polynomial 18,[208, 68, 198, 184, 127],⟨areaIndex (1,4,6),true,(103351/500000)⟩⟩,
   .regular ⟨.polynomial 80,[18, 164, 198, 30, 31],⟨areaIndex (0,5,8),true,(25969/200000)⟩⟩, .regular ⟨.polynomial 80,[19, 165, 199, 31, 85],⟨areaIndex (1,4,8),true,(83343/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(83343/500000)⟩, ⟨areaIndex (0,5,8),true,(25969/200000)⟩, ⟨areaIndex (1,4,6),true,(103351/500000)⟩,
   ⟨areaIndex (2,5,8),true,(64231/500000)⟩, ⟨areaIndex (2,5,8),false,(58379/200000)⟩, ⟨areaIndex (0,3,4),true,(2877/10000)⟩,
   ⟨areaIndex (3,4,7),true,(28267/200000)⟩, ⟨areaIndex (2,5,7),true,(31479/200000)⟩, ⟨areaIndex (0,2,7),true,(3191/25000)⟩,
   ⟨areaIndex (1,6,9),true,(43313/250000)⟩, ⟨areaIndex (1,3,6),true,(229473/1000000)⟩, ⟨areaIndex (1,2,4),true,(121923/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 81,[18, 166, 200, 3, 86],⟨areaIndex (2,4,8),true,(94663/500000)⟩⟩, .regular ⟨.polynomial 82,[30, 163, 35, 171, 83],⟨areaIndex (3,7,8),true,(27859/125000)⟩⟩,
   .regular ⟨.polynomial 21,[31, 162, 74, 172, 84],⟨areaIndex (3,8,9),true,(154543/500000)⟩⟩, .regular ⟨.polynomial 83,[3, 165, 37, 169, 85],⟨areaIndex (4,7,8),true,(36419/250000)⟩⟩,
   .regular ⟨.polynomial 84,[4, 164, 76, 170, 86],⟨areaIndex (4,8,9),true,(23189/100000)⟩⟩, .regular ⟨.polynomial 85,[73, 203, 192, 23, 69, 6, 159],⟨areaIndex (2,5,6),true,(221693/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[198, 7, 180, 26, 197, 206, 146],⟨areaIndex (0,3,8),true,(122881/500000)⟩⟩, .regular ⟨.polynomial 87,[213, 39, 205, 75, 25, 194, 162],⟨areaIndex (2,6,8),true,(52857/250000)⟩⟩,
   .regular ⟨.polynomial 88,[174, 17, 168, 10, 3, 195, 137],⟨areaIndex (4,5,9),true,(95789/250000)⟩⟩, .regular ⟨.polynomial 89,[21, 188, 170, 24, 0, 189, 75],⟨areaIndex (4,7,9),true,(103311/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 81, 31, 12, 78, 32, 153],⟨areaIndex (2,4,6),true,(307957/1000000)⟩⟩, .regular ⟨.polynomial 33,[28, 23, 202, 188, 79, 17, 77],⟨areaIndex (1,4,7),true,(208399/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(208399/1000000)⟩, ⟨areaIndex (2,4,6),true,(307957/1000000)⟩, ⟨areaIndex (4,7,9),true,(103311/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(95789/250000)⟩, ⟨areaIndex (2,6,8),true,(52857/250000)⟩, ⟨areaIndex (0,3,8),true,(122881/500000)⟩,
   ⟨areaIndex (2,5,6),true,(221693/1000000)⟩, ⟨areaIndex (4,8,9),true,(23189/100000)⟩, ⟨areaIndex (4,7,8),true,(36419/250000)⟩,
   ⟨areaIndex (3,8,9),true,(154543/500000)⟩, ⟨areaIndex (3,7,8),true,(27859/125000)⟩, ⟨areaIndex (2,4,8),true,(94663/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[36, 174, 202, 13, 53, 182, 94],⟨areaIndex (0,3,7),true,(105787/500000)⟩⟩, .regular ⟨.polynomial 90,[28, 175, 190, 183, 193, 179, 17],⟨areaIndex (3,4,7),true,(161791/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[38, 179, 206, 212, 19, 39, 170],⟨areaIndex (3,6,8),true,(39917/200000)⟩⟩, .regular ⟨.polynomial 36,[226, 216, 17],⟨areaIndex (0,1,4),true,(196351/500000)⟩⟩,
   .regular ⟨.polynomial 92,[24, 3, 196],⟨areaIndex (0,2,3),true,(216107/500000)⟩⟩, .regular ⟨.polynomial 40,[223, 218, 6],⟨areaIndex (0,2,4),true,(493957/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[224, 130, 12],⟨areaIndex (0,2,5),true,(107793/250000)⟩⟩, .regular ⟨.polynomial 93,[225, 217, 11],⟨areaIndex (0,2,8),true,(99357/250000)⟩⟩,
   .regular ⟨.polynomial 94,[13, 21, 190],⟨areaIndex (0,3,5),true,(468607/1000000)⟩⟩, .regular ⟨.polynomial 95,[8, 218, 190],⟨areaIndex (0,3,9),true,(198787/500000)⟩⟩,
   .regular ⟨.polynomial 96,[223, 152, 76],⟨areaIndex (0,4,5),false,(60831/125000)⟩⟩, .regular ⟨.polynomial 97,[223, 24, 189],⟨areaIndex (0,4,5),true,(63169/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(63169/200000)⟩, ⟨areaIndex (0,4,5),false,(60831/125000)⟩, ⟨areaIndex (0,3,9),true,(198787/500000)⟩,
   ⟨areaIndex (0,3,5),true,(468607/1000000)⟩, ⟨areaIndex (0,2,8),true,(99357/250000)⟩, ⟨areaIndex (0,2,5),true,(107793/250000)⟩,
   ⟨areaIndex (0,2,4),true,(493957/1000000)⟩, ⟨areaIndex (0,2,3),true,(216107/500000)⟩, ⟨areaIndex (0,1,4),true,(196351/500000)⟩,
   ⟨areaIndex (3,6,8),true,(39917/200000)⟩, ⟨areaIndex (3,4,7),true,(161791/1000000)⟩, ⟨areaIndex (0,3,7),true,(105787/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[110, 74, 184],⟨areaIndex (0,5,9),false,(175601/200000)⟩⟩, .regular ⟨.polynomial 98,[25, 57, 191],⟨areaIndex (1,4,5),true,(201941/500000)⟩⟩,
   .regular ⟨.polynomial 99,[206, 203, 12],⟨areaIndex (2,3,4),true,(347791/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 30, 193],⟨areaIndex (2,4,5),true,(102697/250000)⟩⟩,
   .regular ⟨.polynomial 100,[198, 13, 191],⟨areaIndex (3,5,6),true,(77117/200000)⟩⟩, .regular ⟨.polynomial 51,[199, 27, 191],⟨areaIndex (3,5,7),true,(51109/125000)⟩⟩,
   .regular ⟨.polynomial 52,[200, 27, 190],⟨areaIndex (3,5,9),true,(247543/500000)⟩⟩, .regular ⟨.polynomial 53,[197, 27, 193],⟨areaIndex (4,5,7),true,(82919/250000)⟩⟩,
   .support 101 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [100, 114] ⟨areaIndex (1,2,8),true,(215979/1000000)⟩, .regular ⟨.polynomial 61,[50],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 63,[55],⟨areaIndex (3,4,5),false,(144247/500000)⟩⟩, .regular ⟨.polynomial 102,[8],⟨areaIndex (2,4,5),false,(652209/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(652209/1000000)⟩, ⟨areaIndex (3,4,5),false,(144247/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (1,2,8),true,(215979/1000000)⟩, ⟨areaIndex (4,5,7),true,(82919/250000)⟩, ⟨areaIndex (3,5,9),true,(247543/500000)⟩,
   ⟨areaIndex (3,5,7),true,(51109/125000)⟩, ⟨areaIndex (3,5,6),true,(77117/200000)⟩, ⟨areaIndex (2,4,5),true,(102697/250000)⟩,
   ⟨areaIndex (2,3,4),true,(347791/1000000)⟩, ⟨areaIndex (1,4,5),true,(201941/500000)⟩, ⟨areaIndex (0,5,9),false,(175601/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 102,[8],⟨areaIndex (2,3,4),false,(147303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,0,5, true⟩,[193, 39, 238, 248, 128, 13],⟨areaIndex (0,5,6),true,(58899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[193, 225, 0, 249, 251, 4],⟨areaIndex (1,2,6),true,(103447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[194, 226, 1, 250, 23, 13],⟨areaIndex (1,4,6),true,(209161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[195, 227, 2, 251, 22, 51, 12],⟨areaIndex (2,4,6),true,(353353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[196, 228, 3, 252, 49, 92, 48],⟨areaIndex (2,6,7),true,(64719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[197, 229, 4, 253, 22, 9, 45],⟨areaIndex (2,6,8),true,(7131/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[198, 230, 5, 254, 30, 233, 13],⟨areaIndex (3,6,7),true,(103537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[199, 231, 6, 255, 21, 184],⟨areaIndex (4,5,6),false,(202273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, true⟩,[199, 70, 243, 256, 136, 46],⟨areaIndex (0,5,6),true,(24039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[194, 215, 243, 33, 259, 63, 239],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[24, 213, 48, 247, 193, 22],⟨areaIndex (0,8,9),false,(711533/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(711533/1000000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (0,5,6),true,(24039/200000)⟩,
   ⟨areaIndex (4,5,6),false,(202273/500000)⟩, ⟨areaIndex (3,6,7),true,(103537/500000)⟩, ⟨areaIndex (2,6,8),true,(7131/31250)⟩,
   ⟨areaIndex (2,6,7),true,(64719/500000)⟩, ⟨areaIndex (2,4,6),true,(353353/1000000)⟩, ⟨areaIndex (1,4,6),true,(209161/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(103447/1000000)⟩, ⟨areaIndex (0,5,6),true,(58899/500000)⟩, ⟨areaIndex (2,3,4),false,(147303/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[23, 209, 245, 83, 26, 17],⟨areaIndex (3,7,9),true,(11819/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 35, 226, 229, 262, 73, 33],⟨areaIndex (0,1,7),true,(32853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[13, 36, 227, 230, 33, 32],⟨areaIndex (0,2,7),true,(18273/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[14, 37, 228, 231, 32, 30, 27],⟨areaIndex (0,5,7),true,(46453/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 38, 229, 232, 18, 243, 26],⟨areaIndex (1,5,7),true,(369013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[16, 39, 230, 233, 14, 63, 13],⟨areaIndex (1,6,7),true,(17503/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[17, 40, 231, 234, 75, 26],⟨areaIndex (2,5,7),true,(8857/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 41, 232, 235, 121, 229],⟨areaIndex (3,5,7),false,(151501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 42, 233, 236, 20, 21],⟨areaIndex (4,5,7),false,(245929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[20, 43, 234, 237, 51, 28, 128],⟨areaIndex (5,6,7),true,(64223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[124, 28, 3, 238, 124],⟨areaIndex (2,5,7),false,(50641/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[125, 29, 4, 239, 32, 233],⟨areaIndex (3,4,7),true,(83159/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(83159/500000)⟩, ⟨areaIndex (2,5,7),false,(50641/125000)⟩, ⟨areaIndex (5,6,7),true,(64223/250000)⟩,
   ⟨areaIndex (4,5,7),false,(245929/500000)⟩, ⟨areaIndex (3,5,7),false,(151501/250000)⟩, ⟨areaIndex (2,5,7),true,(8857/50000)⟩,
   ⟨areaIndex (1,6,7),true,(17503/125000)⟩, ⟨areaIndex (1,5,7),true,(369013/1000000)⟩, ⟨areaIndex (0,5,7),true,(46453/125000)⟩,
   ⟨areaIndex (0,2,7),true,(18273/125000)⟩, ⟨areaIndex (0,1,7),true,(32853/200000)⟩, ⟨areaIndex (3,7,9),true,(11819/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[194, 50, 235, 237, 27, 60, 132],⟨areaIndex (1,7,8),true,(215477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[5, 223, 59, 231, 253, 201, 49],⟨areaIndex (1,4,8),false,(305377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 224, 60, 232, 253, 9],⟨areaIndex (1,5,8),true,(153179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 225, 61, 233, 84, 8],⟨areaIndex (2,5,8),true,(1091/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[8, 226, 62, 234, 35, 6],⟨areaIndex (5,6,8),true,(98597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,1,3, false⟩,[20, 0, 230, 231, 257, 256, 75],⟨areaIndex (1,3,8),true,(371181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[21, 1, 231, 232, 243, 11, 24],⟨areaIndex (2,7,8),true,(120719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[22, 2, 232, 233, 7, 37, 23],⟨areaIndex (3,7,8),true,(231447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[11, 230, 64, 234, 44, 16],⟨areaIndex (0,5,8),true,(25997/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[12, 231, 65, 235, 29, 256, 15],⟨areaIndex (1,6,8),true,(61927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[13, 232, 66, 236, 141, 12],⟨areaIndex (5,6,8),true,(25417/250000)⟩⟩, .support 64 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1901641/1000000)⟩ [55, 221] ⟨areaIndex (0,1,3),true,(61359/250000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(61359/250000)⟩, ⟨areaIndex (5,6,8),true,(25417/250000)⟩, ⟨areaIndex (1,6,8),true,(61927/500000)⟩,
   ⟨areaIndex (0,5,8),true,(25997/200000)⟩, ⟨areaIndex (3,7,8),true,(231447/1000000)⟩, ⟨areaIndex (2,7,8),true,(120719/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(371181/1000000)⟩, ⟨areaIndex (5,6,8),true,(98597/1000000)⟩, ⟨areaIndex (2,5,8),true,(1091/8000)⟩,
   ⟨areaIndex (1,5,8),true,(153179/1000000)⟩, ⟨areaIndex (1,4,8),false,(305377/1000000)⟩, ⟨areaIndex (1,7,8),true,(215477/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 67,[5, 234],⟨areaIndex (2,3,5),true,(720569/1000000)⟩⟩, .regular ⟨.polynomial 0,[284, 274, 33],⟨areaIndex (0,1,4),true,(395161/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[285, 28, 261],⟨areaIndex (0,1,5),true,(61239/200000)⟩⟩, .regular ⟨.polynomial 2,[286, 273, 5],⟨areaIndex (0,1,8),true,(154927/500000)⟩⟩,
   .regular ⟨.polynomial 103,[25, 63, 256],⟨areaIndex (0,2,3),true,(225379/500000)⟩⟩, .regular ⟨.polynomial 3,[283, 278, 36],⟨areaIndex (0,2,4),true,(539353/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[284, 276, 35],⟨areaIndex (0,2,8),true,(25887/62500)⟩⟩, .regular ⟨.polynomial 104,[66, 276, 30],⟨areaIndex (0,3,9),true,(199563/500000)⟩⟩,
   .regular ⟨.polynomial 105,[280, 11, 246],⟨areaIndex (0,4,5),true,(63197/200000)⟩⟩, .regular ⟨.polynomial 69,[34, 271, 261],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 106,[82, 19, 248],⟨areaIndex (1,4,5),true,(82573/200000)⟩⟩, .regular ⟨.polynomial 5,[30, 267, 244],⟨areaIndex (1,5,9),true,(555013/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(555013/1000000)⟩, ⟨areaIndex (1,4,5),true,(82573/200000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩,
   ⟨areaIndex (0,4,5),true,(63197/200000)⟩, ⟨areaIndex (0,3,9),true,(199563/500000)⟩, ⟨areaIndex (0,2,8),true,(25887/62500)⟩,
   ⟨areaIndex (0,2,4),true,(539353/1000000)⟩, ⟨areaIndex (0,2,3),true,(225379/500000)⟩, ⟨areaIndex (0,1,8),true,(154927/500000)⟩,
   ⟨areaIndex (0,1,5),true,(61239/200000)⟩, ⟨areaIndex (0,1,4),true,(395161/1000000)⟩, ⟨areaIndex (2,3,5),true,(720569/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 70,[264, 261, 24],⟨areaIndex (2,3,4),true,(176159/500000)⟩⟩, .regular ⟨.polynomial 71,[84, 21, 251],⟨areaIndex (2,4,5),true,(418701/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[256, 18, 248],⟨areaIndex (3,5,7),true,(417447/1000000)⟩⟩, .regular ⟨.polynomial 107,[253, 252, 16],⟨areaIndex (4,5,6),true,(71917/250000)⟩⟩,
   .regular ⟨.polynomial 74,[16, 275, 299, 279, 243],⟨areaIndex (1,3,6),true,(114819/500000)⟩⟩, .regular ⟨.polynomial 108,[15, 276, 300, 6, 244],⟨areaIndex (1,4,6),true,(106083/500000)⟩⟩,
   .regular ⟨.polynomial 109,[8, 7, 56, 282, 233],⟨areaIndex (1,2,4),true,(129239/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 268, 13, 271, 54],⟨areaIndex (0,2,7),true,(156277/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 269, 272, 6, 55],⟨areaIndex (2,5,7),true,(8991/50000)⟩⟩, .regular ⟨.polynomial 77,[19, 267, 12, 285, 233],⟨areaIndex (0,3,4),true,(74577/250000)⟩⟩,
   .regular ⟨.polynomial 110,[19, 62, 13, 41, 234],⟨areaIndex (0,5,7),true,(374303/1000000)⟩⟩, .regular ⟨.polynomial 78,[177, 161, 61, 265, 286],⟨areaIndex (2,5,8),false,(144323/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(144323/500000)⟩, ⟨areaIndex (0,5,7),true,(374303/1000000)⟩, ⟨areaIndex (0,3,4),true,(74577/250000)⟩,
   ⟨areaIndex (2,5,7),true,(8991/50000)⟩, ⟨areaIndex (0,2,7),true,(156277/1000000)⟩, ⟨areaIndex (1,2,4),true,(129239/500000)⟩,
   ⟨areaIndex (1,4,6),true,(106083/500000)⟩, ⟨areaIndex (1,3,6),true,(114819/500000)⟩, ⟨areaIndex (4,5,6),true,(71917/250000)⟩,
   ⟨areaIndex (3,5,7),true,(417447/1000000)⟩, ⟨areaIndex (2,4,5),true,(418701/1000000)⟩, ⟨areaIndex (2,3,4),true,(176159/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 79,[23, 258, 3, 266, 40],⟨areaIndex (2,5,8),true,(138177/1000000)⟩⟩, .regular ⟨.polynomial 111,[9, 259, 263, 39, 40],⟨areaIndex (5,6,8),true,(25741/250000)⟩⟩,
   .regular ⟨.polynomial 19,[309, 0, 296, 285, 227],⟨areaIndex (0,5,6),true,(122719/1000000)⟩⟩, .regular ⟨.polynomial 112,[279, 67, 276, 12, 40],⟨areaIndex (3,4,7),true,(85983/500000)⟩⟩,
   .regular ⟨.polynomial 80,[24, 266, 300, 37, 38],⟨areaIndex (0,5,8),true,(35253/250000)⟩⟩, .regular ⟨.polynomial 80,[25, 267, 301, 38, 187],⟨areaIndex (1,4,8),true,(10733/62500)⟩⟩,
   .regular ⟨.polynomial 81,[23, 268, 302, 5, 188],⟨areaIndex (2,4,8),true,(10243/50000)⟩⟩, .regular ⟨.polynomial 82,[37, 265, 42, 273, 185],⟨areaIndex (3,7,8),true,(59027/250000)⟩⟩,
   .regular ⟨.polynomial 21,[38, 264, 176, 274, 186],⟨areaIndex (3,8,9),true,(19637/62500)⟩⟩, .regular ⟨.polynomial 83,[3, 267, 44, 271, 187],⟨areaIndex (4,7,8),true,(31167/200000)⟩⟩,
   .regular ⟨.polynomial 113,[26, 267, 303, 75, 81],⟨areaIndex (3,7,9),true,(23679/250000)⟩⟩, .regular ⟨.polynomial 85,[73, 305, 294, 28, 68, 6, 261],⟨areaIndex (2,5,6),true,(6061/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(6061/25000)⟩, ⟨areaIndex (3,7,9),true,(23679/250000)⟩, ⟨areaIndex (4,7,8),true,(31167/200000)⟩,
   ⟨areaIndex (3,8,9),true,(19637/62500)⟩, ⟨areaIndex (3,7,8),true,(59027/250000)⟩, ⟨areaIndex (2,4,8),true,(10243/50000)⟩,
   ⟨areaIndex (1,4,8),true,(10733/62500)⟩, ⟨areaIndex (0,5,8),true,(35253/250000)⟩, ⟨areaIndex (3,4,7),true,(85983/500000)⟩,
   ⟨areaIndex (0,5,6),true,(122719/1000000)⟩, ⟨areaIndex (5,6,8),true,(25741/250000)⟩, ⟨areaIndex (2,5,8),true,(138177/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 86,[300, 7, 282, 32, 299, 308, 248],⟨areaIndex (0,3,8),true,(63703/250000)⟩⟩, .regular ⟨.polynomial 33,[27, 77, 300, 286, 75, 9, 175],⟨areaIndex (1,4,7),true,(29073/125000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 272, 300, 9, 60, 280, 192],⟨areaIndex (0,3,7),true,(221641/1000000)⟩⟩, .regular ⟨.polynomial 90,[26, 273, 288, 281, 291, 277, 15],⟨areaIndex (3,4,7),true,(86721/500000)⟩⟩,
   .regular ⟨.polynomial 91,[40, 277, 304, 310, 18, 42, 268],⟨areaIndex (3,6,8),true,(102557/500000)⟩⟩, .regular ⟨.polynomial 36,[324, 314, 23],⟨areaIndex (0,1,4),true,(199083/500000)⟩⟩,
   .regular ⟨.polynomial 92,[22, 3, 294],⟨areaIndex (0,2,3),true,(235459/500000)⟩⟩, .regular ⟨.polynomial 41,[321, 16, 7],⟨areaIndex (0,2,5),true,(458159/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[7, 15, 286],⟨areaIndex (0,3,5),true,(61103/125000)⟩⟩, .regular ⟨.polynomial 95,[6, 314, 10],⟨areaIndex (0,3,9),true,(409357/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[319, 248, 73],⟨areaIndex (0,4,5),false,(479733/1000000)⟩⟩, .regular ⟨.polynomial 97,[319, 18, 285],⟨areaIndex (0,4,5),true,(81753/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(81753/250000)⟩, ⟨areaIndex (0,4,5),false,(479733/1000000)⟩, ⟨areaIndex (0,3,9),true,(409357/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(61103/125000)⟩, ⟨areaIndex (0,2,5),true,(458159/1000000)⟩, ⟨areaIndex (0,2,3),true,(235459/500000)⟩,
   ⟨areaIndex (0,1,4),true,(199083/500000)⟩, ⟨areaIndex (3,6,8),true,(102557/500000)⟩, ⟨areaIndex (3,4,7),true,(86721/500000)⟩,
   ⟨areaIndex (0,3,7),true,(221641/1000000)⟩, ⟨areaIndex (1,4,7),true,(29073/125000)⟩, ⟨areaIndex (0,3,8),true,(63703/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[206, 72, 280],⟨areaIndex (0,5,9),false,(86929/100000)⟩⟩, .regular ⟨.polynomial 98,[19, 58, 287],⟨areaIndex (1,4,5),true,(417907/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[69, 204, 284],⟨areaIndex (1,7,8),true,(28867/125000)⟩⟩, .regular ⟨.polynomial 48,[205, 39, 283],⟨areaIndex (1,8,9),true,(52117/125000)⟩⟩,
   .regular ⟨.polynomial 99,[304, 301, 12],⟨areaIndex (2,3,4),true,(179721/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 28, 291],⟨areaIndex (2,4,5),true,(436037/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[296, 13, 28],⟨areaIndex (3,5,6),true,(200539/500000)⟩⟩, .regular ⟨.polynomial 51,[297, 23, 289],⟨areaIndex (3,5,7),true,(105527/250000)⟩⟩,
   .regular ⟨.polynomial 52,[298, 23, 288],⟨areaIndex (3,5,9),true,(15631/31250)⟩⟩, .regular ⟨.polynomial 115,[295, 294, 31],⟨areaIndex (4,5,6),true,(72241/250000)⟩⟩,
   .regular ⟨.polynomial 53,[296, 24, 292],⟨areaIndex (4,5,7),true,(68367/200000)⟩⟩, .support 101 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [97, 213] ⟨areaIndex (1,2,8),true,(23299/100000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(23299/100000)⟩, ⟨areaIndex (4,5,7),true,(68367/200000)⟩, ⟨areaIndex (4,5,6),true,(72241/250000)⟩,
   ⟨areaIndex (3,5,9),true,(15631/31250)⟩, ⟨areaIndex (3,5,7),true,(105527/250000)⟩, ⟨areaIndex (3,5,6),true,(200539/500000)⟩,
   ⟨areaIndex (2,4,5),true,(436037/1000000)⟩, ⟨areaIndex (2,3,4),true,(179721/500000)⟩, ⟨areaIndex (1,8,9),true,(52117/125000)⟩,
   ⟨areaIndex (1,7,8),true,(28867/125000)⟩, ⟨areaIndex (1,4,5),true,(417907/1000000)⟩, ⟨areaIndex (0,5,9),false,(86929/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[50],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 63,[60],⟨areaIndex (3,4,5),false,(279431/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[9],⟨areaIndex (2,4,5),false,(320279/500000)⟩⟩, .regular ⟨.polynomial 102,[9],⟨areaIndex (2,3,4),false,(563963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[291, 323, 37, 347, 349, 3],⟨areaIndex (1,2,6),true,(104129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[292, 324, 38, 348, 23, 15],⟨areaIndex (1,4,6),true,(214279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[293, 325, 39, 349, 60, 47, 12],⟨areaIndex (2,4,6),true,(7577/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[294, 326, 40, 350, 47, 92, 46],⟨areaIndex (2,6,7),true,(144079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[295, 327, 41, 351, 61, 8, 43],⟨areaIndex (2,6,8),true,(121751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[296, 328, 42, 352, 30, 331, 13],⟨areaIndex (3,6,7),true,(26649/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[297, 329, 43, 353, 23, 282],⟨areaIndex (4,5,6),false,(402731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[291, 36, 340, 32, 356, 61, 336],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (4,5,6),false,(402731/1000000)⟩, ⟨areaIndex (3,6,7),true,(26649/125000)⟩,
   ⟨areaIndex (2,6,8),true,(121751/500000)⟩, ⟨areaIndex (2,6,7),true,(144079/1000000)⟩, ⟨areaIndex (2,4,6),true,(7577/20000)⟩,
   ⟨areaIndex (1,4,6),true,(214279/1000000)⟩, ⟨areaIndex (1,2,6),true,(104129/1000000)⟩, ⟨areaIndex (2,3,4),false,(563963/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(320279/500000)⟩, ⟨areaIndex (3,4,5),false,(279431/1000000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[25, 310, 43, 344, 296, 295],⟨areaIndex (0,2,8),false,(167067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[26, 311, 44, 345, 291, 24],⟨areaIndex (0,8,9),false,(707413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[25, 307, 343, 51, 28, 17],⟨areaIndex (3,7,9),true,(97307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 35, 324, 327, 360, 75, 33],⟨areaIndex (0,1,7),true,(8423/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[12, 36, 325, 328, 33, 70],⟨areaIndex (0,2,7),true,(83299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[13, 37, 326, 329, 33, 32, 29],⟨areaIndex (0,5,7),true,(98507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 38, 327, 330, 17, 341, 28],⟨areaIndex (1,5,7),true,(23507/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[15, 39, 328, 331, 14, 62, 13],⟨areaIndex (1,6,7),true,(14299/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[16, 40, 329, 332, 79, 26],⟨areaIndex (2,5,7),true,(190729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[17, 41, 330, 333, 219, 327],⟨areaIndex (3,5,7),false,(37033/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[18, 42, 331, 334, 19, 20],⟨areaIndex (4,5,7),false,(29711/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[19, 43, 332, 335, 47, 28, 25],⟨areaIndex (5,6,7),true,(17267/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(17267/62500)⟩, ⟨areaIndex (4,5,7),false,(29711/62500)⟩, ⟨areaIndex (3,5,7),false,(37033/62500)⟩,
   ⟨areaIndex (2,5,7),true,(190729/1000000)⟩, ⟨areaIndex (1,6,7),true,(14299/100000)⟩, ⟨areaIndex (1,5,7),true,(23507/62500)⟩,
   ⟨areaIndex (0,5,7),true,(98507/250000)⟩, ⟨areaIndex (0,2,7),true,(83299/500000)⟩, ⟨areaIndex (0,1,7),true,(8423/50000)⟩,
   ⟨areaIndex (3,7,9),true,(97307/1000000)⟩, ⟨areaIndex (0,8,9),false,(707413/1000000)⟩, ⟨areaIndex (0,2,8),false,(167067/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[222, 28, 3, 336, 222],⟨areaIndex (2,5,7),false,(97973/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[223, 29, 4, 337, 32, 331],⟨areaIndex (3,4,7),true,(11051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[4, 320, 54, 328, 350, 298, 48],⟨areaIndex (1,4,8),false,(295271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 321, 55, 329, 350, 8],⟨areaIndex (1,5,8),true,(157777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 322, 56, 330, 87, 7],⟨areaIndex (2,5,8),true,(17879/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[7, 323, 57, 331, 34, 5],⟨areaIndex (5,6,8),true,(106313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,1,3, false⟩,[19, 0, 327, 328, 354, 353, 73],⟨areaIndex (1,3,8),true,(18791/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[20, 1, 328, 329, 340, 10, 23],⟨areaIndex (2,7,8),true,(127363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[21, 2, 329, 330, 6, 36, 22],⟨areaIndex (3,7,8),true,(241859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[10, 327, 59, 331, 45, 15],⟨areaIndex (0,5,8),true,(7053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[11, 328, 60, 332, 28, 353, 14],⟨areaIndex (1,6,8),true,(63253/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[12, 329, 61, 333, 37, 11],⟨areaIndex (5,6,8),true,(110579/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(110579/1000000)⟩, ⟨areaIndex (1,6,8),true,(63253/500000)⟩, ⟨areaIndex (0,5,8),true,(7053/50000)⟩,
   ⟨areaIndex (3,7,8),true,(241859/1000000)⟩, ⟨areaIndex (2,7,8),true,(127363/1000000)⟩, ⟨areaIndex (1,3,8),true,(18791/50000)⟩,
   ⟨areaIndex (5,6,8),true,(106313/1000000)⟩, ⟨areaIndex (2,5,8),true,(17879/125000)⟩, ⟨areaIndex (1,5,8),true,(157777/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(295271/1000000)⟩, ⟨areaIndex (3,4,7),true,(11051/62500)⟩, ⟨areaIndex (2,5,7),false,(97973/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 67,[4, 330],⟨areaIndex (2,3,5),true,(727213/1000000)⟩⟩, .regular ⟨.polynomial 0,[380, 370, 31],⟨areaIndex (0,1,4),true,(400279/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[381, 368, 3],⟨areaIndex (0,1,8),true,(156253/500000)⟩⟩, .regular ⟨.polynomial 103,[22, 60, 351],⟨areaIndex (0,2,3),true,(481239/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[378, 373, 33],⟨areaIndex (0,2,4),true,(11297/20000)⟩⟩, .regular ⟨.polynomial 68,[379, 371, 32],⟨areaIndex (0,2,8),true,(214751/500000)⟩⟩,
   .regular ⟨.polynomial 104,[63, 371, 27],⟨areaIndex (0,3,9),true,(102987/250000)⟩⟩, .regular ⟨.polynomial 105,[375, 9, 341],⟨areaIndex (0,4,5),true,(16353/50000)⟩⟩,
   .regular ⟨.polynomial 69,[32, 366, 356],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 106,[75, 17, 343],⟨areaIndex (1,4,5),true,(84501/200000)⟩⟩,
   .regular ⟨.polynomial 5,[27, 362, 339],⟨areaIndex (1,5,9),true,(8783/15625)⟩⟩, .regular ⟨.polynomial 70,[359, 356, 21],⟨areaIndex (2,3,4),true,(5669/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(5669/15625)⟩, ⟨areaIndex (1,5,9),true,(8783/15625)⟩, ⟨areaIndex (1,4,5),true,(84501/200000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,4,5),true,(16353/50000)⟩, ⟨areaIndex (0,3,9),true,(102987/250000)⟩,
   ⟨areaIndex (0,2,8),true,(214751/500000)⟩, ⟨areaIndex (0,2,4),true,(11297/20000)⟩, ⟨areaIndex (0,2,3),true,(481239/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(156253/500000)⟩, ⟨areaIndex (0,1,4),true,(400279/1000000)⟩, ⟨areaIndex (2,3,5),true,(727213/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 71,[77, 19, 346],⟨areaIndex (2,4,5),true,(110223/250000)⟩⟩, .regular ⟨.polynomial 72,[351, 16, 343],⟨areaIndex (3,5,7),true,(427859/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[348, 347, 14],⟨areaIndex (4,5,6),true,(296579/1000000)⟩⟩, .regular ⟨.polynomial 116,[396, 89, 13, 11, 335],⟨areaIndex (0,1,3),true,(130279/500000)⟩⟩,
   .regular ⟨.polynomial 74,[0, 371, 395, 375, 339],⟨areaIndex (1,3,6),true,(29201/125000)⟩⟩, .regular ⟨.polynomial 108,[15, 372, 396, 7, 340],⟨areaIndex (1,4,6),true,(216041/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 363, 13, 366, 50],⟨areaIndex (0,2,7),true,(21563/125000)⟩⟩, .regular ⟨.polynomial 117,[10, 6, 54, 7, 253],⟨areaIndex (1,2,4),true,(269149/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 365, 368, 7, 52],⟨areaIndex (2,5,7),true,(1541/8000)⟩⟩, .regular ⟨.polynomial 77,[19, 363, 13, 381, 329],⟨areaIndex (0,3,4),true,(30737/100000)⟩⟩,
   .regular ⟨.polynomial 79,[21, 352, 1, 360, 36],⟨areaIndex (2,5,8),true,(36093/250000)⟩⟩, .regular ⟨.polynomial 111,[8, 353, 357, 35, 36],⟨areaIndex (5,6,8),true,(112069/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(112069/1000000)⟩, ⟨areaIndex (2,5,8),true,(36093/250000)⟩, ⟨areaIndex (0,3,4),true,(30737/100000)⟩,
   ⟨areaIndex (2,5,7),true,(1541/8000)⟩, ⟨areaIndex (1,2,4),true,(269149/1000000)⟩, ⟨areaIndex (0,2,7),true,(21563/125000)⟩,
   ⟨areaIndex (1,4,6),true,(216041/1000000)⟩, ⟨areaIndex (1,3,6),true,(29201/125000)⟩, ⟨areaIndex (0,1,3),true,(130279/500000)⟩,
   ⟨areaIndex (4,5,6),true,(296579/1000000)⟩, ⟨areaIndex (3,5,7),true,(427859/1000000)⟩, ⟨areaIndex (2,4,5),true,(110223/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 19,[403, 0, 390, 379, 321],⟨areaIndex (0,5,6),true,(6421/50000)⟩⟩, .regular ⟨.polynomial 112,[373, 62, 370, 11, 36],⟨areaIndex (3,4,7),true,(2854/15625)⟩⟩,
   .regular ⟨.polynomial 80,[23, 360, 394, 34, 35],⟨areaIndex (0,5,8),true,(74061/500000)⟩⟩, .regular ⟨.polynomial 80,[24, 361, 395, 35, 281],⟨areaIndex (1,4,8),true,(174417/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[22, 362, 396, 5, 282],⟨areaIndex (2,4,8),true,(53209/250000)⟩⟩, .regular ⟨.polynomial 82,[34, 359, 74, 367, 279],⟨areaIndex (3,7,8),true,(61049/250000)⟩⟩,
   .regular ⟨.polynomial 21,[35, 358, 74, 368, 280],⟨areaIndex (3,8,9),true,(63811/200000)⟩⟩, .regular ⟨.polynomial 83,[3, 361, 76, 365, 281],⟨areaIndex (4,7,8),true,(163139/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[25, 361, 397, 71, 79],⟨areaIndex (3,7,9),true,(6099/62500)⟩⟩, .regular ⟨.polynomial 85,[68, 399, 388, 27, 64, 6, 355],⟨areaIndex (2,5,6),true,(249919/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[394, 7, 376, 31, 393, 402, 342],⟨areaIndex (0,3,8),true,(260529/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 72, 394, 380, 70, 9, 269],⟨areaIndex (1,4,7),true,(24017/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(24017/100000)⟩, ⟨areaIndex (0,3,8),true,(260529/1000000)⟩, ⟨areaIndex (2,5,6),true,(249919/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6099/62500)⟩, ⟨areaIndex (4,7,8),true,(163139/1000000)⟩, ⟨areaIndex (3,8,9),true,(63811/200000)⟩,
   ⟨areaIndex (3,7,8),true,(61049/250000)⟩, ⟨areaIndex (2,4,8),true,(53209/250000)⟩, ⟨areaIndex (1,4,8),true,(174417/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(74061/500000)⟩, ⟨areaIndex (3,4,7),true,(2854/15625)⟩, ⟨areaIndex (0,5,6),true,(6421/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[20, 366, 394, 9, 56, 374, 286],⟨areaIndex (0,3,7),true,(232277/1000000)⟩⟩, .regular ⟨.polynomial 91,[21, 370, 397, 403, 15, 38, 361],⟨areaIndex (3,6,8),true,(52991/250000)⟩⟩,
   .regular ⟨.polynomial 36,[417, 407, 20],⟨areaIndex (0,1,4),true,(402041/1000000)⟩⟩, .regular ⟨.polynomial 92,[20, 2, 387],⟨areaIndex (0,2,3),true,(497781/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[414, 15, 6],⟨areaIndex (0,2,5),true,(471339/1000000)⟩⟩, .regular ⟨.polynomial 118,[64, 295, 18],⟨areaIndex (0,2,5),false,(774653/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[7, 15, 380],⟨areaIndex (0,3,5),true,(501651/1000000)⟩⟩, .regular ⟨.polynomial 95,[6, 408, 10],⟨areaIndex (0,3,9),true,(422861/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[413, 342, 69],⟨areaIndex (0,4,5),false,(238959/500000)⟩⟩, .regular ⟨.polynomial 97,[413, 18, 379],⟨areaIndex (0,4,5),true,(167061/500000)⟩⟩,
   .regular ⟨.polynomial 45,[300, 68, 374],⟨areaIndex (0,5,9),false,(86517/100000)⟩⟩, .regular ⟨.polynomial 98,[19, 55, 381],⟨areaIndex (1,4,5),true,(212597/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(212597/500000)⟩, ⟨areaIndex (0,5,9),false,(86517/100000)⟩, ⟨areaIndex (0,4,5),true,(167061/500000)⟩,
   ⟨areaIndex (0,4,5),false,(238959/500000)⟩, ⟨areaIndex (0,3,9),true,(422861/1000000)⟩, ⟨areaIndex (0,3,5),true,(501651/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(774653/1000000)⟩, ⟨areaIndex (0,2,5),true,(471339/1000000)⟩, ⟨areaIndex (0,2,3),true,(497781/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(402041/1000000)⟩, ⟨areaIndex (3,6,8),true,(52991/250000)⟩, ⟨areaIndex (0,3,7),true,(232277/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 114,[65, 298, 378],⟨areaIndex (1,7,8),true,(47607/200000)⟩⟩, .regular ⟨.polynomial 48,[299, 38, 377],⟨areaIndex (1,8,9),true,(84807/200000)⟩⟩,
   .regular ⟨.polynomial 99,[398, 395, 24],⟨areaIndex (2,3,4),true,(23041/62500)⟩⟩, .regular ⟨.polynomial 49,[22, 28, 385],⟨areaIndex (2,4,5),true,(14069/31250)⟩⟩,
   .regular ⟨.polynomial 100,[390, 14, 28],⟨areaIndex (3,5,6),true,(417033/1000000)⟩⟩, .regular ⟨.polynomial 51,[391, 23, 383],⟨areaIndex (3,5,7),true,(107549/250000)⟩⟩,
   .regular ⟨.polynomial 52,[392, 23, 382],⟨areaIndex (3,5,9),true,(101011/200000)⟩⟩, .regular ⟨.polynomial 115,[389, 388, 31],⟨areaIndex (4,5,6),true,(298069/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[390, 24, 386],⟨areaIndex (4,5,7),true,(349139/1000000)⟩⟩, .support 101 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [92, 307] ⟨areaIndex (1,2,8),true,(47/200)⟩,
   .regular ⟨.polynomial 61,[49],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 63,[58],⟨areaIndex (3,4,5),false,(272787/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(272787/1000000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (1,2,8),true,(47/200)⟩,
   ⟨areaIndex (4,5,7),true,(349139/1000000)⟩, ⟨areaIndex (4,5,6),true,(298069/1000000)⟩, ⟨areaIndex (3,5,9),true,(101011/200000)⟩,
   ⟨areaIndex (3,5,7),true,(107549/250000)⟩, ⟨areaIndex (3,5,6),true,(417033/1000000)⟩, ⟨areaIndex (2,4,5),true,(14069/31250)⟩,
   ⟨areaIndex (2,3,4),true,(23041/62500)⟩, ⟨areaIndex (1,8,9),true,(84807/200000)⟩, ⟨areaIndex (1,7,8),true,(47607/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 102,[9],⟨areaIndex (2,4,5),false,(39459/62500)⟩⟩, .regular ⟨.polynomial 102,[9],⟨areaIndex (2,3,4),false,(17181/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[385, 417, 37, 441, 443, 3],⟨areaIndex (1,2,6),true,(104209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[386, 418, 38, 442, 24, 15],⟨areaIndex (1,4,6),true,(21721/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[387, 419, 39, 443, 59, 44, 12],⟨areaIndex (2,4,6),true,(394333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[388, 420, 40, 444, 46, 89, 44],⟨areaIndex (2,6,7),true,(18981/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[389, 421, 41, 445, 60, 8, 43],⟨areaIndex (2,6,8),true,(252099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[390, 422, 42, 446, 30, 425, 13],⟨areaIndex (3,6,7),true,(218109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[391, 423, 43, 447, 23, 376],⟨areaIndex (4,5,6),false,(201127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[385, 36, 434, 32, 450, 60, 430],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[25, 404, 43, 438, 390, 28],⟨areaIndex (0,2,8),false,(13347/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[26, 405, 44, 439, 385, 24],⟨areaIndex (0,8,9),false,(176489/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(176489/250000)⟩, ⟨areaIndex (0,2,8),false,(13347/20000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩,
   ⟨areaIndex (4,5,6),false,(201127/500000)⟩, ⟨areaIndex (3,6,7),true,(218109/1000000)⟩, ⟨areaIndex (2,6,8),true,(252099/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(18981/125000)⟩, ⟨areaIndex (2,4,6),true,(394333/1000000)⟩, ⟨areaIndex (1,4,6),true,(21721/100000)⟩,
   ⟨areaIndex (1,2,6),true,(104209/1000000)⟩, ⟨areaIndex (2,3,4),false,(17181/31250)⟩, ⟨areaIndex (2,4,5),false,(39459/62500)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[27, 406, 45, 440, 56, 432, 431],⟨areaIndex (1,3,8),true,(77203/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[26, 402, 438, 91, 29, 18],⟨areaIndex (3,7,9),true,(3117/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 48, 419, 422, 455, 58, 35],⟨areaIndex (0,1,7),true,(173619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[13, 49, 420, 423, 35, 70],⟨areaIndex (0,2,7),true,(179749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[14, 50, 421, 424, 35, 33, 30],⟨areaIndex (0,5,7),true,(408047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 51, 422, 425, 18, 436, 29],⟨areaIndex (1,5,7),true,(189709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[16, 52, 423, 426, 15, 61, 14],⟨areaIndex (1,6,7),true,(36303/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[17, 53, 424, 427, 78, 27],⟨areaIndex (2,5,7),true,(99583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 54, 425, 428, 314, 422],⟨areaIndex (3,5,7),false,(292211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 55, 426, 429, 20, 21],⟨areaIndex (4,5,7),false,(231949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[20, 56, 427, 430, 48, 29, 26],⟨areaIndex (5,6,7),true,(286331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[317, 29, 3, 431, 317],⟨areaIndex (2,5,7),false,(95951/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(95951/250000)⟩, ⟨areaIndex (5,6,7),true,(286331/1000000)⟩, ⟨areaIndex (4,5,7),false,(231949/500000)⟩,
   ⟨areaIndex (3,5,7),false,(292211/500000)⟩, ⟨areaIndex (2,5,7),true,(99583/500000)⟩, ⟨areaIndex (1,6,7),true,(36303/250000)⟩,
   ⟨areaIndex (1,5,7),true,(189709/500000)⟩, ⟨areaIndex (0,5,7),true,(408047/1000000)⟩, ⟨areaIndex (0,2,7),true,(179749/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(173619/1000000)⟩, ⟨areaIndex (3,7,9),true,(3117/31250)⟩, ⟨areaIndex (1,3,8),true,(77203/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[318, 30, 4, 432, 33, 426],⟨areaIndex (3,4,7),true,(184391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[4, 415, 55, 423, 445, 393, 49],⟨areaIndex (1,4,8),false,(11603/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 416, 56, 424, 85, 6],⟨areaIndex (2,5,8),true,(18427/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[18, 63, 420, 421, 432, 7, 21],⟨areaIndex (2,7,8),true,(2623/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[19, 64, 421, 422, 3, 34, 20],⟨areaIndex (3,7,8),true,(49803/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 419, 57, 423, 43, 12],⟨areaIndex (0,5,8),true,(74393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[8, 420, 58, 424, 42, 12],⟨areaIndex (1,5,8),true,(20163/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[9, 421, 59, 425, 27, 446, 12],⟨areaIndex (1,6,8),true,(8023/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[10, 422, 60, 426, 36, 9],⟨areaIndex (5,6,8),true,(117157/1000000)⟩⟩, .regular ⟨.polynomial 67,[5, 423],⟨areaIndex (2,3,5),true,(731/1000)⟩⟩,
   .regular ⟨.polynomial 0,[473, 463, 30],⟨areaIndex (0,1,4),true,(40321/100000)⟩⟩, .regular ⟨.polynomial 2,[474, 461, 3],⟨areaIndex (0,1,8),true,(4912/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4912/15625)⟩, ⟨areaIndex (0,1,4),true,(40321/100000)⟩, ⟨areaIndex (2,3,5),true,(731/1000)⟩,
   ⟨areaIndex (5,6,8),true,(117157/1000000)⟩, ⟨areaIndex (1,6,8),true,(8023/62500)⟩, ⟨areaIndex (1,5,8),true,(20163/125000)⟩,
   ⟨areaIndex (0,5,8),true,(74393/500000)⟩, ⟨areaIndex (3,7,8),true,(49803/200000)⟩, ⟨areaIndex (2,7,8),true,(2623/20000)⟩,
   ⟨areaIndex (2,5,8),true,(18427/125000)⟩, ⟨areaIndex (1,4,8),false,(11603/40000)⟩, ⟨areaIndex (3,4,7),true,(184391/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 103,[20, 59, 444],⟨areaIndex (0,2,3),true,(252513/500000)⟩⟩, .regular ⟨.polynomial 3,[471, 466, 32],⟨areaIndex (0,2,4),true,(580333/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[472, 464, 31],⟨areaIndex (0,2,8),true,(438099/1000000)⟩⟩, .regular ⟨.polynomial 104,[62, 464, 25],⟨areaIndex (0,3,9),true,(425021/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[468, 10, 434],⟨areaIndex (0,4,5),true,(167393/500000)⟩⟩, .regular ⟨.polynomial 69,[31, 459, 449],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 119,[29, 11, 440],⟨areaIndex (1,3,5),true,(640319/1000000)⟩⟩, .regular ⟨.polynomial 70,[451, 448, 18],⟨areaIndex (2,3,4),true,(370391/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[75, 17, 438],⟨areaIndex (2,4,5),true,(113313/250000)⟩⟩, .regular ⟨.polynomial 72,[443, 16, 435],⟨areaIndex (3,5,7),true,(87003/200000)⟩⟩,
   .regular ⟨.polynomial 107,[440, 439, 13],⟨areaIndex (4,5,6),true,(303157/1000000)⟩⟩, .regular ⟨.polynomial 116,[488, 85, 12, 10, 427],⟨areaIndex (0,1,3),true,(137281/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(137281/500000)⟩, ⟨areaIndex (4,5,6),true,(303157/1000000)⟩, ⟨areaIndex (3,5,7),true,(87003/200000)⟩,
   ⟨areaIndex (2,4,5),true,(113313/250000)⟩, ⟨areaIndex (2,3,4),true,(370391/1000000)⟩, ⟨areaIndex (1,3,5),true,(640319/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,4,5),true,(167393/500000)⟩, ⟨areaIndex (0,3,9),true,(425021/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(438099/1000000)⟩, ⟨areaIndex (0,2,4),true,(580333/1000000)⟩, ⟨areaIndex (0,2,3),true,(252513/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 11,[11, 453, 10, 456, 46],⟨areaIndex (0,2,7),true,(183593/1000000)⟩⟩, .regular ⟨.polynomial 117,[7, 4, 50, 5, 343],⟨areaIndex (1,2,4),true,(275969/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 455, 458, 5, 48],⟨areaIndex (2,5,7),true,(100161/500000)⟩⟩, .regular ⟨.polynomial 77,[16, 453, 10, 471, 419],⟨areaIndex (0,3,4),true,(31359/100000)⟩⟩,
   .regular ⟨.polynomial 120,[9, 442, 34, 450, 31],⟨areaIndex (1,5,8),true,(5071/31250)⟩⟩, .regular ⟨.polynomial 79,[19, 443, 2, 451, 32],⟨areaIndex (2,5,8),true,(74101/500000)⟩⟩,
   .regular ⟨.polynomial 111,[7, 444, 448, 31, 32],⟨areaIndex (5,6,8),true,(118177/1000000)⟩⟩, .regular ⟨.polynomial 18,[494, 8, 484, 470, 413],⟨areaIndex (1,4,6),true,(219057/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[495, 1, 482, 471, 413],⟨areaIndex (0,5,6),true,(66123/500000)⟩⟩, .regular ⟨.polynomial 112,[465, 60, 462, 11, 33],⟨areaIndex (3,4,7),true,(190009/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 452, 486, 5, 32],⟨areaIndex (0,5,8),true,(152813/1000000)⟩⟩, .regular ⟨.polynomial 80,[23, 453, 487, 6, 373],⟨areaIndex (1,4,8),true,(88387/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(88387/500000)⟩, ⟨areaIndex (0,5,8),true,(152813/1000000)⟩, ⟨areaIndex (3,4,7),true,(190009/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(66123/500000)⟩, ⟨areaIndex (1,4,6),true,(219057/1000000)⟩, ⟨areaIndex (5,6,8),true,(118177/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(74101/500000)⟩, ⟨areaIndex (1,5,8),true,(5071/31250)⟩, ⟨areaIndex (0,3,4),true,(31359/100000)⟩,
   ⟨areaIndex (2,5,7),true,(100161/500000)⟩, ⟨areaIndex (1,2,4),true,(275969/1000000)⟩, ⟨areaIndex (0,2,7),true,(183593/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 81,[21, 454, 488, 6, 374],⟨areaIndex (2,4,8),true,(43489/200000)⟩⟩, .regular ⟨.polynomial 82,[48, 451, 72, 459, 371],⟨areaIndex (3,7,8),true,(251157/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[49, 450, 72, 460, 372],⟨areaIndex (3,8,9),true,(65203/200000)⟩⟩, .regular ⟨.polynomial 83,[3, 453, 74, 457, 373],⟨areaIndex (4,7,8),true,(33389/200000)⟩⟩,
   .regular ⟨.polynomial 113,[24, 453, 489, 69, 77],⟨areaIndex (3,7,9),true,(12497/125000)⟩⟩, .regular ⟨.polynomial 85,[66, 491, 480, 26, 62, 6, 447],⟨areaIndex (2,5,6),true,(63473/250000)⟩⟩,
   .regular ⟨.polynomial 86,[486, 7, 468, 30, 23, 494, 434],⟨areaIndex (0,3,8),true,(266103/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 457, 485, 8, 52, 465, 377],⟨areaIndex (0,3,7),true,(241877/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[20, 461, 488, 494, 16, 36, 452],⟨areaIndex (3,6,8),true,(1359/6250)⟩⟩, .regular ⟨.polynomial 36,[508, 498, 13],⟨areaIndex (0,1,4),true,(405057/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 2, 478],⟨areaIndex (0,2,3),true,(51847/100000)⟩⟩, .regular ⟨.polynomial 41,[505, 14, 5],⟨areaIndex (0,2,5),true,(239569/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(239569/500000)⟩, ⟨areaIndex (0,2,3),true,(51847/100000)⟩, ⟨areaIndex (0,1,4),true,(405057/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(1359/6250)⟩, ⟨areaIndex (0,3,7),true,(241877/1000000)⟩, ⟨areaIndex (0,3,8),true,(266103/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(63473/250000)⟩, ⟨areaIndex (3,7,9),true,(12497/125000)⟩, ⟨areaIndex (4,7,8),true,(33389/200000)⟩,
   ⟨areaIndex (3,8,9),true,(65203/200000)⟩, ⟨areaIndex (3,7,8),true,(251157/1000000)⟩, ⟨areaIndex (2,4,8),true,(43489/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 118,[61, 386, 18],⟨areaIndex (0,2,5),false,(153981/200000)⟩⟩, .regular ⟨.polynomial 94,[6, 14, 471],⟨areaIndex (0,3,5),true,(127979/250000)⟩⟩,
   .regular ⟨.polynomial 95,[6, 499, 9],⟨areaIndex (0,3,9),true,(434853/1000000)⟩⟩, .regular ⟨.polynomial 96,[504, 433, 66],⟨areaIndex (0,4,5),false,(477441/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[504, 17, 470],⟨areaIndex (0,4,5),true,(338813/1000000)⟩⟩, .regular ⟨.polynomial 45,[391, 65, 465],⟨areaIndex (0,5,9),false,(863713/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[65, 25, 476],⟨areaIndex (1,3,5),true,(641287/1000000)⟩⟩, .regular ⟨.polynomial 98,[19, 26, 473],⟨areaIndex (1,4,5),true,(216023/500000)⟩⟩,
   .regular ⟨.polynomial 114,[62, 390, 470],⟨areaIndex (1,7,8),true,(241341/1000000)⟩⟩, .regular ⟨.polynomial 99,[489, 486, 23],⟨areaIndex (2,3,4),true,(376009/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 28, 476],⟨areaIndex (2,4,5),true,(458647/1000000)⟩⟩, .regular ⟨.polynomial 100,[481, 14, 28],⟨areaIndex (3,5,6),true,(428617/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(428617/1000000)⟩, ⟨areaIndex (2,4,5),true,(458647/1000000)⟩, ⟨areaIndex (2,3,4),true,(376009/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(241341/1000000)⟩, ⟨areaIndex (1,4,5),true,(216023/500000)⟩, ⟨areaIndex (1,3,5),true,(641287/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(863713/1000000)⟩, ⟨areaIndex (0,4,5),true,(338813/1000000)⟩, ⟨areaIndex (0,4,5),false,(477441/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(434853/1000000)⟩, ⟨areaIndex (0,3,5),true,(127979/250000)⟩, ⟨areaIndex (0,2,5),false,(153981/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[482, 22, 474],⟨areaIndex (3,5,7),true,(437157/1000000)⟩⟩, .regular ⟨.polynomial 52,[483, 22, 473],⟨areaIndex (3,5,9),true,(102403/200000)⟩⟩,
   .regular ⟨.polynomial 115,[480, 479, 31],⟨areaIndex (4,5,6),true,(304177/1000000)⟩⟩, .regular ⟨.polynomial 53,[481, 23, 477],⟨areaIndex (4,5,7),true,(70589/200000)⟩⟩,
   .support 101 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [89, 398] ⟨areaIndex (1,2,8),true,(117619/500000)⟩, .regular ⟨.polynomial 61,[47],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 63,[56],⟨areaIndex (3,4,5),false,(269/1000)⟩⟩, .regular ⟨.polynomial 102,[9],⟨areaIndex (2,4,5),false,(623991/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[9],⟨areaIndex (2,3,4),false,(541353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[476, 508, 36, 532, 534, 3],⟨areaIndex (1,2,6),true,(104219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[477, 509, 37, 533, 46, 15],⟨areaIndex (1,3,6),true,(240477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[478, 510, 38, 534, 25, 15],⟨areaIndex (1,4,6),true,(219801/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(219801/1000000)⟩, ⟨areaIndex (1,3,6),true,(240477/1000000)⟩, ⟨areaIndex (1,2,6),true,(104219/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(541353/1000000)⟩, ⟨areaIndex (2,4,5),false,(623991/1000000)⟩, ⟨areaIndex (3,4,5),false,(269/1000)⟩,
   ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (1,2,8),true,(117619/500000)⟩, ⟨areaIndex (4,5,7),true,(70589/200000)⟩,
   ⟨areaIndex (4,5,6),true,(304177/1000000)⟩, ⟨areaIndex (3,5,9),true,(102403/200000)⟩, ⟨areaIndex (3,5,7),true,(437157/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[479, 511, 39, 535, 58, 46, 13],⟨areaIndex (2,4,6),true,(403853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[480, 512, 40, 536, 58, 8, 43],⟨areaIndex (2,6,8),true,(128409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[481, 513, 41, 537, 30, 516, 13],⟨areaIndex (3,6,7),true,(222457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[482, 514, 42, 538, 23, 467],⟨areaIndex (4,5,6),false,(402129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[476, 35, 525, 32, 541, 58, 521],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[25, 495, 42, 529, 481, 28],⟨areaIndex (0,2,8),false,(666247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[26, 496, 43, 530, 54, 522, 23],⟨areaIndex (1,3,8),true,(198503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[25, 492, 528, 86, 28, 17],⟨areaIndex (3,7,9),true,(101953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 46, 509, 512, 545, 56, 34],⟨areaIndex (0,1,7),true,(177799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[12, 47, 510, 513, 34, 67],⟨areaIndex (0,2,7),true,(37753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[13, 48, 511, 514, 34, 32, 29],⟨areaIndex (0,5,7),true,(417803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 49, 512, 515, 17, 28, 27],⟨areaIndex (1,5,7),true,(95971/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(95971/250000)⟩, ⟨areaIndex (0,5,7),true,(417803/1000000)⟩, ⟨areaIndex (0,2,7),true,(37753/200000)⟩,
   ⟨areaIndex (0,1,7),true,(177799/1000000)⟩, ⟨areaIndex (3,7,9),true,(101953/1000000)⟩, ⟨areaIndex (1,3,8),true,(198503/500000)⟩,
   ⟨areaIndex (0,2,8),false,(666247/1000000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (4,5,6),false,(402129/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(222457/1000000)⟩, ⟨areaIndex (2,6,8),true,(128409/500000)⟩, ⟨areaIndex (2,4,6),true,(403853/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[15, 50, 513, 516, 14, 13, 12],⟨areaIndex (1,6,7),true,(147483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[16, 51, 514, 517, 75, 26],⟨areaIndex (2,5,7),true,(204371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[17, 52, 515, 518, 17],⟨areaIndex (3,4,7),false,(355353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 53, 516, 519, 405, 513],⟨areaIndex (3,5,7),false,(289697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 54, 517, 520, 20, 21],⟨areaIndex (4,5,7),false,(45581/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[20, 55, 518, 521, 47, 29, 26],⟨areaIndex (5,6,7),true,(146273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[408, 29, 4, 522, 32, 516],⟨areaIndex (3,4,7),true,(38153/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[3, 505, 53, 513, 33, 23, 520],⟨areaIndex (2,4,8),false,(348393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 506, 54, 514, 82, 6],⟨areaIndex (2,5,8),true,(75069/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[17, 62, 510, 511, 2, 32, 18],⟨areaIndex (3,7,8),true,(255077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 508, 54, 512, 41, 11],⟨areaIndex (0,5,8),true,(77187/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[6, 509, 55, 513, 39, 11],⟨areaIndex (1,5,8),true,(41619/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(41619/250000)⟩, ⟨areaIndex (0,5,8),true,(77187/500000)⟩, ⟨areaIndex (3,7,8),true,(255077/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(75069/500000)⟩, ⟨areaIndex (2,4,8),false,(348393/1000000)⟩, ⟨areaIndex (3,4,7),true,(38153/200000)⟩,
   ⟨areaIndex (5,6,7),true,(146273/500000)⟩, ⟨areaIndex (4,5,7),false,(45581/100000)⟩, ⟨areaIndex (3,5,7),false,(289697/500000)⟩,
   ⟨areaIndex (3,4,7),false,(355353/1000000)⟩, ⟨areaIndex (2,5,7),true,(204371/1000000)⟩, ⟨areaIndex (1,6,7),true,(147483/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[7, 510, 56, 514, 24, 535, 11],⟨areaIndex (1,6,8),true,(129987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[8, 511, 57, 515, 34, 7],⟨areaIndex (5,6,8),true,(487/4000)⟩⟩,
   .regular ⟨.polynomial 0,[561, 551, 26],⟨areaIndex (0,1,4),true,(405801/1000000)⟩⟩, .regular ⟨.polynomial 2,[562, 549, 2],⟨areaIndex (0,1,8),true,(315987/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[18, 56, 532],⟨areaIndex (0,2,3),true,(261821/500000)⟩⟩, .regular ⟨.polynomial 3,[559, 554, 28],⟨areaIndex (0,2,4),true,(589853/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[560, 552, 28],⟨areaIndex (0,2,8),true,(221409/500000)⟩⟩, .regular ⟨.polynomial 104,[59, 552, 23],⟨areaIndex (0,3,9),true,(43683/100000)⟩⟩,
   .regular ⟨.polynomial 105,[556, 9, 522],⟨areaIndex (0,4,5),true,(170187/500000)⟩⟩, .regular ⟨.polynomial 69,[28, 547, 537],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[27, 10, 528],⟨areaIndex (1,3,5),true,(328241/500000)⟩⟩, .regular ⟨.polynomial 106,[71, 11, 525],⟨areaIndex (1,4,5),true,(349/800)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(349/800)⟩, ⟨areaIndex (1,3,5),true,(328241/500000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(170187/500000)⟩, ⟨areaIndex (0,3,9),true,(43683/100000)⟩, ⟨areaIndex (0,2,8),true,(221409/500000)⟩,
   ⟨areaIndex (0,2,4),true,(589853/1000000)⟩, ⟨areaIndex (0,2,3),true,(261821/500000)⟩, ⟨areaIndex (0,1,8),true,(315987/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(405801/1000000)⟩, ⟨areaIndex (5,6,8),true,(487/4000)⟩, ⟨areaIndex (1,6,8),true,(129987/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 70,[540, 537, 17],⟨areaIndex (2,3,4),true,(75353/200000)⟩⟩, .regular ⟨.polynomial 122,[541, 23, 48],⟨areaIndex (2,3,5),true,(11477/15625)⟩⟩,
   .regular ⟨.polynomial 71,[73, 17, 528],⟨areaIndex (2,4,5),true,(460583/1000000)⟩⟩, .regular ⟨.polynomial 72,[533, 17, 525],⟨areaIndex (3,5,7),true,(441077/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[530, 529, 14],⟨areaIndex (4,5,6),true,(1231/4000)⟩⟩, .regular ⟨.polynomial 116,[578, 85, 14, 12, 517],⟨areaIndex (0,1,3),true,(11429/40000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 543, 12, 546, 45],⟨areaIndex (0,2,7),true,(191289/1000000)⟩⟩, .regular ⟨.polynomial 117,[9, 4, 49, 6, 433],⟨areaIndex (1,2,4),true,(140289/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 545, 548, 5, 47],⟨areaIndex (2,5,7),true,(20531/100000)⟩⟩, .regular ⟨.polynomial 77,[18, 543, 12, 561, 509],⟨areaIndex (0,3,4),true,(79541/250000)⟩⟩,
   .regular ⟨.polynomial 123,[452, 50, 52, 536, 10],⟨areaIndex (2,5,8),false,(265733/1000000)⟩⟩, .regular ⟨.polynomial 124,[11, 533, 35, 537, 30],⟨areaIndex (1,5,8),true,(167333/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(167333/1000000)⟩, ⟨areaIndex (2,5,8),false,(265733/1000000)⟩, ⟨areaIndex (0,3,4),true,(79541/250000)⟩,
   ⟨areaIndex (2,5,7),true,(20531/100000)⟩, ⟨areaIndex (1,2,4),true,(140289/500000)⟩, ⟨areaIndex (0,2,7),true,(191289/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(11429/40000)⟩, ⟨areaIndex (4,5,6),true,(1231/4000)⟩, ⟨areaIndex (3,5,7),true,(441077/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(460583/1000000)⟩, ⟨areaIndex (2,3,5),true,(11477/15625)⟩, ⟨areaIndex (2,3,4),true,(75353/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 79,[10, 534, 3, 542, 32],⟨areaIndex (2,5,8),true,(30171/200000)⟩⟩, .regular ⟨.polynomial 111,[8, 535, 539, 31, 32],⟨areaIndex (5,6,8),true,(122479/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[585, 9, 575, 561, 504],⟨areaIndex (1,4,6),true,(221597/1000000)⟩⟩, .regular ⟨.polynomial 19,[586, 1, 573, 562, 504],⟨areaIndex (0,5,6),true,(6747/50000)⟩⟩,
   .regular ⟨.polynomial 112,[556, 60, 553, 12, 37],⟨areaIndex (2,5,7),true,(51951/250000)⟩⟩, .regular ⟨.polynomial 80,[25, 543, 577, 5, 463],⟨areaIndex (1,4,8),true,(44813/250000)⟩⟩,
   .regular ⟨.polynomial 81,[23, 544, 578, 5, 34],⟨areaIndex (0,5,8),true,(6339/40000)⟩⟩, .regular ⟨.polynomial 81,[24, 545, 579, 6, 465],⟨areaIndex (2,4,8),true,(220179/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[49, 542, 71, 550, 462],⟨areaIndex (3,7,8),true,(256911/1000000)⟩⟩, .regular ⟨.polynomial 83,[3, 543, 72, 547, 463],⟨areaIndex (4,7,8),true,(169273/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[26, 543, 579, 68, 76],⟨areaIndex (3,7,9),true,(51083/500000)⟩⟩, .regular ⟨.polynomial 85,[65, 581, 570, 28, 61, 4, 537],⟨areaIndex (2,5,6),true,(128491/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(128491/500000)⟩, ⟨areaIndex (3,7,9),true,(51083/500000)⟩, ⟨areaIndex (4,7,8),true,(169273/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(256911/1000000)⟩, ⟨areaIndex (2,4,8),true,(220179/1000000)⟩, ⟨areaIndex (0,5,8),true,(6339/40000)⟩,
   ⟨areaIndex (1,4,8),true,(44813/250000)⟩, ⟨areaIndex (2,5,7),true,(51951/250000)⟩, ⟨areaIndex (0,5,6),true,(6747/50000)⟩,
   ⟨areaIndex (1,4,6),true,(221597/1000000)⟩, ⟨areaIndex (5,6,8),true,(122479/1000000)⟩, ⟨areaIndex (2,5,8),true,(30171/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 86,[576, 5, 558, 32, 25, 584, 524],⟨areaIndex (0,3,8),true,(68289/250000)⟩⟩, .regular ⟨.polynomial 35,[19, 547, 575, 6, 52, 555, 467],⟨areaIndex (0,3,7),true,(250331/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[25, 548, 563, 556, 566, 552, 15],⟨areaIndex (3,4,7),true,(196953/1000000)⟩⟩, .regular ⟨.polynomial 91,[21, 552, 579, 585, 17, 38, 543],⟨areaIndex (3,6,8),true,(8873/40000)⟩⟩,
   .regular ⟨.polynomial 36,[599, 589, 13],⟨areaIndex (0,1,4),true,(407597/1000000)⟩⟩, .regular ⟨.polynomial 92,[22, 3, 569],⟨areaIndex (0,2,3),true,(26731/50000)⟩⟩,
   .regular ⟨.polynomial 118,[60, 476, 17],⟨areaIndex (0,2,5),false,(766149/1000000)⟩⟩, .regular ⟨.polynomial 96,[592, 521, 63],⟨areaIndex (0,4,5),false,(119329/250000)⟩⟩,
   .regular ⟨.polynomial 121,[61, 20, 562],⟨areaIndex (1,3,5),true,(657339/1000000)⟩⟩, .regular ⟨.polynomial 98,[15, 21, 559],⟨areaIndex (1,4,5),true,(87917/200000)⟩⟩,
   .regular ⟨.polynomial 114,[58, 476, 556],⟨areaIndex (1,7,8),true,(245807/1000000)⟩⟩, .regular ⟨.polynomial 99,[575, 572, 8],⟨areaIndex (2,3,4),true,(382953/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(382953/1000000)⟩, ⟨areaIndex (1,7,8),true,(245807/1000000)⟩, ⟨areaIndex (1,4,5),true,(87917/200000)⟩,
   ⟨areaIndex (1,3,5),true,(657339/1000000)⟩, ⟨areaIndex (0,4,5),false,(119329/250000)⟩, ⟨areaIndex (0,2,5),false,(766149/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(26731/50000)⟩, ⟨areaIndex (0,1,4),true,(407597/1000000)⟩, ⟨areaIndex (3,6,8),true,(8873/40000)⟩,
   ⟨areaIndex (3,4,7),true,(196953/1000000)⟩, ⟨areaIndex (0,3,7),true,(250331/1000000)⟩, ⟨areaIndex (0,3,8),true,(68289/250000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 125,[576, 19, 32],⟨areaIndex (2,3,5),true,(741881/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 24, 563],⟨areaIndex (2,4,5),true,(232017/500000)⟩⟩,
   .regular ⟨.polynomial 100,[568, 10, 24],⟨areaIndex (3,5,6),true,(54663/125000)⟩⟩, .regular ⟨.polynomial 51,[569, 18, 561],⟨areaIndex (3,5,7),true,(442911/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[566, 565, 26],⟨areaIndex (4,5,6),true,(308479/1000000)⟩⟩, .regular ⟨.polynomial 53,[567, 19, 563],⟨areaIndex (4,5,7),true,(355273/1000000)⟩⟩,
   .support 101 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [84, 484] ⟨areaIndex (1,2,8),true,(117633/500000)⟩, .regular ⟨.polynomial 61,[45],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[7],⟨areaIndex (3,4,5),false,(258119/1000000)⟩⟩, .regular ⟨.polynomial 102,[9],⟨areaIndex (2,4,5),false,(617047/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[8],⟨areaIndex (2,3,4),false,(267983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[562, 594, 31, 618, 620, 3],⟨areaIndex (1,2,6),true,(5211/50000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(5211/50000)⟩, ⟨areaIndex (2,3,4),false,(267983/500000)⟩, ⟨areaIndex (2,4,5),false,(617047/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(258119/1000000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (1,2,8),true,(117633/500000)⟩,
   ⟨areaIndex (4,5,7),true,(355273/1000000)⟩, ⟨areaIndex (4,5,6),true,(308479/1000000)⟩, ⟨areaIndex (3,5,7),true,(442911/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(54663/125000)⟩, ⟨areaIndex (2,4,5),true,(232017/500000)⟩, ⟨areaIndex (2,3,5),true,(741881/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[563, 595, 32, 619, 42, 15],⟨areaIndex (1,3,6),true,(247623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[564, 596, 33, 620, 20, 15],⟨areaIndex (1,4,6),true,(222447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[565, 597, 34, 621, 56, 42, 12],⟨areaIndex (2,4,6),true,(102489/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[566, 598, 35, 622, 56, 8, 38],⟨areaIndex (2,6,8),true,(64919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[567, 599, 36, 623, 26, 602, 12],⟨areaIndex (3,6,7),true,(56547/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[568, 600, 37, 624, 21, 553],⟨areaIndex (4,5,6),false,(25131/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[562, 31, 611, 28, 627, 56, 607],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[23, 581, 36, 615, 567, 24],⟨areaIndex (0,2,8),false,(166367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[24, 582, 37, 616, 50, 608, 23],⟨areaIndex (1,3,8),true,(407337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 30, 594, 597, 630, 51, 28],⟨areaIndex (0,1,7),true,(181029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 31, 595, 598, 28, 64],⟨areaIndex (0,2,7),true,(48779/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 32, 596, 599, 15, 26, 25],⟨areaIndex (1,5,7),true,(24299/62500)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(24299/62500)⟩, ⟨areaIndex (0,2,7),true,(48779/250000)⟩, ⟨areaIndex (0,1,7),true,(181029/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(407337/1000000)⟩, ⟨areaIndex (0,2,8),false,(166367/250000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩,
   ⟨areaIndex (4,5,6),false,(25131/62500)⟩, ⟨areaIndex (3,6,7),true,(56547/250000)⟩, ⟨areaIndex (2,6,8),true,(64919/250000)⟩,
   ⟨areaIndex (2,4,6),true,(102489/250000)⟩, ⟨areaIndex (1,4,6),true,(222447/1000000)⟩, ⟨areaIndex (1,3,6),true,(247623/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[13, 33, 597, 600, 12, 11, 10],⟨areaIndex (1,6,7),true,(149617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[14, 34, 598, 601, 24, 23],⟨areaIndex (2,5,7),true,(6539/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[15, 35, 599, 602, 15],⟨areaIndex (3,4,7),false,(174983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 36, 600, 603, 489, 597],⟨areaIndex (3,5,7),false,(576101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 37, 601, 604, 18, 19],⟨areaIndex (4,5,7),false,(223849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[18, 38, 602, 605, 41, 26, 24],⟨areaIndex (5,6,7),true,(148603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 588, 45, 596, 30, 20, 603],⟨areaIndex (2,4,8),false,(68199/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 589, 46, 597, 30, 5],⟨areaIndex (2,5,8),true,(7677/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[14, 54, 593, 594, 41, 28, 15],⟨areaIndex (3,7,8),true,(260601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[4, 591, 47, 595, 35, 9],⟨areaIndex (1,5,8),true,(43019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[5, 592, 48, 596, 20, 617, 9],⟨areaIndex (1,6,8),true,(2633/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[6, 593, 49, 597, 30, 5],⟨areaIndex (5,6,8),true,(62909/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(62909/500000)⟩, ⟨areaIndex (1,6,8),true,(2633/20000)⟩, ⟨areaIndex (1,5,8),true,(43019/250000)⟩,
   ⟨areaIndex (3,7,8),true,(260601/1000000)⟩, ⟨areaIndex (2,5,8),true,(7677/50000)⟩, ⟨areaIndex (2,4,8),false,(68199/200000)⟩,
   ⟨areaIndex (5,6,7),true,(148603/500000)⟩, ⟨areaIndex (4,5,7),false,(223849/500000)⟩, ⟨areaIndex (3,5,7),false,(576101/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(174983/500000)⟩, ⟨areaIndex (2,5,7),true,(6539/31250)⟩, ⟨areaIndex (1,6,7),true,(149617/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 0,[643, 633, 22],⟨areaIndex (0,1,4),true,(408447/1000000)⟩⟩, .regular ⟨.polynomial 2,[644, 631, 2],⟨areaIndex (0,1,8),true,(6353/20000)⟩⟩,
   .regular ⟨.polynomial 103,[15, 48, 614],⟨areaIndex (0,2,3),true,(538447/1000000)⟩⟩, .regular ⟨.polynomial 3,[641, 636, 24],⟨areaIndex (0,2,4),true,(148989/250000)⟩⟩,
   .regular ⟨.polynomial 68,[642, 634, 24],⟨areaIndex (0,2,8),true,(111419/250000)⟩⟩, .regular ⟨.polynomial 69,[22, 627, 617],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 106,[60, 8, 604],⟨areaIndex (1,4,5),true,(55541/125000)⟩⟩, .regular ⟨.polynomial 122,[619, 17, 39],⟨areaIndex (2,3,5),true,(745159/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[60, 12, 606],⟨areaIndex (2,4,5),true,(466719/1000000)⟩⟩, .regular ⟨.polynomial 72,[611, 12, 603],⟨areaIndex (3,5,7),true,(446601/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[608, 607, 10],⟨areaIndex (4,5,6),true,(155909/500000)⟩⟩, .regular ⟨.polynomial 126,[656, 58, 9, 8, 27],⟨areaIndex (0,1,3),true,(36899/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(36899/125000)⟩, ⟨areaIndex (4,5,6),true,(155909/500000)⟩, ⟨areaIndex (3,5,7),true,(446601/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(466719/1000000)⟩, ⟨areaIndex (2,3,5),true,(745159/1000000)⟩, ⟨areaIndex (1,4,5),true,(55541/125000)⟩,
   ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,2,8),true,(111419/250000)⟩, ⟨areaIndex (0,2,4),true,(148989/250000)⟩,
   ⟨areaIndex (0,2,3),true,(538447/1000000)⟩, ⟨areaIndex (0,1,8),true,(6353/20000)⟩, ⟨areaIndex (0,1,4),true,(408447/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 108,[11, 631, 655, 5, 599],⟨areaIndex (1,4,6),true,(55979/250000)⟩⟩, .regular ⟨.polynomial 11,[10, 622, 9, 625, 38],⟨areaIndex (0,2,7),true,(196839/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[8, 5, 42, 50, 512],⟨areaIndex (1,2,4),true,(284709/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 624, 627, 6, 40],⟨areaIndex (2,5,7),true,(210283/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[530, 42, 44, 614, 9],⟨areaIndex (2,5,8),false,(25729/100000)⟩⟩, .regular ⟨.polynomial 124,[10, 611, 29, 615, 24],⟨areaIndex (1,5,8),true,(173061/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[10, 612, 2, 620, 26],⟨areaIndex (2,5,8),true,(154237/1000000)⟩⟩, .regular ⟨.polynomial 111,[8, 613, 617, 25, 26],⟨areaIndex (5,6,8),true,(7907/62500)⟩⟩,
   .regular ⟨.polynomial 19,[663, 0, 650, 639, 581],⟨areaIndex (0,5,6),true,(27493/200000)⟩⟩, .regular ⟨.polynomial 112,[633, 51, 630, 11, 30],⟨areaIndex (2,5,7),true,(21309/100000)⟩⟩,
   .regular ⟨.polynomial 80,[20, 620, 654, 4, 540],⟨areaIndex (1,4,8),true,(181993/1000000)⟩⟩, .regular ⟨.polynomial 81,[18, 621, 655, 4, 28],⟨areaIndex (0,5,8),true,(32723/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32723/200000)⟩, ⟨areaIndex (1,4,8),true,(181993/1000000)⟩, ⟨areaIndex (2,5,7),true,(21309/100000)⟩,
   ⟨areaIndex (0,5,6),true,(27493/200000)⟩, ⟨areaIndex (5,6,8),true,(7907/62500)⟩, ⟨areaIndex (2,5,8),true,(154237/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(173061/1000000)⟩, ⟨areaIndex (2,5,8),false,(25729/100000)⟩, ⟨areaIndex (2,5,7),true,(210283/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(284709/1000000)⟩, ⟨areaIndex (0,2,7),true,(196839/1000000)⟩, ⟨areaIndex (1,4,6),true,(55979/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 81,[19, 622, 656, 5, 542],⟨areaIndex (2,4,8),true,(222493/1000000)⟩⟩, .regular ⟨.polynomial 82,[40, 619, 62, 627, 539],⟨areaIndex (3,7,8),true,(131433/500000)⟩⟩,
   .regular ⟨.polynomial 83,[3, 620, 63, 624, 540],⟨areaIndex (4,7,8),true,(172173/1000000)⟩⟩, .regular ⟨.polynomial 85,[55, 657, 646, 22, 51, 3, 613],⟨areaIndex (2,5,6),true,(12969/50000)⟩⟩,
   .regular ⟨.polynomial 127,[64, 4, 634, 23, 20, 660, 54],⟨areaIndex (0,3,8),true,(281023/1000000)⟩⟩, .regular ⟨.polynomial 35,[17, 623, 651, 5, 43, 631, 543],⟨areaIndex (0,3,7),true,(25751/100000)⟩⟩,
   .regular ⟨.polynomial 90,[66, 624, 639, 632, 642, 628, 13],⟨areaIndex (3,4,7),true,(205653/1000000)⟩⟩, .regular ⟨.polynomial 128,[67, 11, 637, 51, 23, 628, 57],⟨areaIndex (3,6,8),true,(114981/500000)⟩⟩,
   .regular ⟨.polynomial 36,[675, 665, 19],⟨areaIndex (0,1,4),true,(102479/250000)⟩⟩, .regular ⟨.polynomial 92,[19, 3, 645],⟨areaIndex (0,2,3),true,(547349/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[50, 552, 15],⟨areaIndex (0,2,5),false,(190497/250000)⟩⟩, .regular ⟨.polynomial 96,[668, 597, 53],⟨areaIndex (0,4,5),false,(477283/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(477283/1000000)⟩, ⟨areaIndex (0,2,5),false,(190497/250000)⟩, ⟨areaIndex (0,2,3),true,(547349/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(102479/250000)⟩, ⟨areaIndex (3,6,8),true,(114981/500000)⟩, ⟨areaIndex (3,4,7),true,(205653/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(25751/100000)⟩, ⟨areaIndex (0,3,8),true,(281023/1000000)⟩, ⟨areaIndex (2,5,6),true,(12969/50000)⟩,
   ⟨areaIndex (4,7,8),true,(172173/1000000)⟩, ⟨areaIndex (3,7,8),true,(131433/500000)⟩, ⟨areaIndex (2,4,8),true,(222493/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 121,[51, 18, 638],⟨areaIndex (1,3,5),true,(336699/500000)⟩⟩, .regular ⟨.polynomial 98,[14, 19, 635],⟨areaIndex (1,4,5),true,(224027/500000)⟩⟩,
   .regular ⟨.polynomial 114,[50, 552, 632],⟨areaIndex (1,7,8),true,(250707/1000000)⟩⟩, .regular ⟨.polynomial 99,[651, 648, 8],⟨areaIndex (2,3,4),true,(391653/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[652, 18, 30],⟨areaIndex (2,3,5),true,(752691/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 22, 639],⟨areaIndex (2,4,5),true,(46973/100000)⟩⟩,
   .regular ⟨.polynomial 100,[644, 10, 22],⟨areaIndex (3,5,6),true,(224737/500000)⟩⟩, .regular ⟨.polynomial 51,[645, 17, 637],⟨areaIndex (3,5,7),true,(224433/500000)⟩⟩,
   .regular ⟨.polynomial 115,[642, 641, 24],⟨areaIndex (4,5,6),true,(4883/15625)⟩⟩, .regular ⟨.polynomial 53,[643, 18, 639],⟨areaIndex (4,5,7),true,(358173/1000000)⟩⟩,
   .support 101 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [74, 560] ⟨areaIndex (1,2,8),true,(235269/1000000)⟩, .regular ⟨.polynomial 61,[41],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(3799/12500)⟩, ⟨areaIndex (1,2,8),true,(235269/1000000)⟩, ⟨areaIndex (4,5,7),true,(358173/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(4883/15625)⟩, ⟨areaIndex (3,5,7),true,(224433/500000)⟩, ⟨areaIndex (3,5,6),true,(224737/500000)⟩,
   ⟨areaIndex (2,4,5),true,(46973/100000)⟩, ⟨areaIndex (2,3,5),true,(752691/1000000)⟩, ⟨areaIndex (2,3,4),true,(391653/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(250707/1000000)⟩, ⟨areaIndex (1,4,5),true,(224027/500000)⟩, ⟨areaIndex (1,3,5),true,(336699/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 63,[7],⟨areaIndex (3,4,5),false,(247309/1000000)⟩⟩, .regular ⟨.polynomial 102,[9],⟨areaIndex (2,4,5),false,(608347/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[8],⟨areaIndex (2,3,4),false,(53027/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[638, 670, 30, 694, 39, 14],⟨areaIndex (1,3,6),true,(127163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[639, 671, 31, 695, 19, 14],⟨areaIndex (1,4,6),true,(704/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[640, 672, 32, 696, 49, 38, 11],⟨areaIndex (2,4,6),true,(83003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[641, 673, 33, 697, 49, 7, 35],⟨areaIndex (2,6,8),true,(26221/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[642, 674, 34, 698, 25, 677, 11],⟨areaIndex (3,6,7),true,(57409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[643, 675, 35, 699, 20, 628],⟨areaIndex (4,5,6),false,(402087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[21, 655, 33, 689, 641, 22],⟨areaIndex (0,2,8),false,(166161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[22, 656, 34, 690, 46, 682, 21],⟨areaIndex (1,3,8),true,(6507/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[23, 657, 35, 691, 29, 28, 15],⟨areaIndex (3,7,8),true,(65787/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(65787/250000)⟩, ⟨areaIndex (1,3,8),true,(6507/15625)⟩, ⟨areaIndex (0,2,8),false,(166161/250000)⟩,
   ⟨areaIndex (4,5,6),false,(402087/1000000)⟩, ⟨areaIndex (3,6,7),true,(57409/250000)⟩, ⟨areaIndex (2,6,8),true,(26221/100000)⟩,
   ⟨areaIndex (2,4,6),true,(83003/200000)⟩, ⟨areaIndex (1,4,6),true,(704/3125)⟩, ⟨areaIndex (1,3,6),true,(127163/500000)⟩,
   ⟨areaIndex (2,3,4),false,(53027/100000)⟩, ⟨areaIndex (2,4,5),false,(608347/1000000)⟩, ⟨areaIndex (3,4,5),false,(247309/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 29, 669, 672, 705, 48, 27],⟨areaIndex (0,1,7),true,(92021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 30, 670, 673, 27, 57],⟨areaIndex (0,2,7),true,(40103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 31, 671, 674, 14, 25, 24],⟨areaIndex (1,5,7),true,(196999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[12, 32, 672, 675, 87, 11, 10],⟨areaIndex (1,6,7),true,(151777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 33, 673, 676, 23, 22],⟨areaIndex (2,5,7),true,(214391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[14, 34, 674, 677, 14],⟨areaIndex (3,4,7),false,(34427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[15, 35, 675, 678, 564, 672],⟨areaIndex (3,5,7),false,(286273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[16, 36, 676, 679, 17, 18],⟨areaIndex (4,5,7),false,(219167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[17, 37, 677, 680, 40, 25, 23],⟨areaIndex (5,6,7),true,(302037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 663, 9, 671, 28, 4],⟨areaIndex (2,5,8),true,(31417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[13, 50, 667, 668, 39, 26, 14],⟨areaIndex (3,7,8),true,(267453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[3, 665, 44, 669, 33, 8],⟨areaIndex (1,5,8),true,(35731/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35731/200000)⟩, ⟨areaIndex (3,7,8),true,(267453/1000000)⟩, ⟨areaIndex (2,5,8),true,(31417/200000)⟩,
   ⟨areaIndex (5,6,7),true,(302037/1000000)⟩, ⟨areaIndex (4,5,7),false,(219167/500000)⟩, ⟨areaIndex (3,5,7),false,(286273/500000)⟩,
   ⟨areaIndex (3,4,7),false,(34427/100000)⟩, ⟨areaIndex (2,5,7),true,(214391/1000000)⟩, ⟨areaIndex (1,6,7),true,(151777/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(196999/500000)⟩, ⟨areaIndex (0,2,7),true,(40103/200000)⟩, ⟨areaIndex (0,1,7),true,(92021/500000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[4, 666, 45, 670, 19, 691, 8],⟨areaIndex (1,6,8),true,(26707/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[5, 667, 46, 671, 23, 682],⟨areaIndex (2,4,8),false,(165237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[6, 668, 47, 672, 29, 5],⟨areaIndex (5,6,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 0,[718, 708, 22],⟨areaIndex (0,1,4),true,(5141/12500)⟩⟩,
   .regular ⟨.polynomial 2,[719, 706, 3],⟨areaIndex (0,1,8),true,(63907/200000)⟩⟩, .regular ⟨.polynomial 103,[15, 47, 689],⟨areaIndex (0,2,3),true,(22041/40000)⟩⟩,
   .regular ⟨.polynomial 3,[716, 711, 24],⟨areaIndex (0,2,4),true,(120203/200000)⟩⟩, .regular ⟨.polynomial 68,[717, 709, 24],⟨areaIndex (0,2,8),true,(44821/100000)⟩⟩,
   .regular ⟨.polynomial 106,[57, 8, 678],⟨areaIndex (1,4,5),true,(28353/62500)⟩⟩, .regular ⟨.polynomial 5,[18, 697, 674],⟨areaIndex (1,5,9),true,(289999/500000)⟩⟩,
   .regular ⟨.polynomial 122,[694, 17, 38],⟨areaIndex (2,3,5),true,(756257/1000000)⟩⟩, .regular ⟨.polynomial 71,[58, 13, 681],⟨areaIndex (2,4,5),true,(236289/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(236289/500000)⟩, ⟨areaIndex (2,3,5),true,(756257/1000000)⟩, ⟨areaIndex (1,5,9),true,(289999/500000)⟩,
   ⟨areaIndex (1,4,5),true,(28353/62500)⟩, ⟨areaIndex (0,2,8),true,(44821/100000)⟩, ⟨areaIndex (0,2,4),true,(120203/200000)⟩,
   ⟨areaIndex (0,2,3),true,(22041/40000)⟩, ⟨areaIndex (0,1,8),true,(63907/200000)⟩, ⟨areaIndex (0,1,4),true,(5141/12500)⟩,
   ⟨areaIndex (5,6,8),true,(130387/1000000)⟩, ⟨areaIndex (2,4,8),false,(165237/500000)⟩, ⟨areaIndex (1,6,8),true,(26707/200000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 72,[686, 13, 678],⟨areaIndex (3,5,7),true,(453453/1000000)⟩⟩, .regular ⟨.polynomial 107,[683, 682, 10],⟨areaIndex (4,5,6),true,(316387/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[731, 57, 9, 8, 28],⟨areaIndex (0,1,3),true,(304233/1000000)⟩⟩, .regular ⟨.polynomial 108,[11, 706, 730, 6, 674],⟨areaIndex (1,4,6),true,(227107/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 697, 9, 700, 37],⟨areaIndex (0,2,7),true,(202047/1000000)⟩⟩, .regular ⟨.polynomial 117,[83, 5, 41, 49, 587],⟨areaIndex (1,2,4),true,(72397/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 699, 702, 6, 39],⟨areaIndex (2,5,7),true,(43103/200000)⟩⟩, .regular ⟨.polynomial 123,[605, 41, 43, 689, 10],⟨areaIndex (2,5,8),false,(61893/250000)⟩⟩,
   .regular ⟨.polynomial 124,[11, 686, 29, 690, 24],⟨areaIndex (1,5,8),true,(89921/500000)⟩⟩, .regular ⟨.polynomial 79,[10, 687, 2, 695, 26],⟨areaIndex (2,5,8),true,(157847/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[8, 688, 692, 25, 26],⟨areaIndex (5,6,8),true,(131209/1000000)⟩⟩, .regular ⟨.polynomial 19,[738, 0, 725, 714, 656],⟨areaIndex (0,5,6),true,(140407/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(140407/1000000)⟩, ⟨areaIndex (5,6,8),true,(131209/1000000)⟩, ⟨areaIndex (2,5,8),true,(157847/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(89921/500000)⟩, ⟨areaIndex (2,5,8),false,(61893/250000)⟩, ⟨areaIndex (2,5,7),true,(43103/200000)⟩,
   ⟨areaIndex (1,2,4),true,(72397/250000)⟩, ⟨areaIndex (0,2,7),true,(202047/1000000)⟩, ⟨areaIndex (1,4,6),true,(227107/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(304233/1000000)⟩, ⟨areaIndex (4,5,6),true,(316387/1000000)⟩, ⟨areaIndex (3,5,7),true,(453453/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 112,[708, 50, 705, 11, 30],⟨areaIndex (2,5,7),true,(877/4000)⟩⟩, .regular ⟨.polynomial 80,[20, 695, 729, 4, 615],⟨areaIndex (1,4,8),true,(185207/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[18, 696, 730, 4, 24],⟨areaIndex (0,5,8),true,(21319/125000)⟩⟩, .regular ⟨.polynomial 81,[19, 697, 731, 5, 617],⟨areaIndex (2,4,8),true,(56193/250000)⟩⟩,
   .regular ⟨.polynomial 82,[41, 694, 61, 702, 614],⟨areaIndex (3,7,8),true,(53701/200000)⟩⟩, .regular ⟨.polynomial 83,[3, 695, 62, 699, 615],⟨areaIndex (4,7,8),true,(175439/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[54, 732, 721, 22, 126, 3, 688],⟨areaIndex (2,5,6),true,(131123/500000)⟩⟩, .regular ⟨.polynomial 127,[63, 4, 709, 23, 20, 735, 53],⟨areaIndex (0,3,8),true,(293931/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 698, 726, 5, 43, 706, 618],⟨areaIndex (0,3,7),true,(265153/1000000)⟩⟩, .regular ⟨.polynomial 90,[65, 699, 714, 707, 717, 703, 13],⟨areaIndex (3,4,7),true,(108497/500000)⟩⟩,
   .regular ⟨.polynomial 128,[66, 11, 712, 51, 23, 703, 56],⟨areaIndex (3,6,8),true,(30021/125000)⟩⟩, .regular ⟨.polynomial 36,[750, 740, 19],⟨areaIndex (0,1,4),true,(413107/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(413107/1000000)⟩, ⟨areaIndex (3,6,8),true,(30021/125000)⟩, ⟨areaIndex (3,4,7),true,(108497/500000)⟩,
   ⟨areaIndex (0,3,7),true,(265153/1000000)⟩, ⟨areaIndex (0,3,8),true,(293931/1000000)⟩, ⟨areaIndex (2,5,6),true,(131123/500000)⟩,
   ⟨areaIndex (4,7,8),true,(175439/1000000)⟩, ⟨areaIndex (3,7,8),true,(53701/200000)⟩, ⟨areaIndex (2,4,8),true,(56193/250000)⟩,
   ⟨areaIndex (0,5,8),true,(21319/125000)⟩, ⟨areaIndex (1,4,8),true,(185207/1000000)⟩, ⟨areaIndex (2,5,7),true,(877/4000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 38,[751, 12, 727],⟨areaIndex (0,1,5),true,(326407/1000000)⟩⟩, .regular ⟨.polynomial 129,[0, 695, 16],⟨areaIndex (0,5,8),true,(85871/500000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 5, 722],⟨areaIndex (0,2,3),true,(2801/5000)⟩⟩, .regular ⟨.polynomial 118,[53, 629, 17],⟨areaIndex (0,2,5),false,(378777/500000)⟩⟩,
   .regular ⟨.polynomial 96,[745, 674, 55],⟨areaIndex (0,4,5),false,(238637/500000)⟩⟩, .regular ⟨.polynomial 121,[54, 20, 715],⟨areaIndex (1,3,5),true,(68929/100000)⟩⟩,
   .regular ⟨.polynomial 98,[16, 21, 712],⟨areaIndex (1,4,5),true,(458049/1000000)⟩⟩, .regular ⟨.polynomial 114,[52, 629, 709],⟨areaIndex (1,7,8),true,(255921/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[630, 34, 708],⟨areaIndex (1,8,9),true,(441921/1000000)⟩⟩, .regular ⟨.polynomial 99,[729, 726, 11],⟨areaIndex (2,3,4),true,(201497/500000)⟩⟩,
   .regular ⟨.polynomial 125,[730, 21, 33],⟨areaIndex (2,3,5),true,(765703/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 25, 717],⟨areaIndex (2,4,5),true,(475619/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(475619/1000000)⟩, ⟨areaIndex (2,3,5),true,(765703/1000000)⟩, ⟨areaIndex (2,3,4),true,(201497/500000)⟩,
   ⟨areaIndex (1,8,9),true,(441921/1000000)⟩, ⟨areaIndex (1,7,8),true,(255921/1000000)⟩, ⟨areaIndex (1,4,5),true,(458049/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(68929/100000)⟩, ⟨areaIndex (0,4,5),false,(238637/500000)⟩, ⟨areaIndex (0,2,5),false,(378777/500000)⟩,
   ⟨areaIndex (0,2,3),true,(2801/5000)⟩, ⟨areaIndex (0,5,8),true,(85871/500000)⟩, ⟨areaIndex (0,1,5),true,(326407/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 100,[722, 13, 25],⟨areaIndex (3,5,6),true,(464377/1000000)⟩⟩, .regular ⟨.polynomial 51,[723, 20, 715],⟨areaIndex (3,5,7),true,(90901/200000)⟩⟩,
   .regular ⟨.polynomial 115,[720, 719, 27],⟨areaIndex (4,5,6),true,(317209/1000000)⟩⟩, .regular ⟨.polynomial 53,[721, 21, 717],⟨areaIndex (4,5,7),true,(361439/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5],⟨areaIndex (3,4,5),false,(234297/1000000)⟩⟩, .regular ⟨.polynomial 102,[7],⟨areaIndex (2,4,5),false,(298503/500000)⟩⟩,
   .regular ⟨.polynomial 102,[6],⟨areaIndex (2,3,4),false,(524381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[714, 746, 31, 770, 40, 13],⟨areaIndex (1,3,6),true,(32609/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[715, 747, 32, 771, 20, 13],⟨areaIndex (1,4,6),true,(114371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[716, 748, 33, 772, 18, 123, 10],⟨areaIndex (2,3,6),true,(30779/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[717, 749, 34, 773, 51, 40, 10],⟨areaIndex (2,4,6),true,(420207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[718, 750, 35, 774, 42, 148, 34],⟨areaIndex (2,6,7),true,(20827/125000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(20827/125000)⟩, ⟨areaIndex (2,4,6),true,(420207/1000000)⟩, ⟨areaIndex (2,3,6),true,(30779/62500)⟩,
   ⟨areaIndex (1,4,6),true,(114371/500000)⟩, ⟨areaIndex (1,3,6),true,(32609/125000)⟩, ⟨areaIndex (2,3,4),false,(524381/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(298503/500000)⟩, ⟨areaIndex (3,4,5),false,(234297/1000000)⟩, ⟨areaIndex (4,5,7),true,(361439/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(317209/1000000)⟩, ⟨areaIndex (3,5,7),true,(90901/200000)⟩, ⟨areaIndex (3,5,6),true,(464377/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[719, 751, 36, 775, 27, 754, 10],⟨areaIndex (3,6,7),true,(58281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[720, 752, 37, 776, 20, 705],⟨areaIndex (4,5,6),false,(80417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[21, 732, 24, 766, 718, 22],⟨areaIndex (0,2,8),false,(663777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[22, 733, 25, 767, 48, 759, 21],⟨areaIndex (1,3,8),true,(26621/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[23, 734, 26, 768, 31, 30, 14],⟨areaIndex (3,7,8),true,(136329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 31, 746, 749, 782, 50, 29],⟨areaIndex (0,1,7),true,(93617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 32, 747, 750, 27, 59],⟨areaIndex (0,2,7),true,(205943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 33, 748, 751, 91, 25, 24],⟨areaIndex (1,5,7),true,(399601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[13, 34, 749, 752, 164, 12, 11],⟨areaIndex (1,6,7),true,(77043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[14, 35, 750, 753, 22, 21],⟨areaIndex (2,5,7),true,(4403/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[15, 36, 751, 754, 15],⟨areaIndex (3,4,7),false,(338381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 37, 752, 755, 641, 749],⟨areaIndex (3,5,7),false,(56879/100000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(56879/100000)⟩, ⟨areaIndex (3,4,7),false,(338381/1000000)⟩, ⟨areaIndex (2,5,7),true,(4403/20000)⟩,
   ⟨areaIndex (1,6,7),true,(77043/500000)⟩, ⟨areaIndex (1,5,7),true,(399601/1000000)⟩, ⟨areaIndex (0,2,7),true,(205943/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(93617/500000)⟩, ⟨areaIndex (3,7,8),true,(136329/500000)⟩, ⟨areaIndex (1,3,8),true,(26621/62500)⟩,
   ⟨areaIndex (0,2,8),false,(663777/1000000)⟩, ⟨areaIndex (4,5,6),false,(80417/200000)⟩, ⟨areaIndex (3,6,7),true,(58281/250000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 38, 753, 756, 18, 19],⟨areaIndex (4,5,7),false,(426799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[18, 39, 754, 757, 42, 24, 22],⟨areaIndex (5,6,7),true,(153921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 740, 9, 748, 140, 98, 163],⟨areaIndex (1,2,8),true,(237493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 741, 10, 749, 28, 5],⟨areaIndex (2,5,8),true,(161191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[4, 742, 11, 750, 18, 45, 16],⟨areaIndex (2,6,8),true,(53147/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[15, 54, 746, 747, 758, 7, 17],⟨areaIndex (2,7,8),true,(34859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[16, 55, 747, 748, 44, 28, 17],⟨areaIndex (3,7,8),true,(275659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[6, 745, 49, 749, 36, 11],⟨areaIndex (1,5,8),true,(93441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[7, 746, 50, 750, 23, 771, 11],⟨areaIndex (1,6,8),true,(135889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[8, 747, 51, 751, 27, 762],⟨areaIndex (2,4,8),false,(63313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[9, 748, 52, 752, 31, 8],⟨areaIndex (5,6,8),true,(136199/1000000)⟩⟩, .regular ⟨.polynomial 0,[798, 788, 26],⟨areaIndex (0,1,4),true,(207371/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(207371/500000)⟩, ⟨areaIndex (5,6,8),true,(136199/1000000)⟩, ⟨areaIndex (2,4,8),false,(63313/200000)⟩,
   ⟨areaIndex (1,6,8),true,(135889/1000000)⟩, ⟨areaIndex (1,5,8),true,(93441/500000)⟩, ⟨areaIndex (3,7,8),true,(275659/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(34859/250000)⟩, ⟨areaIndex (2,6,8),true,(53147/200000)⟩, ⟨areaIndex (2,5,8),true,(161191/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(237493/1000000)⟩, ⟨areaIndex (5,6,7),true,(153921/500000)⟩, ⟨areaIndex (4,5,7),false,(426799/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 2,[799, 786, 3],⟨areaIndex (0,1,8),true,(321889/1000000)⟩⟩, .regular ⟨.polynomial 103,[18, 52, 769],⟨areaIndex (0,2,3),true,(8814/15625)⟩⟩,
   .regular ⟨.polynomial 3,[796, 791, 27],⟨areaIndex (0,2,4),true,(606207/1000000)⟩⟩, .regular ⟨.polynomial 68,[797, 789, 10],⟨areaIndex (0,2,8),true,(90347/200000)⟩⟩,
   .regular ⟨.polynomial 106,[62, 8, 758],⟨areaIndex (1,4,5),true,(465089/1000000)⟩⟩, .regular ⟨.polynomial 5,[21, 777, 754],⟨areaIndex (1,5,9),true,(585601/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[774, 20, 40],⟨areaIndex (2,3,5),true,(153531/200000)⟩⟩, .regular ⟨.polynomial 71,[63, 15, 761],⟨areaIndex (2,4,5),true,(478963/1000000)⟩⟩,
   .regular ⟨.polynomial 130,[14, 771, 754],⟨areaIndex (2,8,9),true,(81359/250000)⟩⟩, .regular ⟨.polynomial 72,[767, 14, 759],⟨areaIndex (3,5,7),true,(461659/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[764, 763, 11],⟨areaIndex (4,5,6),true,(322199/1000000)⟩⟩, .regular ⟨.polynomial 126,[812, 63, 10, 9, 32],⟨areaIndex (0,1,3),true,(78683/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(78683/250000)⟩, ⟨areaIndex (4,5,6),true,(322199/1000000)⟩, ⟨areaIndex (3,5,7),true,(461659/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(81359/250000)⟩, ⟨areaIndex (2,4,5),true,(478963/1000000)⟩, ⟨areaIndex (2,3,5),true,(153531/200000)⟩,
   ⟨areaIndex (1,5,9),true,(585601/1000000)⟩, ⟨areaIndex (1,4,5),true,(465089/1000000)⟩, ⟨areaIndex (0,2,8),true,(90347/200000)⟩,
   ⟨areaIndex (0,2,4),true,(606207/1000000)⟩, ⟨areaIndex (0,2,3),true,(8814/15625)⟩, ⟨areaIndex (0,1,8),true,(321889/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 108,[12, 787, 811, 7, 755],⟨areaIndex (1,4,6),true,(11551/50000)⟩⟩, .regular ⟨.polynomial 11,[11, 778, 10, 781, 42],⟨areaIndex (0,2,7),true,(41511/200000)⟩⟩,
   .regular ⟨.polynomial 117,[164, 6, 122, 52, 668],⟨areaIndex (1,2,4),true,(36941/125000)⟩⟩, .regular ⟨.polynomial 12,[8, 780, 783, 7, 44],⟨areaIndex (2,5,7),true,(22109/100000)⟩⟩,
   .regular ⟨.polynomial 123,[686, 46, 124, 770, 11],⟨areaIndex (2,5,8),false,(235847/1000000)⟩⟩, .regular ⟨.polynomial 124,[12, 767, 33, 771, 28],⟨areaIndex (1,5,8),true,(2944/15625)⟩⟩,
   .regular ⟨.polynomial 79,[11, 768, 2, 776, 30],⟨areaIndex (2,5,8),true,(2526/15625)⟩⟩, .regular ⟨.polynomial 111,[8, 769, 773, 29, 30],⟨areaIndex (5,6,8),true,(68643/500000)⟩⟩,
   .regular ⟨.polynomial 19,[819, 0, 806, 795, 737],⟨areaIndex (0,5,6),true,(36053/250000)⟩⟩, .regular ⟨.polynomial 112,[789, 53, 786, 11, 34],⟨areaIndex (2,5,7),true,(113109/500000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 776, 810, 4, 696],⟨areaIndex (1,4,8),true,(9463/50000)⟩⟩, .regular ⟨.polynomial 81,[19, 777, 811, 4, 25],⟨areaIndex (0,5,8),true,(180203/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(180203/1000000)⟩, ⟨areaIndex (1,4,8),true,(9463/50000)⟩, ⟨areaIndex (2,5,7),true,(113109/500000)⟩,
   ⟨areaIndex (0,5,6),true,(36053/250000)⟩, ⟨areaIndex (5,6,8),true,(68643/500000)⟩, ⟨areaIndex (2,5,8),true,(2526/15625)⟩,
   ⟨areaIndex (1,5,8),true,(2944/15625)⟩, ⟨areaIndex (2,5,8),false,(235847/1000000)⟩, ⟨areaIndex (2,5,7),true,(22109/100000)⟩,
   ⟨areaIndex (1,2,4),true,(36941/125000)⟩, ⟨areaIndex (0,2,7),true,(41511/200000)⟩, ⟨areaIndex (1,4,6),true,(11551/50000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 131,[33, 778, 1, 5, 694],⟨areaIndex (2,4,8),true,(22799/100000)⟩⟩, .regular ⟨.polynomial 131,[695, 27, 2, 6, 779],⟨areaIndex (1,2,8),false,(228787/500000)⟩⟩,
   .regular ⟨.polynomial 83,[3, 776, 66, 780, 696],⟨areaIndex (4,7,8),true,(5599/31250)⟩⟩, .regular ⟨.polynomial 84,[4, 775, 66, 781, 697],⟨areaIndex (4,8,9),true,(254027/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[136, 814, 803, 24, 208, 4, 770],⟨areaIndex (2,5,6),true,(266233/1000000)⟩⟩, .regular ⟨.polynomial 35,[17, 779, 807, 5, 47, 787, 699],⟨areaIndex (0,3,7),true,(274547/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[68, 780, 795, 788, 798, 784, 13],⟨areaIndex (3,4,7),true,(116127/500000)⟩⟩, .regular ⟨.polynomial 90,[69, 781, 796, 789, 799, 785, 44],⟨areaIndex (2,5,8),true,(80939/500000)⟩⟩,
   .regular ⟨.polynomial 128,[70, 12, 794, 39, 25, 785, 62],⟨areaIndex (3,6,8),true,(5073/20000)⟩⟩, .regular ⟨.polynomial 132,[22, 24, 4, 5, 58, 781, 63],⟨areaIndex (6,8,9),true,(44297/125000)⟩⟩,
   .regular ⟨.polynomial 36,[833, 823, 21],⟨areaIndex (0,1,4),true,(20851/50000)⟩⟩, .regular ⟨.polynomial 38,[834, 14, 810],⟨areaIndex (0,1,5),true,(82553/250000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(82553/250000)⟩, ⟨areaIndex (0,1,4),true,(20851/50000)⟩, ⟨areaIndex (6,8,9),true,(44297/125000)⟩,
   ⟨areaIndex (3,6,8),true,(5073/20000)⟩, ⟨areaIndex (2,5,8),true,(80939/500000)⟩, ⟨areaIndex (3,4,7),true,(116127/500000)⟩,
   ⟨areaIndex (0,3,7),true,(274547/1000000)⟩, ⟨areaIndex (2,5,6),true,(266233/1000000)⟩, ⟨areaIndex (4,8,9),true,(254027/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5599/31250)⟩, ⟨areaIndex (1,2,8),false,(228787/500000)⟩, ⟨areaIndex (2,4,8),true,(22799/100000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 129,[0, 778, 18],⟨areaIndex (0,5,8),true,(184121/1000000)⟩⟩, .regular ⟨.polynomial 92,[23, 7, 805],⟨areaIndex (0,2,3),true,(287551/500000)⟩⟩,
   .regular ⟨.polynomial 118,[59, 712, 6],⟨areaIndex (0,2,5),false,(47041/62500)⟩⟩, .regular ⟨.polynomial 96,[828, 757, 61],⟨areaIndex (0,4,5),false,(59659/125000)⟩⟩,
   .regular ⟨.polynomial 133,[14, 710, 8],⟨areaIndex (1,2,5),false,(526773/1000000)⟩⟩, .regular ⟨.polynomial 121,[61, 23, 799],⟨areaIndex (1,3,5),true,(88419/125000)⟩⟩,
   .regular ⟨.polynomial 98,[19, 24, 796],⟨areaIndex (1,4,5),true,(117669/250000)⟩⟩, .regular ⟨.polynomial 114,[59, 713, 793],⟨areaIndex (1,7,8),true,(65381/250000)⟩⟩,
   .regular ⟨.polynomial 48,[714, 38, 792],⟨areaIndex (1,8,9),true,(111881/250000)⟩⟩, .regular ⟨.polynomial 99,[813, 810, 14],⟨areaIndex (2,3,4),true,(209127/500000)⟩⟩,
   .regular ⟨.polynomial 125,[814, 24, 36],⟨areaIndex (2,3,5),true,(780877/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 15, 801],⟨areaIndex (2,4,5),true,(120717/250000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(120717/250000)⟩, ⟨areaIndex (2,3,5),true,(780877/1000000)⟩, ⟨areaIndex (2,3,4),true,(209127/500000)⟩,
   ⟨areaIndex (1,8,9),true,(111881/250000)⟩, ⟨areaIndex (1,7,8),true,(65381/250000)⟩, ⟨areaIndex (1,4,5),true,(117669/250000)⟩,
   ⟨areaIndex (1,3,5),true,(88419/125000)⟩, ⟨areaIndex (1,2,5),false,(526773/1000000)⟩, ⟨areaIndex (0,4,5),false,(59659/125000)⟩,
   ⟨areaIndex (0,2,5),false,(47041/62500)⟩, ⟨areaIndex (0,2,3),true,(287551/500000)⟩, ⟨areaIndex (0,5,8),true,(184121/1000000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 100,[806, 15, 28],⟨areaIndex (3,5,6),true,(15123/31250)⟩⟩, .regular ⟨.polynomial 115,[803, 802, 29],⟨areaIndex (4,5,6),true,(161643/500000)⟩⟩,
   .regular ⟨.polynomial 53,[804, 23, 800],⟨areaIndex (4,5,7),true,(22823/62500)⟩⟩, .regular ⟨.polynomial 54,[805, 23, 799],⟨areaIndex (4,5,9),true,(440027/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5],⟨areaIndex (3,4,5),false,(219123/1000000)⟩⟩, .regular ⟨.polynomial 102,[7],⟨areaIndex (2,4,5),false,(290873/500000)⟩⟩,
   .regular ⟨.polynomial 102,[6],⟨areaIndex (2,3,4),false,(129283/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[798, 830, 34, 854, 43, 13],⟨areaIndex (1,3,6),true,(67093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[799, 831, 35, 855, 21, 13],⟨areaIndex (1,4,6),true,(46617/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[800, 832, 36, 856, 19, 207, 10],⟨areaIndex (2,3,6),true,(500361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[801, 833, 37, 857, 55, 43, 10],⟨areaIndex (2,4,6),true,(213147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[802, 834, 38, 858, 45, 232, 37],⟨areaIndex (2,6,7),true,(169891/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(169891/1000000)⟩, ⟨areaIndex (2,4,6),true,(213147/500000)⟩, ⟨areaIndex (2,3,6),true,(500361/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(46617/200000)⟩, ⟨areaIndex (1,3,6),true,(67093/250000)⟩, ⟨areaIndex (2,3,4),false,(129283/250000)⟩,
   ⟨areaIndex (2,4,5),false,(290873/500000)⟩, ⟨areaIndex (3,4,5),false,(219123/1000000)⟩, ⟨areaIndex (4,5,9),true,(440027/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(22823/62500)⟩, ⟨areaIndex (4,5,6),true,(161643/500000)⟩, ⟨areaIndex (3,5,6),true,(15123/31250)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[803, 835, 39, 859, 30, 838, 50],⟨areaIndex (3,6,7),true,(237469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[804, 836, 40, 860, 21, 789],⟨areaIndex (4,5,6),false,(100521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,5, true⟩,[804, 65, 848, 861, 23, 21, 30],⟨areaIndex (2,5,6),false,(108899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[23, 817, 26, 851, 51, 843, 21],⟨areaIndex (1,3,8),true,(437223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[24, 818, 27, 852, 34, 33, 54],⟨areaIndex (3,7,8),true,(71299/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 34, 830, 833, 866, 53, 30],⟨areaIndex (0,1,7),true,(95573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 35, 831, 834, 28, 63],⟨areaIndex (0,2,7),true,(53111/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 36, 832, 835, 175, 25, 24],⟨areaIndex (1,5,7),true,(406461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[13, 37, 833, 836, 248, 12, 11],⟨areaIndex (1,6,7),true,(31383/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[14, 38, 834, 837, 22, 21],⟨areaIndex (2,5,7),true,(227269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[15, 39, 835, 838, 15],⟨areaIndex (3,4,7),false,(82783/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 40, 836, 839, 725, 833],⟨areaIndex (3,5,7),false,(564049/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(564049/1000000)⟩, ⟨areaIndex (3,4,7),false,(82783/250000)⟩, ⟨areaIndex (2,5,7),true,(227269/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(31383/200000)⟩, ⟨areaIndex (1,5,7),true,(406461/1000000)⟩, ⟨areaIndex (0,2,7),true,(53111/250000)⟩,
   ⟨areaIndex (0,1,7),true,(95573/500000)⟩, ⟨areaIndex (3,7,8),true,(71299/250000)⟩, ⟨areaIndex (1,3,8),true,(437223/1000000)⟩,
   ⟨areaIndex (2,5,6),false,(108899/250000)⟩, ⟨areaIndex (4,5,6),false,(100521/250000)⟩, ⟨areaIndex (3,6,7),true,(237469/1000000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 41, 837, 840, 18, 19],⟨areaIndex (4,5,7),false,(411913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[18, 42, 838, 841, 44, 24, 23],⟨areaIndex (5,6,7),true,(78911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[20, 828, 42, 49, 28, 836],⟨areaIndex (3,4,8),true,(10331/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 825, 10, 833, 225, 183, 248],⟨areaIndex (1,2,8),true,(242633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 826, 11, 834, 29, 6],⟨areaIndex (2,5,8),true,(83111/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[5, 827, 12, 835, 19, 48, 17],⟨areaIndex (2,6,8),true,(273091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[16, 58, 831, 832, 843, 8, 18],⟨areaIndex (2,7,8),true,(1773/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[17, 59, 832, 833, 48, 69, 18],⟨areaIndex (3,7,8),true,(7163/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[7, 830, 53, 834, 37, 12],⟨areaIndex (1,5,8),true,(49509/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[8, 831, 54, 835, 24, 856, 12],⟨areaIndex (1,6,8),true,(69529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[9, 832, 55, 836, 28, 847],⟨areaIndex (2,4,8),false,(298061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,7, false⟩,[10, 833, 56, 837, 10],⟨areaIndex (4,7,8),false,(225913/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(225913/1000000)⟩, ⟨areaIndex (2,4,8),false,(298061/1000000)⟩, ⟨areaIndex (1,6,8),true,(69529/500000)⟩,
   ⟨areaIndex (1,5,8),true,(49509/250000)⟩, ⟨areaIndex (3,7,8),true,(7163/25000)⟩, ⟨areaIndex (2,7,8),true,(1773/12500)⟩,
   ⟨areaIndex (2,6,8),true,(273091/1000000)⟩, ⟨areaIndex (2,5,8),true,(83111/500000)⟩, ⟨areaIndex (1,2,8),true,(242633/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(10331/100000)⟩, ⟨areaIndex (5,6,7),true,(78911/250000)⟩, ⟨areaIndex (4,5,7),false,(411913/1000000)⟩] ++ state65

theorem steps66_checked : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[11, 834, 57, 838, 34, 10],⟨areaIndex (5,6,8),true,(72127/500000)⟩⟩, .regular ⟨.polynomial 0,[884, 874, 28],⟨areaIndex (0,1,4),true,(83817/200000)⟩⟩,
   .regular ⟨.polynomial 2,[885, 872, 4],⟨areaIndex (0,1,8),true,(162529/500000)⟩⟩, .regular ⟨.polynomial 2,[829, 873, 5],⟨areaIndex (0,1,6),false,(102449/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[21, 58, 856],⟨areaIndex (0,2,3),true,(579991/1000000)⟩⟩, .regular ⟨.polynomial 3,[883, 878, 30],⟨areaIndex (0,2,4),true,(306147/500000)⟩⟩,
   .regular ⟨.polynomial 68,[884, 876, 12],⟨areaIndex (0,2,8),true,(459091/1000000)⟩⟩, .regular ⟨.polynomial 119,[27, 10, 849],⟨areaIndex (1,3,5),true,(728259/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[69, 11, 846],⟨areaIndex (1,4,5),true,(60037/125000)⟩⟩, .regular ⟨.polynomial 5,[25, 865, 842],⟨areaIndex (1,5,9),true,(592461/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[862, 24, 84],⟨areaIndex (2,3,5),true,(97741/125000)⟩⟩, .regular ⟨.polynomial 134,[863, 16, 15],⟨areaIndex (2,3,8),true,(6517/12500)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(6517/12500)⟩, ⟨areaIndex (2,3,5),true,(97741/125000)⟩, ⟨areaIndex (1,5,9),true,(592461/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(60037/125000)⟩, ⟨areaIndex (1,3,5),true,(728259/1000000)⟩, ⟨areaIndex (0,2,8),true,(459091/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(306147/500000)⟩, ⟨areaIndex (0,2,3),true,(579991/1000000)⟩, ⟨areaIndex (0,1,6),false,(102449/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(162529/500000)⟩, ⟨areaIndex (0,1,4),true,(83817/200000)⟩, ⟨areaIndex (5,6,8),true,(72127/500000)⟩] ++ state66

theorem steps67_checked : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.polynomial 71,[71, 19, 850],⟨areaIndex (2,4,5),true,(121803/250000)⟩⟩, .regular ⟨.polynomial 130,[18, 860, 843],⟨areaIndex (2,8,9),true,(2049/6250)⟩⟩,
   .regular ⟨.polynomial 72,[856, 18, 848],⟨areaIndex (3,5,7),true,(11813/25000)⟩⟩, .regular ⟨.polynomial 107,[853, 852, 14],⟨areaIndex (4,5,6),true,(165127/500000)⟩⟩,
   .regular ⟨.polynomial 135,[901, 6, 64, 881, 59],⟨areaIndex (0,1,9),true,(81447/500000)⟩⟩, .regular ⟨.polynomial 136,[902, 19, 900, 25, 843],⟨areaIndex (1,2,6),true,(53059/500000)⟩⟩,
   .regular ⟨.polynomial 108,[16, 877, 901, 9, 845],⟨areaIndex (1,4,6),true,(236153/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 868, 13, 871, 48],⟨areaIndex (0,2,7),true,(107209/500000)⟩⟩,
   .regular ⟨.polynomial 117,[254, 7, 212, 58, 758],⟨areaIndex (1,2,4),true,(60681/200000)⟩⟩, .regular ⟨.polynomial 12,[10, 870, 873, 8, 50],⟨areaIndex (2,5,7),true,(228239/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[1, 55, 13, 871, 52],⟨areaIndex (1,4,7),true,(8351/31250)⟩⟩, .regular ⟨.polynomial 138,[61, 7, 48, 869, 53],⟨areaIndex (3,4,6),true,(305589/1000000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(305589/1000000)⟩, ⟨areaIndex (1,4,7),true,(8351/31250)⟩, ⟨areaIndex (2,5,7),true,(228239/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(60681/200000)⟩, ⟨areaIndex (0,2,7),true,(107209/500000)⟩, ⟨areaIndex (1,4,6),true,(236153/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(53059/500000)⟩, ⟨areaIndex (0,1,9),true,(81447/500000)⟩, ⟨areaIndex (4,5,6),true,(165127/500000)⟩,
   ⟨areaIndex (3,5,7),true,(11813/25000)⟩, ⟨areaIndex (2,8,9),true,(2049/6250)⟩, ⟨areaIndex (2,4,5),true,(121803/250000)⟩] ++ state67

theorem steps68_checked : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.polynomial 123,[778, 54, 216, 862, 15],⟨areaIndex (2,5,8),false,(110519/500000)⟩⟩, .regular ⟨.polynomial 124,[16, 859, 41, 863, 36],⟨areaIndex (1,5,8),true,(12513/62500)⟩⟩,
   .regular ⟨.polynomial 124,[780, 37, 17, 860, 864],⟨areaIndex (1,5,7),false,(33949/62500)⟩⟩, .regular ⟨.polynomial 79,[16, 861, 5, 869, 39],⟨areaIndex (2,5,8),true,(33311/200000)⟩⟩,
   .regular ⟨.polynomial 111,[12, 862, 866, 38, 39],⟨areaIndex (5,6,8),true,(36457/250000)⟩⟩, .regular ⟨.polynomial 19,[912, 0, 899, 888, 830],⟨areaIndex (0,5,6),true,(74781/500000)⟩⟩,
   .regular ⟨.polynomial 139,[12, 1, 889, 36, 831],⟨areaIndex (2,5,6),true,(137611/500000)⟩⟩, .regular ⟨.polynomial 112,[883, 64, 880, 16, 44],⟨areaIndex (2,5,7),true,(58817/250000)⟩⟩,
   .regular ⟨.polynomial 80,[29, 870, 904, 6, 790],⟨areaIndex (1,4,8),true,(194809/1000000)⟩⟩, .regular ⟨.polynomial 81,[26, 871, 905, 5, 34],⟨areaIndex (0,5,8),true,(195211/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[792, 35, 906, 6, 872],⟨areaIndex (0,2,8),false,(637111/1000000)⟩⟩, .regular ⟨.polynomial 131,[43, 873, 2, 7, 789],⟨areaIndex (2,4,8),true,(14879/62500)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14879/62500)⟩, ⟨areaIndex (0,2,8),false,(637111/1000000)⟩, ⟨areaIndex (0,5,8),true,(195211/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(194809/1000000)⟩, ⟨areaIndex (2,5,7),true,(58817/250000)⟩, ⟨areaIndex (2,5,6),true,(137611/500000)⟩,
   ⟨areaIndex (0,5,6),true,(74781/500000)⟩, ⟨areaIndex (5,6,8),true,(36457/250000)⟩, ⟨areaIndex (2,5,8),true,(33311/200000)⟩,
   ⟨areaIndex (1,5,7),false,(33949/62500)⟩, ⟨areaIndex (1,5,8),true,(12513/62500)⟩, ⟨areaIndex (2,5,8),false,(110519/500000)⟩] ++ state68

theorem steps69_checked : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step :=
  [.regular ⟨.polynomial 131,[790, 37, 3, 8, 874],⟨areaIndex (1,2,8),false,(195853/500000)⟩⟩, .regular ⟨.polynomial 83,[4, 871, 77, 875, 791],⟨areaIndex (4,7,8),true,(183657/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[792, 38, 5, 872, 876],⟨areaIndex (1,7,8),false,(366517/1000000)⟩⟩, .regular ⟨.polynomial 84,[6, 871, 78, 877, 793],⟨areaIndex (4,8,9),true,(51703/200000)⟩⟩,
   .regular ⟨.polynomial 140,[28, 872, 26, 882, 15],⟨areaIndex (3,8,9),true,(178647/500000)⟩⟩, .regular ⟨.polynomial 141,[42, 823, 13, 878, 879],⟨areaIndex (2,6,8),false,(19807/50000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 39, 58, 914, 19, 8, 854],⟨areaIndex (0,7,8),true,(358017/1000000)⟩⟩, .regular ⟨.polynomial 127,[81, 9, 889, 36, 32, 915, 73],⟨areaIndex (0,3,8),true,(338743/1000000)⟩⟩,
   .regular ⟨.polynomial 142,[16, 927, 10, 26, 37, 903, 845],⟨areaIndex (0,2,5),true,(531291/1000000)⟩⟩, .regular ⟨.polynomial 143,[879, 928, 2, 904, 11, 60, 846],⟨areaIndex (0,5,7),true,(97741/200000)⟩⟩,
   .regular ⟨.polynomial 89,[79, 897, 879, 84, 78, 898, 784],⟨areaIndex (4,7,9),true,(125447/1000000)⟩⟩, .regular ⟨.polynomial 144,[23, 19, 884, 36, 56, 16, 77],⟨areaIndex (3,6,8),true,(32671/125000)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(32671/125000)⟩, ⟨areaIndex (4,7,9),true,(125447/1000000)⟩, ⟨areaIndex (0,5,7),true,(97741/200000)⟩,
   ⟨areaIndex (0,2,5),true,(531291/1000000)⟩, ⟨areaIndex (0,3,8),true,(338743/1000000)⟩, ⟨areaIndex (0,7,8),true,(358017/1000000)⟩,
   ⟨areaIndex (2,6,8),false,(19807/50000)⟩, ⟨areaIndex (3,8,9),true,(178647/500000)⟩, ⟨areaIndex (4,8,9),true,(51703/200000)⟩,
   ⟨areaIndex (1,7,8),false,(366517/1000000)⟩, ⟨areaIndex (4,7,8),true,(183657/1000000)⟩, ⟨areaIndex (1,2,8),false,(195853/500000)⟩] ++ state69

theorem steps70_checked : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step :=
  [.regular ⟨.polynomial 33,[282, 81, 40, 897, 240, 101, 786],⟨areaIndex (1,4,7),true,(137429/500000)⟩⟩, .regular ⟨.polynomial 145,[38, 886, 18, 58, 75, 887, 50],⟨areaIndex (3,5,6),true,(495489/1000000)⟩⟩,
   .regular ⟨.polynomial 146,[935, 0, 284, 20, 45, 909, 71],⟨areaIndex (0,1,3),true,(166983/500000)⟩⟩, .regular ⟨.polynomial 147,[936, 884, 916, 5, 34, 19, 24],⟨areaIndex (0,2,9),true,(170149/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 886, 914, 18, 70, 894, 806],⟨areaIndex (0,3,7),true,(289903/1000000)⟩⟩, .regular ⟨.polynomial 148,[51, 887, 4, 19, 71, 891, 807],⟨areaIndex (0,4,7),true,(14931/31250)⟩⟩,
   .regular ⟨.polynomial 90,[92, 888, 903, 896, 906, 892, 29],⟨areaIndex (3,4,7),true,(50847/200000)⟩⟩, .regular ⟨.polynomial 90,[93, 889, 904, 897, 907, 893, 68],⟨areaIndex (2,5,8),true,(169707/1000000)⟩⟩,
   .regular ⟨.polynomial 149,[908, 888, 903, 898, 907, 890, 31],⟨areaIndex (3,7,9),true,(117387/1000000)⟩⟩, .regular ⟨.polynomial 150,[942, 9, 291, 927, 52, 59, 15],⟨areaIndex (0,1,3),true,(67261/200000)⟩⟩,
   .regular ⟨.polynomial 151,[943, 108, 923, 928, 6, 60, 16],⟨areaIndex (0,1,9),true,(41189/250000)⟩⟩, .regular ⟨.polynomial 152,[944, 889, 924, 16, 0, 64, 20],⟨areaIndex (0,2,9),true,(891/5000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(891/5000)⟩, ⟨areaIndex (0,1,9),true,(41189/250000)⟩, ⟨areaIndex (0,1,3),true,(67261/200000)⟩,
   ⟨areaIndex (3,7,9),true,(117387/1000000)⟩, ⟨areaIndex (2,5,8),true,(169707/1000000)⟩, ⟨areaIndex (3,4,7),true,(50847/200000)⟩,
   ⟨areaIndex (0,4,7),true,(14931/31250)⟩, ⟨areaIndex (0,3,7),true,(289903/1000000)⟩, ⟨areaIndex (0,2,9),true,(170149/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(166983/500000)⟩, ⟨areaIndex (3,5,6),true,(495489/1000000)⟩, ⟨areaIndex (1,4,7),true,(137429/500000)⟩] ++ state70

theorem steps71_checked : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step :=
  [.regular ⟨.polynomial 153,[945, 890, 68, 929, 57, 907, 25],⟨areaIndex (1,7,9),true,(48221/500000)⟩⟩, .regular ⟨.polynomial 36,[944, 934, 42],⟨areaIndex (0,1,4),true,(422153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[945, 32, 921],⟨areaIndex (0,1,5),true,(167781/500000)⟩⟩, .regular ⟨.polynomial 129,[0, 889, 37],⟨areaIndex (0,5,8),true,(201263/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[44, 11, 916],⟨areaIndex (0,2,3),true,(597321/1000000)⟩⟩, .regular ⟨.polynomial 94,[21, 1, 907],⟨areaIndex (0,3,5),true,(316503/500000)⟩⟩,
   .regular ⟨.polynomial 95,[13, 935, 9],⟨areaIndex (0,3,9),true,(50029/100000)⟩⟩, .regular ⟨.polynomial 97,[939, 3, 905],⟨areaIndex (0,4,5),true,(387263/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 937, 21],⟨areaIndex (0,4,9),true,(696239/1000000)⟩⟩, .regular ⟨.polynomial 133,[32, 823, 13],⟨areaIndex (1,2,5),false,(113269/250000)⟩⟩,
   .regular ⟨.polynomial 154,[932, 9, 13],⟨areaIndex (1,3,9),true,(306829/1000000)⟩⟩, .regular ⟨.polynomial 98,[38, 45, 909],⟨areaIndex (1,4,5),true,(488017/1000000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(488017/1000000)⟩, ⟨areaIndex (1,3,9),true,(306829/1000000)⟩, ⟨areaIndex (1,2,5),false,(113269/250000)⟩,
   ⟨areaIndex (0,4,9),true,(696239/1000000)⟩, ⟨areaIndex (0,4,5),true,(387263/1000000)⟩, ⟨areaIndex (0,3,9),true,(50029/100000)⟩,
   ⟨areaIndex (0,3,5),true,(316503/500000)⟩, ⟨areaIndex (0,2,3),true,(597321/1000000)⟩, ⟨areaIndex (0,5,8),true,(201263/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(167781/500000)⟩, ⟨areaIndex (0,1,4),true,(422153/1000000)⟩, ⟨areaIndex (1,7,9),true,(48221/500000)⟩] ++ state71

theorem steps72_checked : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step :=
  [.regular ⟨.polynomial 46,[23, 11, 25],⟨areaIndex (1,4,9),true,(496747/1000000)⟩⟩, .regular ⟨.polynomial 99,[925, 922, 18],⟨areaIndex (2,3,4),true,(88047/200000)⟩⟩,
   .regular ⟨.polynomial 125,[926, 42, 59],⟨areaIndex (2,3,5),true,(200197/250000)⟩⟩, .regular ⟨.polynomial 49,[39, 19, 913],⟨areaIndex (2,4,5),true,(500771/1000000)⟩⟩,
   .regular ⟨.polynomial 155,[925, 923, 29],⟨areaIndex (2,4,9),true,(311447/1000000)⟩⟩, .regular ⟨.polynomial 50,[45, 924, 910],⟨areaIndex (2,5,9),true,(105317/250000)⟩⟩,
   .regular ⟨.polynomial 52,[920, 37, 910],⟨areaIndex (3,5,9),true,(271647/500000)⟩⟩, .regular ⟨.polynomial 115,[917, 916, 50],⟨areaIndex (4,5,6),true,(82957/250000)⟩⟩,
   .regular ⟨.polynomial 53,[918, 42, 914],⟨areaIndex (4,5,7),true,(369657/1000000)⟩⟩, .regular ⟨.polynomial 54,[919, 41, 913],⟨areaIndex (4,5,9),true,(88903/200000)⟩⟩,
   .regular ⟨.polynomial 102,[6],⟨areaIndex (2,3,4),false,(499229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,9, false⟩,[910, 942, 53, 966, 23, 948, 5],⟨areaIndex (2,6,9),true,(40313/200000)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(40313/200000)⟩, ⟨areaIndex (2,3,4),false,(499229/1000000)⟩, ⟨areaIndex (4,5,9),true,(88903/200000)⟩,
   ⟨areaIndex (4,5,7),true,(369657/1000000)⟩, ⟨areaIndex (4,5,6),true,(82957/250000)⟩, ⟨areaIndex (3,5,9),true,(271647/500000)⟩,
   ⟨areaIndex (2,5,9),true,(105317/250000)⟩, ⟨areaIndex (2,4,9),true,(311447/1000000)⟩, ⟨areaIndex (2,4,5),true,(500771/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(200197/250000)⟩, ⟨areaIndex (2,3,4),true,(88047/200000)⟩, ⟨areaIndex (1,4,9),true,(496747/1000000)⟩] ++ state72

theorem steps73_checked : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 29, 933, 936, 969, 26, 22],⟨areaIndex (0,1,7),true,(199641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 30, 934, 937, 40, 19, 17],⟨areaIndex (0,5,7),true,(126597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 31, 935, 938, 11, 10],⟨areaIndex (2,5,7),true,(242463/1000000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(242463/1000000)⟩, ⟨areaIndex (0,5,7),true,(126597/250000)⟩, ⟨areaIndex (0,1,7),true,(199641/1000000)⟩] ++ state73

theorem steps74_checked : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(422153/1000000)⟩, ⟨areaIndex (0,1,5),true,(167781/500000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),false,(102449/1000000)⟩, ⟨areaIndex (0,1,7),true,(199641/1000000)⟩, ⟨areaIndex (0,1,8),true,(162529/500000)⟩,
   ⟨areaIndex (0,2,3),true,(597321/1000000)⟩, ⟨areaIndex (0,2,4),true,(306147/500000)⟩, ⟨areaIndex (0,2,9),true,(891/5000)⟩,
   ⟨areaIndex (0,3,9),true,(50029/100000)⟩, ⟨areaIndex (0,4,9),true,(696239/1000000)⟩, ⟨areaIndex (0,5,6),true,(74781/500000)⟩,
   ⟨areaIndex (0,5,6),false,(168187/1000000)⟩, ⟨areaIndex (0,5,7),true,(126597/250000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (1,2,5),false,(113269/250000)⟩, ⟨areaIndex (1,2,6),true,(53059/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(306829/1000000)⟩, ⟨areaIndex (1,4,5),true,(488017/1000000)⟩, ⟨areaIndex (1,4,9),true,(496747/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(88047/200000)⟩, ⟨areaIndex (2,3,5),true,(200197/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(311447/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(242463/1000000)⟩, ⟨areaIndex (2,5,9),true,(105317/250000)⟩, ⟨areaIndex (2,6,9),true,(40313/200000)⟩,
   ⟨areaIndex (2,8,9),true,(2049/6250)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(50847/200000)⟩,
   ⟨areaIndex (3,5,9),true,(271647/500000)⟩, ⟨areaIndex (3,7,9),true,(117387/1000000)⟩, ⟨areaIndex (4,5,6),true,(82957/250000)⟩,
   ⟨areaIndex (4,5,7),true,(369657/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(88903/200000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hb66 := replayFast_sound hs hx hr hb65 steps65_checked
  have hb67 := replayFast_sound hs hx hr hb66 steps66_checked
  have hb68 := replayFast_sound hs hx hr hb67 steps67_checked
  have hb69 := replayFast_sound hs hx hr hb68 steps68_checked
  have hb70 := replayFast_sound hs hx hr hb69 steps69_checked
  have hb71 := replayFast_sound hs hx hr hb70 steps70_checked
  have hb72 := replayFast_sound hs hx hr hb71 steps71_checked
  have hb73 := replayFast_sound hs hx hr hb72 steps72_checked
  have hb74 := replayFast_sound hs hx hr hb73 steps73_checked
  have hb75 := replayFast_sound hs hx hr hb74 steps74_checked
  have hsub : exported.all (state74.contains) = true := by decide +kernel
  intro e he
  exact hb75 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllppStage0
