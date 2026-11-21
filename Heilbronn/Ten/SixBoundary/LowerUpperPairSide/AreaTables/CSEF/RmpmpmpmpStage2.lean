module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(9443/15625)), ((21139/200000),(285177/1000000)), ((17631/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(285177/1000000)), ((648771/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((94523/250000),(880649/1000000)), ((151979/1000000),(128603/200000)), ((150171/500000),(390431/500000)), ((26923/62500),(433737/500000)), ((666071/1000000),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(818192397/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(142168608477/250000000000)⟩,
   ⟨areaIndex (2,5,9),false,(16429951703/20000000000)⟩, ⟨areaIndex (2,4,9),false,(9482578901/12500000000)⟩, ⟨areaIndex (2,3,9),false,(17607467553/40000000000)⟩,
   ⟨areaIndex (2,3,8),false,(314954509251/500000000000)⟩, ⟨areaIndex (2,3,5),false,(38360317/40000000)⟩, ⟨areaIndex (2,3,4),false,(5394641/6250000)⟩,
   ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(285177/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(63659109033/100000000000)⟩,
   ⟨areaIndex (1,3,4),true,(714823/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(27713109053/200000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(38667468913/125000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(744589787/3125000000)⟩, ⟨areaIndex (0,2,3),true,(6683338469/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (818192397/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (142168608477/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (16429951703/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (9482578901/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (17607467553/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (314954509251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (38360317/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (5394641/6250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95719627307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (285177/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (63659109033/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (714823/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (27713109053/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (38667468913/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (744589787/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6683338469/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 4 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 2 4 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 9 0 3 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 9 2 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 8 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 4 8 1 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,4,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 9 0 1 3 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 7 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 1 2 3 4

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,3,5,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 0 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 51, 23],⟨areaIndex (0,4,9),true,(64913/200000)⟩⟩, .regular ⟨.polynomial 1,[19, 52, 22],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 41, 32],⟨areaIndex (2,4,8),false,(491143/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 39, 42, 40, 11],⟨areaIndex (2,5,8),true,(5447/50000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 38, 44, 40, 10],⟨areaIndex (2,4,7),true,(3631/31250)⟩⟩, .regular ⟨.polynomial 5,[46, 39, 45, 1, 11],⟨areaIndex (2,5,7),true,(59273/500000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 35, 45, 37, 13],⟨areaIndex (3,4,8),true,(23589/250000)⟩⟩, .regular ⟨.polynomial 7,[46, 29, 39, 0, 4],⟨areaIndex (3,8,9),true,(106429/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 72, 59, 56, 7, 54, 20],⟨areaIndex (0,4,7),true,(159941/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 73, 60, 56, 61, 55, 21],⟨areaIndex (0,5,7),true,(71793/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 51, 42, 41, 45, 39, 10],⟨areaIndex (2,4,8),true,(35577/250000)⟩⟩, .regular ⟨.polynomial 11,[68, 33, 40, 10, 66, 36, 12],⟨areaIndex (0,5,8),true,(93343/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(93343/1000000)⟩, ⟨areaIndex (2,4,8),true,(35577/250000)⟩, ⟨areaIndex (0,5,7),true,(71793/500000)⟩,
   ⟨areaIndex (0,4,7),true,(159941/1000000)⟩, ⟨areaIndex (3,8,9),true,(106429/1000000)⟩, ⟨areaIndex (3,4,8),true,(23589/250000)⟩,
   ⟨areaIndex (2,5,7),true,(59273/500000)⟩, ⟨areaIndex (2,4,7),true,(3631/31250)⟩, ⟨areaIndex (2,5,8),true,(5447/50000)⟩,
   ⟨areaIndex (2,4,8),false,(491143/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,4,9),true,(64913/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 34, 41, 47, 51, 37, 13],⟨areaIndex (2,5,8),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 13,[44, 47, 50, 41, 54, 37, 21],⟨areaIndex (5,7,8),true,(12023/125000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 46, 51, 6, 55, 36, 22],⟨areaIndex (5,8,9),true,(117869/1000000)⟩⟩, .regular ⟨.polynomial 15,[70, 3, 44],⟨areaIndex (0,3,5),true,(279343/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 67, 39],⟨areaIndex (0,4,9),true,(345941/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 68, 38],⟨areaIndex (0,5,9),true,(164793/500000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 58, 13],⟨areaIndex (3,4,7),false,(653951/1000000)⟩⟩, .regular ⟨.polynomial 19,[27, 8, 12],⟨areaIndex (2,3,8),false,(626479/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 53, 41],⟨areaIndex (2,5,9),true,(152273/500000)⟩⟩, .regular ⟨.polynomial 21,[50, 49, 7],⟨areaIndex (3,5,7),true,(35273/125000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 14, 7],⟨areaIndex (3,5,9),true,(158649/500000)⟩⟩, .regular ⟨.polynomial 23,[73],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(158649/500000)⟩, ⟨areaIndex (3,5,7),true,(35273/125000)⟩,
   ⟨areaIndex (2,5,9),true,(152273/500000)⟩, ⟨areaIndex (2,3,8),false,(626479/1000000)⟩, ⟨areaIndex (3,4,7),false,(653951/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(164793/500000)⟩, ⟨areaIndex (0,4,9),true,(345941/1000000)⟩, ⟨areaIndex (0,3,5),true,(279343/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(117869/1000000)⟩, ⟨areaIndex (5,7,8),true,(12023/125000)⟩, ⟨areaIndex (2,5,8),true,(6711/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[67],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 53, 77, 82, 91, 76, 75],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[45, 48, 78, 17, 89, 36],⟨areaIndex (1,5,7),false,(149017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[45, 68, 74, 1, 72, 65, 59],⟨areaIndex (4,5,7),true,(48201/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[41, 56, 72, 75, 92, 87, 12],⟨areaIndex (0,4,7),true,(82169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[42, 57, 73, 76, 92, 14, 12],⟨areaIndex (0,5,7),true,(74437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[39, 24, 20, 70, 96, 95, 94],⟨areaIndex (0,1,8),true,(22001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[40, 25, 21, 71, 8, 79, 76],⟨areaIndex (1,5,8),true,(21217/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[8, 62, 20, 72, 49, 47, 77],⟨areaIndex (1,4,8),false,(114911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, false⟩,[9, 63, 21, 73, 49, 47],⟨areaIndex (1,5,8),false,(132723/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[10, 64, 22, 74, 43, 72],⟨areaIndex (2,4,8),false,(238309/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(238309/500000)⟩, ⟨areaIndex (1,5,8),false,(132723/200000)⟩, ⟨areaIndex (1,4,8),false,(114911/200000)⟩,
   ⟨areaIndex (1,5,8),true,(21217/100000)⟩, ⟨areaIndex (0,1,8),true,(22001/200000)⟩, ⟨areaIndex (0,5,7),true,(74437/500000)⟩,
   ⟨areaIndex (0,4,7),true,(82169/500000)⟩, ⟨areaIndex (4,5,7),true,(48201/500000)⟩, ⟨areaIndex (1,5,7),false,(149017/200000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[11, 65, 23, 75, 11],⟨areaIndex (2,5,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[12, 66, 24, 76, 79, 68],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[13, 67, 25, 77, 76, 15],⟨areaIndex (3,8,9),true,(107139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[19, 67, 73, 79, 104, 103, 7],⟨areaIndex (0,1,7),true,(5357/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[20, 68, 74, 80, 16, 87, 7],⟨areaIndex (1,5,7),true,(57019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[21, 69, 75, 81, 83, 30],⟨areaIndex (2,4,7),true,(31037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[22, 70, 76, 82, 83, 29],⟨areaIndex (2,5,7),true,(127929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[46, 64, 76, 0, 32, 69, 65],⟨areaIndex (4,7,8),true,(49291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 0, 72, 6, 108, 107, 4],⟨areaIndex (0,1,8),true,(57899/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[46, 67, 6, 7, 29, 99, 27],⟨areaIndex (0,5,8),true,(151981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[47, 68, 7, 8, 87, 83, 25],⟨areaIndex (2,5,8),true,(213117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[48, 69, 8, 9, 25, 18, 68],⟨areaIndex (5,7,8),true,(29719/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(29719/250000)⟩, ⟨areaIndex (2,5,8),true,(213117/1000000)⟩, ⟨areaIndex (0,5,8),true,(151981/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(57899/500000)⟩, ⟨areaIndex (4,7,8),true,(49291/500000)⟩, ⟨areaIndex (2,5,7),true,(127929/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(31037/250000)⟩, ⟨areaIndex (1,5,7),true,(57019/200000)⟩, ⟨areaIndex (0,1,7),true,(5357/50000)⟩,
   ⟨areaIndex (3,8,9),true,(107139/1000000)⟩, ⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (2,5,8),false,(107/200)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 26 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [24, 59] ⟨areaIndex (1,2,4),true,(250299/1000000)⟩, .regular ⟨.polynomial 27,[83, 5],⟨areaIndex (2,3,4),true,(10913/15625)⟩⟩,
   .regular ⟨.polynomial 28,[84, 2],⟨areaIndex (2,3,5),true,(359363/500000)⟩⟩, .regular ⟨.polynomial 29,[106, 5, 80],⟨areaIndex (0,3,5),true,(337981/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 103, 75],⟨areaIndex (0,4,9),true,(175169/500000)⟩⟩, .regular ⟨.polynomial 1,[22, 104, 74],⟨areaIndex (0,5,9),true,(167437/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 100, 94],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 31,[14, 98, 76],⟨areaIndex (1,5,9),true,(94219/200000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 9, 85],⟨areaIndex (2,3,8),false,(600883/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 90, 80],⟨areaIndex (2,4,9),true,(77537/250000)⟩⟩,
   .regular ⟨.polynomial 34,[87, 86, 10],⟨areaIndex (3,5,7),true,(76219/250000)⟩⟩, .regular ⟨.polynomial 4,[9, 93, 99, 48, 2],⟨areaIndex (2,4,7),true,(130123/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(130123/1000000)⟩, ⟨areaIndex (3,5,7),true,(76219/250000)⟩, ⟨areaIndex (2,4,9),true,(77537/250000)⟩,
   ⟨areaIndex (2,3,8),false,(600883/1000000)⟩, ⟨areaIndex (1,5,9),true,(94219/200000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩,
   ⟨areaIndex (0,5,9),true,(167437/500000)⟩, ⟨areaIndex (0,4,9),true,(175169/500000)⟩, ⟨areaIndex (0,3,5),true,(337981/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(359363/500000)⟩, ⟨areaIndex (2,3,4),true,(10913/15625)⟩, ⟨areaIndex (1,2,4),true,(250299/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[9, 94, 100, 13, 3],⟨areaIndex (2,5,7),true,(144223/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 90, 100, 92, 36],⟨areaIndex (3,4,8),true,(100221/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[122, 88, 116, 51, 36],⟨areaIndex (0,4,8),true,(23133/200000)⟩⟩, .regular ⟨.polynomial 36,[14, 94, 107, 13, 77],⟨areaIndex (2,4,5),true,(54287/500000)⟩⟩,
   .regular ⟨.polynomial 37,[126, 13, 12, 40, 77],⟨areaIndex (0,2,5),true,(162737/1000000)⟩⟩, .regular ⟨.polynomial 7,[104, 87, 97, 3, 29],⟨areaIndex (3,8,9),true,(56553/500000)⟩⟩,
   .regular ⟨.polynomial 9,[87, 130, 117, 113, 12, 112, 78],⟨areaIndex (0,5,7),true,(18871/125000)⟩⟩, .regular ⟨.polynomial 10,[89, 16, 99, 98, 9, 96, 67],⟨areaIndex (2,4,8),true,(148659/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 94, 115, 0, 44, 6, 43],⟨areaIndex (1,4,8),true,(166027/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 120, 90],⟨areaIndex (0,5,9),true,(42121/125000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 110, 10],⟨areaIndex (3,4,7),false,(32001/50000)⟩⟩, .regular ⟨.polynomial 20,[10, 104, 92],⟨areaIndex (2,5,9),true,(330223/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(330223/1000000)⟩, ⟨areaIndex (3,4,7),false,(32001/50000)⟩, ⟨areaIndex (0,5,9),true,(42121/125000)⟩,
   ⟨areaIndex (1,4,8),true,(166027/1000000)⟩, ⟨areaIndex (2,4,8),true,(148659/1000000)⟩, ⟨areaIndex (0,5,7),true,(18871/125000)⟩,
   ⟨areaIndex (3,8,9),true,(56553/500000)⟩, ⟨areaIndex (0,2,5),true,(162737/1000000)⟩, ⟨areaIndex (2,4,5),true,(54287/500000)⟩,
   ⟨areaIndex (0,4,8),true,(23133/200000)⟩, ⟨areaIndex (3,4,8),true,(100221/1000000)⟩, ⟨areaIndex (2,5,7),true,(144223/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[17],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 25,[23],⟨areaIndex (2,4,5),false,(4712/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[93, 101, 125, 130, 139, 19, 123],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[92, 115, 121, 0, 119, 11, 106],⟨areaIndex (4,5,7),true,(24197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[85, 97, 119, 35, 7, 102, 98],⟨areaIndex (4,7,8),true,(20019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[85, 15, 9, 116, 4, 124, 121],⟨areaIndex (1,5,8),true,(43961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[53, 107, 31, 117, 86, 14],⟨areaIndex (2,4,8),false,(475733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[22, 107, 113, 119, 144, 143, 34],⟨areaIndex (0,1,7),true,(108639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 108, 114, 120, 7, 127, 2],⟨areaIndex (1,5,7),true,(148437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[24, 109, 115, 121, 31, 13],⟨areaIndex (2,4,7),true,(65553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[84, 102, 115, 116, 142, 19, 29],⟨areaIndex (0,4,7),true,(174093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[85, 103, 116, 117, 18, 37, 13],⟨areaIndex (0,5,7),true,(22999/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(22999/125000)⟩, ⟨areaIndex (0,4,7),true,(174093/1000000)⟩, ⟨areaIndex (2,4,7),true,(65553/500000)⟩,
   ⟨areaIndex (1,5,7),true,(148437/500000)⟩, ⟨areaIndex (0,1,7),true,(108639/1000000)⟩, ⟨areaIndex (2,4,8),false,(475733/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(43961/200000)⟩, ⟨areaIndex (4,7,8),true,(20019/200000)⟩, ⟨areaIndex (4,5,7),true,(24197/250000)⟩,
   ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,4,5),false,(4712/15625)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 7, 112, 22, 148, 147, 4],⟨areaIndex (0,1,8),true,(14551/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[86, 107, 19, 23, 33, 139, 15],⟨areaIndex (0,5,8),true,(8053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[87, 108, 20, 24, 133, 130, 30],⟨areaIndex (1,5,8),true,(45921/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[88, 109, 21, 25, 36, 23, 15],⟨areaIndex (2,5,8),true,(111173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[89, 110, 22, 26, 29, 12, 109],⟨areaIndex (5,7,8),true,(122009/1000000)⟩⟩, .support 26 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [16, 100] ⟨areaIndex (1,2,4),true,(270013/1000000)⟩,
   .regular ⟨.polynomial 27,[124, 13],⟨areaIndex (2,3,4),true,(139989/200000)⟩⟩, .regular ⟨.polynomial 28,[125, 2],⟨areaIndex (2,3,5),true,(721859/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[147, 6, 121],⟨areaIndex (0,3,5),true,(17353/50000)⟩⟩, .regular ⟨.polynomial 0,[10, 144, 116],⟨areaIndex (0,4,9),true,(360093/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 145, 115],⟨areaIndex (0,5,9),true,(46249/125000)⟩⟩, .regular ⟨.polynomial 30,[20, 141, 135],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,5,9),true,(46249/125000)⟩, ⟨areaIndex (0,4,9),true,(360093/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(17353/50000)⟩, ⟨areaIndex (2,3,5),true,(721859/1000000)⟩, ⟨areaIndex (2,3,4),true,(139989/200000)⟩,
   ⟨areaIndex (1,2,4),true,(270013/1000000)⟩, ⟨areaIndex (5,7,8),true,(122009/1000000)⟩, ⟨areaIndex (2,5,8),true,(111173/500000)⟩,
   ⟨areaIndex (1,5,8),true,(45921/200000)⟩, ⟨areaIndex (0,5,8),true,(8053/50000)⟩, ⟨areaIndex (0,1,8),true,(14551/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[15, 139, 117],⟨areaIndex (1,5,9),true,(241437/500000)⟩⟩, .regular ⟨.polynomial 32,[72, 9, 126],⟨areaIndex (2,3,8),false,(295827/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 131, 121],⟨areaIndex (2,4,9),true,(158553/500000)⟩⟩, .regular ⟨.polynomial 34,[128, 127, 10],⟨areaIndex (3,5,7),true,(308009/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 134, 140, 32, 2],⟨areaIndex (2,4,7),true,(133389/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 135, 141, 13, 3],⟨areaIndex (2,5,7),true,(2319/15625)⟩⟩,
   .regular ⟨.polynomial 6,[11, 131, 141, 133, 77],⟨areaIndex (3,4,8),true,(12547/125000)⟩⟩, .regular ⟨.polynomial 35,[163, 129, 157, 35, 29],⟨areaIndex (0,4,8),true,(119323/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 135, 148, 13, 118],⟨areaIndex (2,4,5),true,(110803/1000000)⟩⟩, .regular ⟨.polynomial 37,[167, 13, 12, 32, 118],⟨areaIndex (0,2,5),true,(43323/250000)⟩⟩,
   .regular ⟨.polynomial 7,[145, 128, 138, 3, 27],⟨areaIndex (3,8,9),true,(113407/1000000)⟩⟩, .regular ⟨.polynomial 10,[129, 15, 139, 138, 8, 136, 107],⟨areaIndex (2,4,8),true,(74903/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(74903/500000)⟩, ⟨areaIndex (3,8,9),true,(113407/1000000)⟩, ⟨areaIndex (0,2,5),true,(43323/250000)⟩,
   ⟨areaIndex (2,4,5),true,(110803/1000000)⟩, ⟨areaIndex (0,4,8),true,(119323/1000000)⟩, ⟨areaIndex (3,4,8),true,(12547/125000)⟩,
   ⟨areaIndex (2,5,7),true,(2319/15625)⟩, ⟨areaIndex (2,4,7),true,(133389/1000000)⟩, ⟨areaIndex (3,5,7),true,(308009/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(158553/500000)⟩, ⟨areaIndex (2,3,8),false,(295827/500000)⟩, ⟨areaIndex (1,5,9),true,(241437/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[12, 134, 155, 0, 35, 5, 83],⟨areaIndex (1,4,8),true,(84789/500000)⟩⟩, .regular ⟨.polynomial 18,[117, 149, 8],⟨areaIndex (3,4,7),false,(318377/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 143, 131],⟨areaIndex (2,5,9),true,(20901/62500)⟩⟩, .regular ⟨.polynomial 39,[8, 4, 133],⟨areaIndex (3,4,9),true,(306783/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 25,[22],⟨areaIndex (2,4,5),false,(60011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[133, 141, 165, 170, 179, 18, 163],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[132, 155, 161, 0, 159, 10, 146],⟨areaIndex (4,5,7),true,(48543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[125, 137, 159, 35, 7, 142, 138],⟨areaIndex (4,7,8),true,(2511/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[92, 146, 29, 156, 125, 12],⟨areaIndex (2,4,8),false,(475047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 146, 152, 158, 183, 182, 33],⟨areaIndex (0,1,7),true,(108979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[21, 147, 153, 159, 6, 166, 32],⟨areaIndex (1,5,7),true,(76301/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(76301/250000)⟩, ⟨areaIndex (0,1,7),true,(108979/1000000)⟩, ⟨areaIndex (2,4,8),false,(475047/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2511/25000)⟩, ⟨areaIndex (4,5,7),true,(48543/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(60011/200000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (3,4,9),true,(306783/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(20901/62500)⟩, ⟨areaIndex (3,4,7),false,(318377/500000)⟩, ⟨areaIndex (1,4,8),true,(84789/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[22, 148, 154, 160, 29, 12],⟨areaIndex (2,4,7),true,(133569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[123, 141, 154, 155, 181, 17, 27],⟨areaIndex (0,4,7),true,(3563/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[124, 142, 155, 156, 16, 36, 27],⟨areaIndex (0,5,7),true,(49307/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 6, 151, 20, 187, 186, 4],⟨areaIndex (0,1,8),true,(116553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[125, 146, 17, 21, 31, 178, 29],⟨areaIndex (0,5,8),true,(167107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[126, 147, 18, 22, 172, 169, 28],⟨areaIndex (1,5,8),true,(231391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[127, 148, 19, 23, 34, 21, 15],⟨areaIndex (2,5,8),true,(22503/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[128, 149, 20, 24, 27, 11, 148],⟨areaIndex (5,7,8),true,(1531/12500)⟩⟩,
   .support 26 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [15, 139] ⟨areaIndex (1,2,4),true,(272343/1000000)⟩, .regular ⟨.polynomial 27,[163, 12],⟨areaIndex (2,3,4),true,(70029/100000)⟩⟩,
   .regular ⟨.polynomial 28,[164, 2],⟨areaIndex (2,3,5),true,(72233/100000)⟩⟩, .regular ⟨.polynomial 29,[186, 6, 160],⟨areaIndex (0,3,5),true,(353107/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(353107/1000000)⟩, ⟨areaIndex (2,3,5),true,(72233/100000)⟩, ⟨areaIndex (2,3,4),true,(70029/100000)⟩,
   ⟨areaIndex (1,2,4),true,(272343/1000000)⟩, ⟨areaIndex (5,7,8),true,(1531/12500)⟩, ⟨areaIndex (2,5,8),true,(22503/100000)⟩,
   ⟨areaIndex (1,5,8),true,(231391/1000000)⟩, ⟨areaIndex (0,5,8),true,(167107/1000000)⟩, ⟨areaIndex (0,1,8),true,(116553/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(49307/250000)⟩, ⟨areaIndex (0,4,7),true,(3563/20000)⟩, ⟨areaIndex (2,4,7),true,(133569/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[10, 183, 155],⟨areaIndex (0,4,9),true,(7283/20000)⟩⟩, .regular ⟨.polynomial 1,[10, 184, 154],⟨areaIndex (0,5,9),true,(95807/250000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 180, 174],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 178, 156],⟨areaIndex (1,5,9),true,(122801/250000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 9, 165],⟨areaIndex (2,3,8),false,(58897/100000)⟩⟩, .regular ⟨.polynomial 33,[16, 170, 160],⟨areaIndex (2,4,9),true,(319569/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[167, 166, 10],⟨areaIndex (3,5,7),true,(964/3125)⟩⟩, .regular ⟨.polynomial 4,[9, 173, 179, 31, 2],⟨areaIndex (2,4,7),true,(16779/125000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 174, 180, 13, 3],⟨areaIndex (2,5,7),true,(14959/100000)⟩⟩, .regular ⟨.polynomial 6,[11, 170, 180, 172, 116],⟨areaIndex (3,4,8),true,(25103/250000)⟩⟩,
   .regular ⟨.polynomial 35,[202, 168, 196, 34, 28],⟨areaIndex (0,4,8),true,(120281/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 174, 187, 13, 157],⟨areaIndex (2,4,5),true,(55543/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(55543/500000)⟩, ⟨areaIndex (0,4,8),true,(120281/1000000)⟩, ⟨areaIndex (3,4,8),true,(25103/250000)⟩,
   ⟨areaIndex (2,5,7),true,(14959/100000)⟩, ⟨areaIndex (2,4,7),true,(16779/125000)⟩, ⟨areaIndex (3,5,7),true,(964/3125)⟩,
   ⟨areaIndex (2,4,9),true,(319569/1000000)⟩, ⟨areaIndex (2,3,8),false,(58897/100000)⟩, ⟨areaIndex (1,5,9),true,(122801/250000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,5,9),true,(95807/250000)⟩, ⟨areaIndex (0,4,9),true,(7283/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[206, 13, 12, 31, 157],⟨areaIndex (0,2,5),true,(176101/1000000)⟩⟩, .regular ⟨.polynomial 7,[184, 167, 177, 3, 27],⟨areaIndex (3,8,9),true,(14199/125000)⟩⟩,
   .regular ⟨.polynomial 10,[168, 15, 178, 177, 8, 175, 146],⟨areaIndex (2,4,8),true,(7507/50000)⟩⟩, .regular ⟨.polynomial 38,[12, 173, 194, 0, 34, 5, 122],⟨areaIndex (1,4,8),true,(5317/31250)⟩⟩,
   .regular ⟨.polynomial 40,[212, 171, 194, 15, 29, 36, 158],⟨areaIndex (0,3,7),true,(93061/1000000)⟩⟩, .regular ⟨.polynomial 18,[157, 189, 9],⟨areaIndex (3,4,7),false,(635911/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 183, 171],⟨areaIndex (2,5,9),true,(33559/100000)⟩⟩, .regular ⟨.polynomial 39,[9, 5, 173],⟨areaIndex (3,4,9),true,(76751/250000)⟩⟩,
   .regular ⟨.polynomial 23,[17],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 25,[23],⟨areaIndex (2,4,5),false,(29971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[173, 181, 205, 5, 219, 19, 203],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[172, 195, 201, 0, 199, 11, 186],⟨areaIndex (4,5,7),true,(24281/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(24281/250000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,4,5),false,(29971/100000)⟩,
   ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (3,4,9),true,(76751/250000)⟩, ⟨areaIndex (2,5,9),true,(33559/100000)⟩,
   ⟨areaIndex (3,4,7),false,(635911/1000000)⟩, ⟨areaIndex (0,3,7),true,(93061/1000000)⟩, ⟨areaIndex (1,4,8),true,(5317/31250)⟩,
   ⟨areaIndex (2,4,8),true,(7507/50000)⟩, ⟨areaIndex (3,8,9),true,(14199/125000)⟩, ⟨areaIndex (0,2,5),true,(176101/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[165, 177, 199, 36, 8, 182, 178],⟨areaIndex (4,7,8),true,(20099/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[132, 186, 30, 196, 165, 13],⟨areaIndex (2,4,8),false,(5937/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 186, 192, 198, 223, 222, 34],⟨areaIndex (0,1,7),true,(4363/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[22, 187, 193, 199, 6, 206, 33],⟨areaIndex (1,5,7),true,(306819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[23, 188, 194, 200, 30, 13],⟨areaIndex (2,4,7),true,(26857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[163, 181, 194, 195, 221, 18, 28],⟨areaIndex (0,4,7),true,(89729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[164, 182, 195, 196, 17, 37, 28],⟨areaIndex (0,5,7),true,(203921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 6, 191, 21, 227, 226, 4],⟨areaIndex (0,1,8),true,(29147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[165, 186, 18, 22, 32, 218, 30],⟨areaIndex (0,5,8),true,(169847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[166, 187, 19, 23, 212, 209, 29],⟨areaIndex (1,5,8),true,(46523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[167, 188, 20, 24, 35, 22, 15],⟨areaIndex (2,5,8),true,(112739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[168, 189, 21, 25, 28, 11, 188],⟨areaIndex (5,7,8),true,(2451/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(2451/20000)⟩, ⟨areaIndex (2,5,8),true,(112739/500000)⟩, ⟨areaIndex (1,5,8),true,(46523/200000)⟩,
   ⟨areaIndex (0,5,8),true,(169847/1000000)⟩, ⟨areaIndex (0,1,8),true,(29147/250000)⟩, ⟨areaIndex (0,5,7),true,(203921/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(89729/500000)⟩, ⟨areaIndex (2,4,7),true,(26857/200000)⟩, ⟨areaIndex (1,5,7),true,(306819/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(4363/40000)⟩, ⟨areaIndex (2,4,8),false,(5937/12500)⟩, ⟨areaIndex (4,7,8),true,(20099/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 26 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [15, 179] ⟨areaIndex (1,2,4),true,(272619/1000000)⟩, .regular ⟨.polynomial 27,[203, 12],⟨areaIndex (2,3,4),true,(140069/200000)⟩⟩,
   .regular ⟨.polynomial 28,[204, 2],⟨areaIndex (2,3,5),true,(903/1250)⟩⟩, .regular ⟨.polynomial 29,[226, 6, 200],⟨areaIndex (0,3,5),true,(355847/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 223, 195],⟨areaIndex (0,4,9),true,(182729/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 224, 194],⟨areaIndex (0,5,9),true,(389921/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 220, 214],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 31,[15, 218, 196],⟨areaIndex (1,5,9),true,(492819/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[151, 9, 205],⟨areaIndex (2,3,8),false,(294261/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 210, 200],⟨areaIndex (2,4,9),true,(64057/200000)⟩⟩,
   .regular ⟨.polynomial 34,[207, 206, 10],⟨areaIndex (3,5,7),true,(6171/20000)⟩⟩, .regular ⟨.polynomial 4,[9, 213, 219, 32, 2],⟨areaIndex (2,4,7),true,(33599/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(33599/250000)⟩, ⟨areaIndex (3,5,7),true,(6171/20000)⟩, ⟨areaIndex (2,4,9),true,(64057/200000)⟩,
   ⟨areaIndex (2,3,8),false,(294261/500000)⟩, ⟨areaIndex (1,5,9),true,(492819/1000000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩,
   ⟨areaIndex (0,5,9),true,(389921/1000000)⟩, ⟨areaIndex (0,4,9),true,(182729/500000)⟩, ⟨areaIndex (0,3,5),true,(355847/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(903/1250)⟩, ⟨areaIndex (2,3,4),true,(140069/200000)⟩, ⟨areaIndex (1,2,4),true,(272619/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 5,[9, 214, 220, 13, 3],⟨areaIndex (2,5,7),true,(74893/500000)⟩⟩, .regular ⟨.polynomial 6,[11, 210, 220, 212, 156],⟨areaIndex (3,4,8),true,(100417/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[242, 208, 236, 35, 28],⟨areaIndex (0,4,8),true,(120523/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 214, 227, 13, 197],⟨areaIndex (2,4,5),true,(111121/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[246, 13, 12, 31, 197],⟨areaIndex (0,2,5),true,(88529/500000)⟩⟩, .regular ⟨.polynomial 7,[224, 207, 217, 3, 27],⟨areaIndex (3,8,9),true,(7101/62500)⟩⟩,
   .regular ⟨.polynomial 10,[208, 15, 218, 217, 8, 215, 186],⟨areaIndex (2,4,8),true,(150229/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 213, 234, 0, 34, 5, 162],⟨areaIndex (1,4,8),true,(85123/500000)⟩⟩,
   .regular ⟨.polynomial 40,[252, 211, 234, 15, 29, 36, 198],⟨areaIndex (0,3,7),true,(93257/1000000)⟩⟩, .regular ⟨.polynomial 18,[197, 229, 9],⟨areaIndex (3,4,7),false,(635747/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 223, 211],⟨areaIndex (2,5,9),true,(167893/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 5, 213],⟨areaIndex (3,4,9),true,(307033/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(307033/1000000)⟩, ⟨areaIndex (2,5,9),true,(167893/500000)⟩, ⟨areaIndex (3,4,7),false,(635747/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93257/1000000)⟩, ⟨areaIndex (1,4,8),true,(85123/500000)⟩, ⟨areaIndex (2,4,8),true,(150229/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(7101/62500)⟩, ⟨areaIndex (0,2,5),true,(88529/500000)⟩, ⟨areaIndex (2,4,5),true,(111121/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(120523/1000000)⟩, ⟨areaIndex (3,4,8),true,(100417/1000000)⟩, ⟨areaIndex (2,5,7),true,(74893/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[17],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[212, 220, 244, 4, 258, 18, 242],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[211, 234, 240, 0, 238, 10, 225],⟨areaIndex (4,5,7),true,(97129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[204, 216, 238, 35, 7, 221, 217],⟨areaIndex (4,7,8),true,(20101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[171, 225, 29, 235, 204, 12],⟨areaIndex (2,4,8),false,(474949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 225, 231, 237, 262, 261, 33],⟨areaIndex (0,1,7),true,(109093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[21, 226, 232, 238, 5, 245, 32],⟨areaIndex (1,5,7),true,(307719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[22, 227, 233, 239, 29, 12],⟨areaIndex (2,4,7),true,(13441/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[202, 220, 233, 234, 260, 17, 27],⟨areaIndex (0,4,7),true,(35967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[203, 221, 234, 235, 16, 36, 27],⟨areaIndex (0,5,7),true,(25877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[12, 6, 230, 20, 266, 265, 4],⟨areaIndex (0,1,8),true,(23319/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[204, 225, 17, 21, 31, 257, 29],⟨areaIndex (0,5,8),true,(34237/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34237/200000)⟩, ⟨areaIndex (0,1,8),true,(23319/200000)⟩, ⟨areaIndex (0,5,7),true,(25877/125000)⟩,
   ⟨areaIndex (0,4,7),true,(35967/200000)⟩, ⟨areaIndex (2,4,7),true,(13441/100000)⟩, ⟨areaIndex (1,5,7),true,(307719/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(109093/1000000)⟩, ⟨areaIndex (2,4,8),false,(474949/1000000)⟩, ⟨areaIndex (4,7,8),true,(20101/200000)⟩,
   ⟨areaIndex (4,5,7),true,(97129/1000000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[205, 226, 18, 22, 251, 248, 28],⟨areaIndex (1,5,8),true,(58213/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[206, 227, 19, 23, 34, 21, 14],⟨areaIndex (2,5,8),true,(225543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[207, 228, 20, 24, 27, 11, 227],⟨areaIndex (5,7,8),true,(383/3125)⟩⟩, .support 26 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [14, 218] ⟨areaIndex (1,2,4),true,(272651/1000000)⟩,
   .regular ⟨.polynomial 27,[242, 12],⟨areaIndex (2,3,4),true,(140071/200000)⟩⟩, .regular ⟨.polynomial 28,[243, 2],⟨areaIndex (2,3,5),true,(72241/100000)⟩⟩,
   .regular ⟨.polynomial 29,[265, 6, 239],⟨areaIndex (0,3,5),true,(71437/200000)⟩⟩, .regular ⟨.polynomial 0,[10, 262, 234],⟨areaIndex (0,4,9),true,(73167/200000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 263, 233],⟨areaIndex (0,5,9),true,(49127/125000)⟩⟩, .regular ⟨.polynomial 30,[19, 259, 253],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 257, 235],⟨areaIndex (1,5,9),true,(493719/1000000)⟩⟩, .regular ⟨.polynomial 32,[190, 9, 244],⟨areaIndex (2,3,8),false,(588457/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(588457/1000000)⟩, ⟨areaIndex (1,5,9),true,(493719/1000000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(49127/125000)⟩, ⟨areaIndex (0,4,9),true,(73167/200000)⟩, ⟨areaIndex (0,3,5),true,(71437/200000)⟩,
   ⟨areaIndex (2,3,5),true,(72241/100000)⟩, ⟨areaIndex (2,3,4),true,(140071/200000)⟩, ⟨areaIndex (1,2,4),true,(272651/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(383/3125)⟩, ⟨areaIndex (2,5,8),true,(225543/1000000)⟩, ⟨areaIndex (1,5,8),true,(58213/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[16, 249, 239],⟨areaIndex (2,4,9),true,(32041/100000)⟩⟩, .regular ⟨.polynomial 34,[246, 245, 10],⟨areaIndex (3,5,7),true,(3857/12500)⟩⟩,
   .regular ⟨.polynomial 4,[9, 252, 258, 31, 2],⟨areaIndex (2,4,7),true,(67213/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 253, 259, 13, 3],⟨areaIndex (2,5,7),true,(74907/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 249, 259, 251, 195],⟨areaIndex (3,4,8),true,(50209/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 252, 265, 12, 235],⟨areaIndex (2,4,5),true,(55563/500000)⟩⟩,
   .regular ⟨.polynomial 37,[284, 12, 11, 29, 235],⟨areaIndex (0,2,5),true,(88741/500000)⟩⟩, .regular ⟨.polynomial 7,[262, 245, 255, 2, 26],⟨areaIndex (3,8,9),true,(113619/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 22, 255, 283, 2, 35, 199],⟨areaIndex (0,4,7),true,(45203/250000)⟩⟩, .regular ⟨.polynomial 10,[247, 15, 257, 256, 8, 254, 225],⟨areaIndex (2,4,8),true,(37561/250000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 252, 273, 0, 33, 5, 201],⟨areaIndex (1,4,8),true,(170261/1000000)⟩⟩, .regular ⟨.polynomial 40,[291, 250, 273, 15, 29, 35, 237],⟨areaIndex (0,3,7),true,(46653/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(46653/500000)⟩, ⟨areaIndex (1,4,8),true,(170261/1000000)⟩, ⟨areaIndex (2,4,8),true,(37561/250000)⟩,
   ⟨areaIndex (0,4,7),true,(45203/250000)⟩, ⟨areaIndex (3,8,9),true,(113619/1000000)⟩, ⟨areaIndex (0,2,5),true,(88741/500000)⟩,
   ⟨areaIndex (2,4,5),true,(55563/500000)⟩, ⟨areaIndex (3,4,8),true,(50209/500000)⟩, ⟨areaIndex (2,5,7),true,(74907/500000)⟩,
   ⟨areaIndex (2,4,7),true,(67213/500000)⟩, ⟨areaIndex (3,5,7),true,(3857/12500)⟩, ⟨areaIndex (2,4,9),true,(32041/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[3, 279, 251],⟨areaIndex (0,4,9),true,(91703/250000)⟩⟩, .regular ⟨.polynomial 18,[237, 269, 10],⟨areaIndex (3,4,7),false,(635717/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 263, 251],⟨areaIndex (2,5,9),true,(167907/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 232, 253],⟨areaIndex (3,8,9),false,(250291/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 8, 254],⟨areaIndex (3,4,9),true,(307037/1000000)⟩⟩, .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[253, 261, 285, 6, 299, 20, 283],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[252, 275, 281, 0, 279, 13, 266],⟨areaIndex (4,5,7),true,(9713/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[245, 257, 279, 37, 9, 262, 258],⟨areaIndex (4,7,8),true,(50253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[212, 266, 31, 276, 245, 15],⟨areaIndex (2,4,8),false,(118737/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[22, 266, 272, 278, 303, 302, 35],⟨areaIndex (0,1,7),true,(21819/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 267, 273, 279, 5, 286, 34],⟨areaIndex (1,5,7),true,(30789/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(30789/100000)⟩, ⟨areaIndex (0,1,7),true,(21819/200000)⟩, ⟨areaIndex (2,4,8),false,(118737/250000)⟩,
   ⟨areaIndex (4,7,8),true,(50253/500000)⟩, ⟨areaIndex (4,5,7),true,(9713/100000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩,
   ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (3,4,9),true,(307037/1000000)⟩, ⟨areaIndex (3,8,9),false,(250291/500000)⟩,
   ⟨areaIndex (2,5,9),true,(167907/500000)⟩, ⟨areaIndex (3,4,7),false,(635717/1000000)⟩, ⟨areaIndex (0,4,9),true,(91703/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[24, 268, 274, 280, 31, 14],⟨areaIndex (2,4,7),true,(134429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[243, 261, 274, 275, 18, 37, 28],⟨areaIndex (0,5,7),true,(52123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[244, 262, 275, 276, 247, 10],⟨areaIndex (3,7,9),false,(408841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 6, 271, 22, 307, 306, 4],⟨areaIndex (0,1,8),true,(29149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[245, 266, 20, 23, 33, 298, 31],⟨areaIndex (0,5,8),true,(42953/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[246, 267, 21, 24, 292, 289, 30],⟨areaIndex (1,5,8),true,(232983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[247, 268, 22, 25, 36, 24, 15],⟨areaIndex (2,5,8),true,(14097/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[248, 269, 23, 26, 29, 11, 268],⟨areaIndex (5,7,8),true,(61281/500000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [14, 259] ⟨areaIndex (1,2,4),true,(54531/200000)⟩, .regular ⟨.polynomial 27,[283, 12],⟨areaIndex (2,3,4),true,(175089/250000)⟩⟩,
   .regular ⟨.polynomial 28,[284, 2],⟨areaIndex (2,3,5),true,(180603/250000)⟩⟩, .regular ⟨.polynomial 29,[306, 6, 280],⟨areaIndex (0,3,5),true,(89453/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(89453/250000)⟩, ⟨areaIndex (2,3,5),true,(180603/250000)⟩, ⟨areaIndex (2,3,4),true,(175089/250000)⟩,
   ⟨areaIndex (1,2,4),true,(54531/200000)⟩, ⟨areaIndex (5,7,8),true,(61281/500000)⟩, ⟨areaIndex (2,5,8),true,(14097/62500)⟩,
   ⟨areaIndex (1,5,8),true,(232983/1000000)⟩, ⟨areaIndex (0,5,8),true,(42953/250000)⟩, ⟨areaIndex (0,1,8),true,(29149/250000)⟩,
   ⟨areaIndex (3,7,9),false,(408841/1000000)⟩, ⟨areaIndex (0,5,7),true,(52123/250000)⟩, ⟨areaIndex (2,4,7),true,(134429/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 1,[10, 303, 273],⟨areaIndex (0,5,9),true,(98623/250000)⟩⟩, .regular ⟨.polynomial 30,[18, 299, 293],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 31,[14, 297, 275],⟨areaIndex (1,5,9),true,(49389/100000)⟩⟩, .regular ⟨.polynomial 32,[230, 8, 284],⟨areaIndex (2,3,8),false,(18389/31250)⟩⟩,
   .regular ⟨.polynomial 33,[15, 289, 279],⟨areaIndex (2,4,9),true,(320429/1000000)⟩⟩, .regular ⟨.polynomial 34,[286, 285, 9],⟨areaIndex (3,5,7),true,(154281/500000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 292, 298, 32, 2],⟨areaIndex (2,4,7),true,(134431/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 293, 299, 12, 3],⟨areaIndex (2,5,7),true,(74909/500000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 289, 299, 291, 235],⟨areaIndex (3,4,8),true,(100419/1000000)⟩⟩, .regular ⟨.polynomial 37,[323, 10, 9, 27, 274],⟨areaIndex (0,2,5),true,(44419/250000)⟩⟩,
   .regular ⟨.polynomial 7,[301, 284, 294, 1, 24],⟨areaIndex (3,8,9),true,(5681/50000)⟩⟩, .regular ⟨.polynomial 10,[285, 12, 295, 294, 6, 292, 263],⟨areaIndex (2,4,8),true,(150247/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150247/1000000)⟩, ⟨areaIndex (3,8,9),true,(5681/50000)⟩, ⟨areaIndex (0,2,5),true,(44419/250000)⟩,
   ⟨areaIndex (3,4,8),true,(100419/1000000)⟩, ⟨areaIndex (2,5,7),true,(74909/500000)⟩, ⟨areaIndex (2,4,7),true,(134431/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(154281/500000)⟩, ⟨areaIndex (2,4,9),true,(320429/1000000)⟩, ⟨areaIndex (2,3,8),false,(18389/31250)⟩,
   ⟨areaIndex (1,5,9),true,(49389/100000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,5,9),true,(98623/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[10, 290, 311, 0, 30, 3, 239],⟨areaIndex (1,4,8),true,(21283/125000)⟩⟩, .regular ⟨.polynomial 40,[329, 288, 311, 36, 26, 32, 275],⟨areaIndex (0,3,7),true,(2919/31250)⟩⟩,
   .regular ⟨.polynomial 42,[12, 29, 314, 300, 17, 294, 274],⟨areaIndex (1,7,8),true,(28357/200000)⟩⟩, .regular ⟨.polynomial 14,[298, 299, 45, 4, 16, 289, 275],⟨areaIndex (5,8,9),true,(61263/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 311, 288],⟨areaIndex (1,8,9),true,(65557/200000)⟩⟩, .regular ⟨.polynomial 18,[277, 309, 10],⟨areaIndex (3,4,7),false,(9933/15625)⟩⟩,
   .regular ⟨.polynomial 44,[245, 310, 12],⟨areaIndex (2,5,7),false,(252719/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 304, 292],⟨areaIndex (2,5,9),true,(167909/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 300, 35],⟨areaIndex (3,4,7),true,(11757/40000)⟩⟩, .regular ⟨.polynomial 39,[12, 274, 295],⟨areaIndex (3,8,9),false,(500581/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 11, 296],⟨areaIndex (3,4,9),true,(307039/1000000)⟩⟩, .regular ⟨.polynomial 22,[304, 12, 7],⟨areaIndex (3,5,9),true,(164573/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(164573/500000)⟩, ⟨areaIndex (3,4,9),true,(307039/1000000)⟩, ⟨areaIndex (3,8,9),false,(500581/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11757/40000)⟩, ⟨areaIndex (2,5,9),true,(167909/500000)⟩, ⟨areaIndex (2,5,7),false,(252719/500000)⟩,
   ⟨areaIndex (3,4,7),false,(9933/15625)⟩, ⟨areaIndex (1,8,9),true,(65557/200000)⟩, ⟨areaIndex (5,8,9),true,(61263/500000)⟩,
   ⟨areaIndex (1,7,8),true,(28357/200000)⟩, ⟨areaIndex (0,3,7),true,(2919/31250)⟩, ⟨areaIndex (1,4,8),true,(21283/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[22],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 305, 311, 317, 342, 341, 33],⟨areaIndex (0,1,7),true,(13637/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[22, 306, 312, 318, 1, 325, 32],⟨areaIndex (1,5,7),true,(307981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[281, 299, 312, 313, 17, 34, 26],⟨areaIndex (0,5,7),true,(209187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, true⟩,[10, 43, 308, 19, 294, 326],⟨areaIndex (1,3,8),false,(298479/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[282, 303, 18, 20, 29, 335, 28],⟨areaIndex (0,5,8),true,(172111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[283, 304, 19, 21, 329, 326, 27],⟨areaIndex (1,5,8),true,(14563/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[284, 305, 20, 22, 32, 61, 11],⟨areaIndex (2,5,8),true,(225553/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[339, 2, 313],⟨areaIndex (0,3,5),true,(358111/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 336, 306],⟨areaIndex (0,5,9),true,(395187/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 329, 307],⟨areaIndex (1,5,9),true,(493981/1000000)⟩⟩, .regular ⟨.polynomial 32,[262, 3, 316],⟨areaIndex (2,3,8),false,(588447/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(588447/1000000)⟩, ⟨areaIndex (1,5,9),true,(493981/1000000)⟩, ⟨areaIndex (0,5,9),true,(395187/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(358111/1000000)⟩, ⟨areaIndex (2,5,8),true,(225553/1000000)⟩, ⟨areaIndex (1,5,8),true,(14563/62500)⟩,
   ⟨areaIndex (0,5,8),true,(172111/1000000)⟩, ⟨areaIndex (1,3,8),false,(298479/500000)⟩, ⟨areaIndex (0,5,7),true,(209187/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(307981/1000000)⟩, ⟨areaIndex (0,1,7),true,(13637/125000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 5,[37, 322, 328, 4, 0],⟨areaIndex (2,5,7),true,(149819/1000000)⟩⟩, .regular ⟨.polynomial 37,[351, 38, 4, 12, 302],⟨areaIndex (0,2,5),true,(22221/125000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 10, 321, 349, 68, 24, 265],⟨areaIndex (0,4,7),true,(182507/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 342, 314],⟨areaIndex (0,4,9),true,(368507/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 325, 313],⟨areaIndex (2,5,9),true,(335819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 321, 327, 333, 16, 340, 10],⟨areaIndex (1,5,7),true,(153999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[296, 314, 327, 328, 4, 12, 8],⟨areaIndex (0,5,7),true,(209517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[296, 317, 32, 34, 10, 349, 9],⟨areaIndex (0,5,8),true,(172251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[297, 318, 33, 35, 343, 340, 9],⟨areaIndex (1,5,8),true,(233021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[298, 319, 34, 36, 46, 75, 4],⟨areaIndex (2,5,8),true,(112777/500000)⟩⟩,
   .regular ⟨.polynomial 29,[353, 2, 327],⟨areaIndex (0,3,5),true,(358251/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 350, 320],⟨areaIndex (0,5,9),true,(395517/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(395517/1000000)⟩, ⟨areaIndex (0,3,5),true,(358251/1000000)⟩, ⟨areaIndex (2,5,8),true,(112777/500000)⟩,
   ⟨areaIndex (1,5,8),true,(233021/1000000)⟩, ⟨areaIndex (0,5,8),true,(172251/1000000)⟩, ⟨areaIndex (0,5,7),true,(209517/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(153999/500000)⟩, ⟨areaIndex (2,5,9),true,(335819/1000000)⟩, ⟨areaIndex (0,4,9),true,(368507/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(182507/1000000)⟩, ⟨areaIndex (0,2,5),true,(22221/125000)⟩, ⟨areaIndex (2,5,7),true,(149819/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[6, 343, 321],⟨areaIndex (1,5,9),true,(246999/500000)⟩⟩, .regular ⟨.polynomial 32,[276, 3, 330],⟨areaIndex (2,3,8),false,(294223/500000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 342, 336],⟨areaIndex (3,7,8),false,(201223/500000)⟩⟩, .regular ⟨.polynomial 4,[53, 337, 343, 39, 1],⟨areaIndex (2,4,7),true,(4201/31250)⟩⟩,
   .regular ⟨.polynomial 37,[366, 53, 5, 27, 317],⟨areaIndex (0,2,5),true,(177811/1000000)⟩⟩, .regular ⟨.polynomial 40,[369, 328, 351, 13, 27, 30, 315],⟨areaIndex (0,3,7),true,(18717/200000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 357, 333],⟨areaIndex (0,3,9),true,(55917/200000)⟩⟩, .regular ⟨.polynomial 48,[3, 340, 330],⟨areaIndex (2,4,9),true,(20027/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[316, 35, 4, 348, 283, 339],⟨areaIndex (3,5,7),false,(82249/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[7, 337, 343, 349, 60, 357, 44],⟨areaIndex (1,4,7),true,(27251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 338, 344, 350, 33, 357, 13],⟨areaIndex (1,5,7),true,(308007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[313, 331, 344, 345, 6, 15, 11],⟨areaIndex (0,5,7),true,(26209/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(26209/125000)⟩, ⟨areaIndex (1,5,7),true,(308007/1000000)⟩, ⟨areaIndex (1,4,7),true,(27251/100000)⟩,
   ⟨areaIndex (3,5,7),false,(82249/125000)⟩, ⟨areaIndex (2,4,9),true,(20027/62500)⟩, ⟨areaIndex (0,3,9),true,(55917/200000)⟩,
   ⟨areaIndex (0,3,7),true,(18717/200000)⟩, ⟨areaIndex (0,2,5),true,(177811/1000000)⟩, ⟨areaIndex (2,4,7),true,(4201/31250)⟩,
   ⟨areaIndex (3,7,8),false,(201223/500000)⟩, ⟨areaIndex (2,3,8),false,(294223/500000)⟩, ⟨areaIndex (1,5,9),true,(246999/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[313, 334, 49, 51, 13, 366, 12],⟨areaIndex (0,5,8),true,(86159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[314, 335, 50, 52, 360, 357, 12],⟨areaIndex (1,5,8),true,(3641/15625)⟩⟩,
   .regular ⟨.polynomial 29,[369, 1, 343],⟨areaIndex (0,3,5),true,(179159/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 366, 336],⟨areaIndex (0,5,9),true,(49459/125000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 359, 339],⟨areaIndex (1,4,9),true,(45851/100000)⟩⟩, .regular ⟨.polynomial 31,[6, 360, 338],⟨areaIndex (1,5,9),true,(494007/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[380, 67, 3, 41, 331],⟨areaIndex (0,2,5),true,(22229/125000)⟩⟩, .regular ⟨.polynomial 50,[65, 6, 68, 75, 42, 374, 332],⟨areaIndex (0,2,8),true,(83251/500000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 342, 4, 59, 13, 346, 320],⟨areaIndex (0,4,8),true,(121069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[19, 349, 355, 361, 44, 368, 7],⟨areaIndex (1,5,7),true,(308009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[324, 342, 355, 356, 3, 9, 6],⟨areaIndex (0,5,7),true,(104873/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(104873/500000)⟩, ⟨areaIndex (1,5,7),true,(308009/1000000)⟩, ⟨areaIndex (0,4,8),true,(121069/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(83251/500000)⟩, ⟨areaIndex (0,2,5),true,(22229/125000)⟩, ⟨areaIndex (1,5,9),true,(494007/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(45851/100000)⟩, ⟨areaIndex (0,5,9),true,(49459/125000)⟩, ⟨areaIndex (0,3,5),true,(179159/500000)⟩,
   ⟨areaIndex (1,5,8),true,(3641/15625)⟩, ⟨areaIndex (0,5,8),true,(86159/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(6683338469/20000000000)⟩,
   ⟨areaIndex (0,2,8),true,(83251/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(121069/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(104873/500000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,5,9),true,(49459/125000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(54531/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(3799/12500)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(714823/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(63659109033/100000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),false,(298479/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,4,8),true,(21283/125000)⟩,
   ⟨areaIndex (1,4,8),false,(114911/200000)⟩, ⟨areaIndex (1,4,9),true,(45851/100000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(308009/1000000)⟩, ⟨areaIndex (1,5,7),false,(149017/200000)⟩, ⟨areaIndex (1,5,8),false,(132723/200000)⟩,
   ⟨areaIndex (1,5,9),true,(494007/1000000)⟩, ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,7,8),true,(28357/200000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(65557/200000)⟩, ⟨areaIndex (2,3,4),true,(175089/250000)⟩,
   ⟨areaIndex (2,3,4),false,(5394641/6250000)⟩, ⟨areaIndex (2,3,5),true,(180603/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,8),false,(294223/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(17607467553/40000000000)⟩, ⟨areaIndex (2,4,5),true,(55563/500000)⟩,
   ⟨areaIndex (2,4,7),true,(4201/31250)⟩, ⟨areaIndex (2,4,8),true,(150247/1000000)⟩, ⟨areaIndex (2,4,8),false,(118737/250000)⟩,
   ⟨areaIndex (2,4,9),true,(20027/62500)⟩, ⟨areaIndex (2,4,9),false,(9482578901/12500000000)⟩, ⟨areaIndex (2,5,7),true,(149819/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(252719/500000)⟩, ⟨areaIndex (2,5,8),true,(112777/500000)⟩, ⟨areaIndex (2,5,8),false,(107/200)⟩,
   ⟨areaIndex (2,5,9),true,(335819/1000000)⟩, ⟨areaIndex (2,5,9),false,(16429951703/20000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,8,9),false,(142168608477/250000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(11757/40000)⟩, ⟨areaIndex (3,4,8),true,(100419/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(307039/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),false,(82249/125000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(164573/500000)⟩, ⟨areaIndex (3,5,9),false,(818192397/1000000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(201223/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),false,(408841/1000000)⟩, ⟨areaIndex (3,8,9),true,(5681/50000)⟩, ⟨areaIndex (3,8,9),false,(500581/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(50253/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(61281/500000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(61263/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmpStage2
