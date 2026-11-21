module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmHm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((156811/1000000),(550487/1000000)), ((22059/200000),(285151/1000000)), ((135501/250000),(881577/1000000)), ((121839/200000),(907/1000)), ((458097/1000000),(44799/62500)), ((720221/1000000),(1)), ((14293/100000),(394601/1000000)), ((155193/1000000),(273641/500000)), ((58427/100000),(857987/1000000)), ((1367/6250),(604639/1000000)), ((417363/1000000),(681673/1000000)), ((498357/1000000),(108527/125000)), ((846231/1000000),(1)), ((4823/40000),(482483/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(22174864327/31250000000)⟩, ⟨areaIndex (3,5,9),false,(800725517/1000000000)⟩, ⟨areaIndex (2,6,9),false,(221599693807/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(179875928983/250000000000)⟩, ⟨areaIndex (2,4,9),false,(498479701081/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(762889620747/1000000000000)⟩,
   ⟨areaIndex (2,3,8),false,(65482355171/125000000000)⟩, ⟨areaIndex (2,3,4),false,(534099649/1000000000)⟩, ⟨areaIndex (1,5,9),false,(188584092497/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(16955375477/20000000000)⟩, ⟨areaIndex (1,4,5),false,(44799/62500)⟩, ⟨areaIndex (1,3,9),false,(5597490037/8000000000)⟩,
   ⟨areaIndex (1,3,5),false,(197948513/200000000)⟩, ⟨areaIndex (1,3,4),false,(67782576061/100000000000)⟩, ⟨areaIndex (1,2,9),false,(186065226603/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(385641/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(843189/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(6790331133/7812500000)⟩, ⟨areaIndex (0,2,9),false,(32101784999/62500000000)⟩, ⟨areaIndex (0,2,4),false,(855735644877/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(27149324941/50000000000)⟩, ⟨areaIndex (0,1,8),false,(46585286683/100000000000)⟩, ⟨areaIndex (0,1,5),false,(240436186539/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(522759355271/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(458097/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(180394652121/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(128004490521/1000000000000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(495814287291/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (22174864327/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (800725517/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (221599693807/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (179875928983/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (498479701081/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (762889620747/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (65482355171/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (534099649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188584092497/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (16955375477/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (44799/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (5597490037/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197948513/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (67782576061/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (186065226603/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (385641/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (843189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (6790331133/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (32101784999/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (855735644877/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (27149324941/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (46585286683/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (240436186539/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (522759355271/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (180394652121/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (128004490521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (495814287291/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 0 5 6 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 1 3 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 3 5 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 1 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 9 1 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 2 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 6 8 1 2 3 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,6,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(0,1,9)]), ((-1),[(0,4,9)]), ((-93/91),[])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[(2,8,9),(2,6,9)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(6,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 1 7 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 4 3 7 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 6 8 1 2 3 4

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,4,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 1 2 4 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 4 2 3 6 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((20164/15625),[(2,8,9)]), ((20164/15625),[(0,2,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 8) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (1,3,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (4,5,9) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,2,4,5,6⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 6 2 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,1,3,6)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (4,5,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,3,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 1 4 2 5 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,4,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,5,6,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[65, 58, 46],⟨areaIndex (1,2,4),true,(78501/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 59, 31],⟨areaIndex (1,8,9),false,(661769/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 51, 49],⟨areaIndex (3,4,7),false,(3481/10000)⟩⟩, .regular ⟨.polynomial 3,[7, 50, 45],⟨areaIndex (4,7,9),false,(1953/6250)⟩⟩,
   .regular ⟨.polynomial 4,[64, 59, 61, 60, 14],⟨areaIndex (1,6,9),true,(180087/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 52, 54, 53, 12],⟨areaIndex (2,5,7),true,(6269/31250)⟩⟩,
   .regular ⟨.polynomial 6,[89, 36, 79, 64, 15],⟨areaIndex (0,4,8),true,(106737/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 53, 65, 55, 22],⟨areaIndex (4,5,8),true,(4937/50000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 53, 65, 54, 23],⟨areaIndex (4,8,9),true,(58661/500000)⟩⟩, .regular ⟨.polynomial 9,[82, 36, 79, 42, 5],⟨areaIndex (0,5,9),true,(289583/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 36, 65, 51, 8],⟨areaIndex (2,5,9),true,(152829/500000)⟩⟩, .regular ⟨.polynomial 11,[68, 36, 63, 2, 9],⟨areaIndex (4,7,9),true,(114017/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(114017/1000000)⟩, ⟨areaIndex (2,5,9),true,(152829/500000)⟩, ⟨areaIndex (0,5,9),true,(289583/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(58661/500000)⟩, ⟨areaIndex (4,5,8),true,(4937/50000)⟩, ⟨areaIndex (0,4,8),true,(106737/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6269/31250)⟩, ⟨areaIndex (1,6,9),true,(180087/1000000)⟩, ⟨areaIndex (4,7,9),false,(1953/6250)⟩,
   ⟨areaIndex (3,4,7),false,(3481/10000)⟩, ⟨areaIndex (1,8,9),false,(661769/1000000)⟩, ⟨areaIndex (1,2,4),true,(78501/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[90, 70, 49, 95, 88, 73, 25],⟨areaIndex (0,5,8),true,(126061/1000000)⟩⟩, .regular ⟨.polynomial 13,[85, 71, 84, 74, 0, 73, 37],⟨areaIndex (5,6,8),true,(25789/250000)⟩⟩,
   .regular ⟨.polynomial 14,[98, 60, 90, 13, 94, 65, 34],⟨areaIndex (1,3,8),true,(15541/100000)⟩⟩, .regular ⟨.polynomial 15,[42, 94, 85, 63, 5, 62, 19],⟨areaIndex (0,5,7),true,(46399/200000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 95, 85, 63, 86, 62, 20],⟨areaIndex (0,7,8),true,(32381/200000)⟩⟩, .regular ⟨.polynomial 17,[54, 62, 43, 68, 53, 63, 22],⟨areaIndex (3,8,9),true,(51017/500000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 44, 64, 73, 76, 7, 18],⟨areaIndex (1,2,8),true,(172169/1000000)⟩⟩, .regular ⟨.polynomial 19,[78, 45, 50, 74, 77, 46, 19],⟨areaIndex (1,7,8),true,(13971/100000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 47, 67, 56, 69, 53, 23],⟨areaIndex (3,4,7),true,(108187/1000000)⟩⟩, .regular ⟨.polynomial 21,[89, 7, 71, 74, 88, 56, 33],⟨areaIndex (2,6,8),true,(24101/200000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 5, 53],⟨areaIndex (0,4,7),true,(180821/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 41, 14],⟨areaIndex (0,8,9),false,(40319/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(40319/62500)⟩, ⟨areaIndex (0,4,7),true,(180821/500000)⟩, ⟨areaIndex (2,6,8),true,(24101/200000)⟩,
   ⟨areaIndex (3,4,7),true,(108187/1000000)⟩, ⟨areaIndex (1,7,8),true,(13971/100000)⟩, ⟨areaIndex (1,2,8),true,(172169/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(51017/500000)⟩, ⟨areaIndex (0,7,8),true,(32381/200000)⟩, ⟨areaIndex (0,5,7),true,(46399/200000)⟩,
   ⟨areaIndex (1,3,8),true,(15541/100000)⟩, ⟨areaIndex (5,6,8),true,(25789/250000)⟩, ⟨areaIndex (0,5,8),true,(126061/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[8, 94, 51],⟨areaIndex (0,5,9),true,(83599/200000)⟩⟩, .regular ⟨.polynomial 25,[8, 95, 50],⟨areaIndex (0,8,9),true,(69581/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 84, 72],⟨areaIndex (1,2,4),true,(358169/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 85, 66],⟨areaIndex (1,3,4),true,(34141/100000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 80, 53],⟨areaIndex (1,8,9),true,(32571/100000)⟩⟩, .regular ⟨.polynomial 29,[78, 76, 8],⟨areaIndex (2,3,4),true,(294187/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 72, 57],⟨areaIndex (2,5,9),true,(24163/62500)⟩⟩, .regular ⟨.polynomial 31,[68, 66, 17],⟨areaIndex (3,5,6),true,(72289/250000)⟩⟩,
   .regular ⟨.polynomial 32,[69, 14, 58],⟨areaIndex (3,5,9),true,(144017/500000)⟩⟩, .regular ⟨.polynomial 33,[25, 64, 61],⟨areaIndex (4,5,7),true,(14237/50000)⟩⟩,
   .regular ⟨.polynomial 34,[52],⟨areaIndex (0,1,9),true,(30563/200000)⟩⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,6,9), areaIndex (6,8,9), (1023/1000)⟩ [76, 37] ⟨areaIndex (6,8,9),true,(158127/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(158127/1000000)⟩, ⟨areaIndex (0,1,9),true,(30563/200000)⟩, ⟨areaIndex (4,5,7),true,(14237/50000)⟩,
   ⟨areaIndex (3,5,9),true,(144017/500000)⟩, ⟨areaIndex (3,5,6),true,(72289/250000)⟩, ⟨areaIndex (2,5,9),true,(24163/62500)⟩,
   ⟨areaIndex (2,3,4),true,(294187/1000000)⟩, ⟨areaIndex (1,8,9),true,(32571/100000)⟩, ⟨areaIndex (1,3,4),true,(34141/100000)⟩,
   ⟨areaIndex (1,2,4),true,(358169/1000000)⟩, ⟨areaIndex (0,8,9),true,(69581/200000)⟩, ⟨areaIndex (0,5,9),true,(83599/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[87],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(705813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,4,9, false⟩,[63, 99, 113, 120, 57, 48],⟨areaIndex (4,6,9),false,(710731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[62, 93, 111, 121, 115, 101, 32],⟨areaIndex (4,5,6),true,(29521/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[59, 29, 111, 18, 126, 14, 105],⟨areaIndex (1,2,7),true,(30343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[60, 30, 112, 19, 7, 99],⟨areaIndex (1,7,9),true,(2947/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[61, 34, 17, 36, 128, 16, 107],⟨areaIndex (1,2,8),true,(9957/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[61, 71, 114, 28, 67, 65],⟨areaIndex (0,1,7),false,(7027/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[62, 72, 115, 29, 128, 106, 54],⟨areaIndex (1,4,7),false,(590193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[63, 73, 116, 30, 128, 54],⟨areaIndex (1,5,7),false,(90583/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[23, 72, 117, 30, 120, 38],⟨areaIndex (4,7,9),true,(58481/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(58481/500000)⟩, ⟨areaIndex (1,5,7),false,(90583/125000)⟩, ⟨areaIndex (1,4,7),false,(590193/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(7027/15625)⟩, ⟨areaIndex (1,2,8),true,(9957/50000)⟩, ⟨areaIndex (1,7,9),true,(2947/31250)⟩,
   ⟨areaIndex (1,2,7),true,(30343/250000)⟩, ⟨areaIndex (4,5,6),true,(29521/200000)⟩, ⟨areaIndex (4,6,9),false,(710731/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(705813/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[63, 94, 106, 4, 133, 68],⟨areaIndex (0,2,8),false,(159539/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[3, 80, 29, 107, 73, 4],⟨areaIndex (0,1,8),false,(214439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,3, true⟩,[4, 81, 30, 108, 63, 112],⟨areaIndex (1,3,8),false,(224777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[5, 82, 31, 109, 112, 17],⟨areaIndex (4,5,8),true,(101719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[6, 83, 32, 110, 109, 4],⟨areaIndex (4,8,9),true,(127787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[62, 0, 24, 111, 136, 126],⟨areaIndex (0,4,8),true,(59093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[63, 1, 25, 112, 19, 72],⟨areaIndex (0,8,9),false,(61977/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[64, 2, 26, 113, 64],⟨areaIndex (1,8,9),false,(313491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[9, 85, 110, 112, 71, 17, 103],⟨areaIndex (2,4,6),false,(651963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 82, 14, 37, 29, 96, 95],⟨areaIndex (3,4,7),true,(64923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 83, 15, 38, 115, 5],⟨areaIndex (4,7,9),true,(122161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[66, 1, 106, 108, 22, 99],⟨areaIndex (3,5,7),false,(17967/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(17967/31250)⟩, ⟨areaIndex (4,7,9),true,(122161/1000000)⟩, ⟨areaIndex (3,4,7),true,(64923/500000)⟩,
   ⟨areaIndex (2,4,6),false,(651963/1000000)⟩, ⟨areaIndex (1,8,9),false,(313491/500000)⟩, ⟨areaIndex (0,8,9),false,(61977/100000)⟩,
   ⟨areaIndex (0,4,8),true,(59093/500000)⟩, ⟨areaIndex (4,8,9),true,(127787/1000000)⟩, ⟨areaIndex (4,5,8),true,(101719/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(224777/500000)⟩, ⟨areaIndex (0,1,8),false,(214439/500000)⟩, ⟨areaIndex (0,2,8),false,(159539/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[67, 2, 107, 109, 21, 22],⟨areaIndex (4,5,7),false,(513297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[68, 3, 108, 110, 65, 99],⟨areaIndex (4,7,9),false,(308691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[69, 4, 109, 111, 106, 30, 21],⟨areaIndex (5,6,7),true,(136663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[6, 95, 41, 109, 67, 65],⟨areaIndex (2,8,9),false,(13109/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 89, 106, 107, 130, 117, 59],⟨areaIndex (1,6,7),true,(112307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 90, 107, 108, 35, 104, 103],⟨areaIndex (3,4,7),true,(68801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 94, 97, 14, 104, 33, 100],⟨areaIndex (3,8,9),true,(8021/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[27, 31, 14, 99, 142, 139, 42],⟨areaIndex (0,5,8),true,(5421/40000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 130, 117],⟨areaIndex (1,2,3),true,(76843/250000)⟩⟩, .regular ⟨.polynomial 0,[25, 127, 115],⟨areaIndex (1,2,4),true,(19257/50000)⟩⟩,
   .regular ⟨.polynomial 39,[50, 27, 95],⟨areaIndex (1,8,9),true,(163507/500000)⟩⟩, .regular ⟨.polynomial 2,[120, 118, 5],⟨areaIndex (2,3,4),true,(161801/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(161801/500000)⟩, ⟨areaIndex (1,8,9),true,(163507/500000)⟩, ⟨areaIndex (1,2,4),true,(19257/50000)⟩,
   ⟨areaIndex (1,2,3),true,(76843/250000)⟩, ⟨areaIndex (0,5,8),true,(5421/40000)⟩, ⟨areaIndex (3,8,9),true,(8021/62500)⟩,
   ⟨areaIndex (3,4,7),true,(68801/500000)⟩, ⟨areaIndex (1,6,7),true,(112307/1000000)⟩, ⟨areaIndex (2,8,9),false,(13109/31250)⟩,
   ⟨areaIndex (5,6,7),true,(136663/1000000)⟩, ⟨areaIndex (4,7,9),false,(308691/1000000)⟩, ⟨areaIndex (4,5,7),false,(513297/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[109, 5, 98],⟨areaIndex (3,5,9),true,(9823/31250)⟩⟩, .regular ⟨.polynomial 41,[21, 104, 101],⟨areaIndex (4,5,7),true,(287719/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[135, 105, 132, 0, 28],⟨areaIndex (4,5,8),true,(102189/1000000)⟩⟩, .regular ⟨.polynomial 43,[133, 16, 132, 106, 29],⟨areaIndex (4,8,9),true,(128607/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 17, 146, 133, 94],⟨areaIndex (1,7,9),true,(19147/200000)⟩⟩, .regular ⟨.polynomial 45,[150, 102, 147, 1, 22],⟨areaIndex (4,7,9),true,(30859/250000)⟩⟩,
   .regular ⟨.polynomial 13,[150, 136, 149, 139, 10, 138, 102],⟨areaIndex (5,6,8),true,(2621/25000)⟩⟩, .regular ⟨.polynomial 15,[106, 158, 149, 127, 54, 126, 83],⟨areaIndex (0,5,7),true,(15997/62500)⟩⟩,
   .regular ⟨.polynomial 16,[105, 159, 54, 127, 150, 126, 84],⟨areaIndex (0,7,8),true,(174761/1000000)⟩⟩, .regular ⟨.polynomial 46,[106, 11, 10, 128, 4, 127, 85],⟨areaIndex (1,7,8),true,(6029/40000)⟩⟩,
   .regular ⟨.polynomial 47,[107, 10, 15, 129, 116, 128, 86],⟨areaIndex (3,7,8),true,(101667/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 115, 11, 136, 13, 118, 96],⟨areaIndex (2,6,8),true,(69707/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(69707/500000)⟩, ⟨areaIndex (3,7,8),true,(101667/1000000)⟩, ⟨areaIndex (1,7,8),true,(6029/40000)⟩,
   ⟨areaIndex (0,7,8),true,(174761/1000000)⟩, ⟨areaIndex (0,5,7),true,(15997/62500)⟩, ⟨areaIndex (5,6,8),true,(2621/25000)⟩,
   ⟨areaIndex (4,7,9),true,(30859/250000)⟩, ⟨areaIndex (1,7,9),true,(19147/200000)⟩, ⟨areaIndex (4,8,9),true,(128607/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102189/1000000)⟩, ⟨areaIndex (4,5,7),true,(287719/1000000)⟩, ⟨areaIndex (3,5,9),true,(9823/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[30, 3, 115],⟨areaIndex (0,4,7),true,(385947/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 155, 112],⟨areaIndex (0,5,9),true,(13811/31250)⟩⟩,
   .regular ⟨.polynomial 25,[5, 156, 111],⟨areaIndex (0,8,9),true,(360761/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 10, 112],⟨areaIndex (1,8,9),true,(16973/50000)⟩⟩,
   .regular ⟨.polynomial 49,[137, 131, 5],⟨areaIndex (2,3,8),true,(287667/1000000)⟩⟩, .regular ⟨.polynomial 50,[136, 131, 11],⟨areaIndex (2,4,9),true,(77359/250000)⟩⟩,
   .regular ⟨.polynomial 31,[127, 125, 11],⟨areaIndex (3,5,6),true,(7271/25000)⟩⟩, .regular ⟨.polynomial 33,[16, 122, 119],⟨areaIndex (4,5,7),true,(288189/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20],⟨areaIndex (2,4,5),false,(338199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[43, 146, 164, 174, 168, 154, 18],⟨areaIndex (4,5,6),true,(153061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[112, 16, 164, 9, 179, 24, 158],⟨areaIndex (1,2,7),true,(62129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[113, 17, 165, 10, 60, 152],⟨areaIndex (1,7,9),true,(2399/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2399/25000)⟩, ⟨areaIndex (1,2,7),true,(62129/500000)⟩, ⟨areaIndex (4,5,6),true,(153061/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(338199/500000)⟩, ⟨areaIndex (4,5,7),true,(288189/1000000)⟩, ⟨areaIndex (3,5,6),true,(7271/25000)⟩,
   ⟨areaIndex (2,4,9),true,(77359/250000)⟩, ⟨areaIndex (2,3,8),true,(287667/1000000)⟩, ⟨areaIndex (1,8,9),true,(16973/50000)⟩,
   ⟨areaIndex (0,8,9),true,(360761/1000000)⟩, ⟨areaIndex (0,5,9),true,(13811/31250)⟩, ⟨areaIndex (0,4,7),true,(385947/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[114, 20, 9, 42, 181, 26, 160],⟨areaIndex (1,2,8),true,(214257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[42, 122, 167, 16, 47, 118],⟨areaIndex (0,1,7),false,(222193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[108, 4, 154, 158, 29, 26, 148],⟨areaIndex (2,3,6),true,(359641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[53, 130, 17, 157, 123, 1],⟨areaIndex (0,1,8),false,(107009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[54, 131, 18, 158, 161, 8],⟨areaIndex (4,5,8),true,(102263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[55, 132, 19, 159, 158, 23],⟨areaIndex (4,8,9),true,(128807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[111, 0, 14, 160, 185, 175],⟨areaIndex (0,4,8),true,(118521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[112, 1, 15, 161, 68, 121],⟨areaIndex (0,8,9),false,(30927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[57, 41, 39, 160, 119, 11, 151],⟨areaIndex (2,4,6),false,(32283/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[112, 39, 152, 154, 12, 67],⟨areaIndex (4,5,7),false,(3953/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[113, 40, 153, 155, 150, 15, 12],⟨areaIndex (5,6,7),true,(68953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 139, 23, 153, 111, 109],⟨areaIndex (2,8,9),false,(418717/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(418717/1000000)⟩, ⟨areaIndex (5,6,7),true,(68953/500000)⟩, ⟨areaIndex (4,5,7),false,(3953/8000)⟩,
   ⟨areaIndex (2,4,6),false,(32283/50000)⟩, ⟨areaIndex (0,8,9),false,(30927/50000)⟩, ⟨areaIndex (0,4,8),true,(118521/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(128807/1000000)⟩, ⟨areaIndex (4,5,8),true,(102263/1000000)⟩, ⟨areaIndex (0,1,8),false,(107009/250000)⟩,
   ⟨areaIndex (2,3,6),true,(359641/1000000)⟩, ⟨areaIndex (0,1,7),false,(222193/500000)⟩, ⟨areaIndex (1,2,8),true,(214257/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 133, 150, 151, 174, 161, 103],⟨areaIndex (1,6,7),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 134, 151, 152, 37, 148, 147],⟨areaIndex (3,4,7),true,(72109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 138, 141, 9, 148, 37, 144],⟨areaIndex (3,8,9),true,(134657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[71, 75, 9, 143, 186, 183, 25],⟨areaIndex (0,5,8),true,(6933/50000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 174, 161],⟨areaIndex (1,2,3),true,(155129/500000)⟩⟩, .regular ⟨.polynomial 0,[16, 171, 159],⟨areaIndex (1,2,4),true,(400257/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 18, 139],⟨areaIndex (1,8,9),true,(67937/200000)⟩⟩, .regular ⟨.polynomial 2,[164, 162, 5],⟨areaIndex (2,3,4),true,(165109/500000)⟩⟩,
   .regular ⟨.polynomial 40,[153, 5, 142],⟨areaIndex (3,5,9),true,(320657/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 148, 145],⟨areaIndex (4,5,7),true,(288263/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[179, 149, 176, 0, 72],⟨areaIndex (4,5,8),true,(51137/500000)⟩⟩, .regular ⟨.polynomial 45,[192, 144, 189, 17, 15],⟨areaIndex (4,7,9),true,(1933/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(1933/15625)⟩, ⟨areaIndex (4,5,8),true,(51137/500000)⟩, ⟨areaIndex (4,5,7),true,(288263/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(320657/1000000)⟩, ⟨areaIndex (2,3,4),true,(165109/500000)⟩, ⟨areaIndex (1,8,9),true,(67937/200000)⟩,
   ⟨areaIndex (1,2,4),true,(400257/1000000)⟩, ⟨areaIndex (1,2,3),true,(155129/500000)⟩, ⟨areaIndex (0,5,8),true,(6933/50000)⟩,
   ⟨areaIndex (3,8,9),true,(134657/1000000)⟩, ⟨areaIndex (3,4,7),true,(72109/500000)⟩, ⟨areaIndex (1,6,7),true,(56171/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[6, 33, 30, 200, 184, 17, 129],⟨areaIndex (0,2,8),true,(142581/500000)⟩⟩, .regular ⟨.polynomial 13,[193, 179, 192, 182, 9, 181, 145],⟨areaIndex (5,6,8),true,(105397/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 180, 157, 8, 33, 182, 135],⟨areaIndex (2,6,8),true,(143729/1000000)⟩⟩, .regular ⟨.polynomial 15,[150, 202, 193, 171, 37, 170, 127],⟨areaIndex (0,5,7),true,(130211/500000)⟩⟩,
   .regular ⟨.polynomial 16,[149, 203, 37, 171, 194, 170, 128],⟨areaIndex (0,7,8),true,(177159/1000000)⟩⟩, .regular ⟨.polynomial 46,[150, 11, 10, 172, 29, 171, 129],⟨areaIndex (1,7,8),true,(155951/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[151, 10, 15, 173, 160, 172, 130],⟨areaIndex (3,7,8),true,(104081/1000000)⟩⟩, .regular ⟨.polynomial 22,[24, 2, 158],⟨areaIndex (0,4,7),true,(9717/25000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 198, 155],⟨areaIndex (0,5,9),true,(223211/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 199, 154],⟨areaIndex (0,8,9),true,(363159/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 34, 155],⟨areaIndex (1,8,9),true,(344911/1000000)⟩⟩, .regular ⟨.polynomial 49,[180, 174, 4],⟨areaIndex (2,3,8),true,(290081/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(290081/1000000)⟩, ⟨areaIndex (1,8,9),true,(344911/1000000)⟩, ⟨areaIndex (0,8,9),true,(363159/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(223211/500000)⟩, ⟨areaIndex (0,4,7),true,(9717/25000)⟩, ⟨areaIndex (3,7,8),true,(104081/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(155951/1000000)⟩, ⟨areaIndex (0,7,8),true,(177159/1000000)⟩, ⟨areaIndex (0,5,7),true,(130211/500000)⟩,
   ⟨areaIndex (2,6,8),true,(143729/1000000)⟩, ⟨areaIndex (5,6,8),true,(105397/1000000)⟩, ⟨areaIndex (0,2,8),true,(142581/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 50,[179, 174, 12],⟨areaIndex (2,4,9),true,(19357/62500)⟩⟩, .regular ⟨.polynomial 31,[170, 168, 11],⟨areaIndex (3,5,6),true,(291397/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 165, 162],⟨areaIndex (4,5,7),true,(144137/500000)⟩⟩, .regular ⟨.polynomial 37,[19],⟨areaIndex (2,4,5),false,(334891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[36, 189, 207, 217, 211, 197, 17],⟨areaIndex (4,5,6),true,(153197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[155, 17, 207, 9, 222, 23, 201],⟨areaIndex (1,2,7),true,(31469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[156, 18, 208, 10, 103, 195],⟨areaIndex (1,7,9),true,(12001/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[157, 37, 9, 36, 224, 25, 203],⟨areaIndex (1,2,8),true,(11069/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[36, 165, 210, 15, 40, 161],⟨areaIndex (0,1,7),false,(13877/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[151, 4, 197, 201, 28, 25, 191],⟨areaIndex (2,3,6),true,(90659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[96, 173, 16, 200, 166, 1],⟨areaIndex (0,1,8),false,(85597/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[97, 174, 17, 201, 204, 8],⟨areaIndex (4,5,8),true,(25569/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(25569/250000)⟩, ⟨areaIndex (0,1,8),false,(85597/200000)⟩, ⟨areaIndex (2,3,6),true,(90659/250000)⟩,
   ⟨areaIndex (0,1,7),false,(13877/31250)⟩, ⟨areaIndex (1,2,8),true,(11069/50000)⟩, ⟨areaIndex (1,7,9),true,(12001/125000)⟩,
   ⟨areaIndex (1,2,7),true,(31469/250000)⟩, ⟨areaIndex (4,5,6),true,(153197/1000000)⟩, ⟨areaIndex (2,4,5),false,(334891/500000)⟩,
   ⟨areaIndex (4,5,7),true,(144137/500000)⟩, ⟨areaIndex (3,5,6),true,(291397/1000000)⟩, ⟨areaIndex (2,4,9),true,(19357/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[98, 175, 18, 202, 201, 24],⟨areaIndex (4,8,9),true,(128851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[154, 0, 14, 203, 228, 218],⟨areaIndex (0,4,8),true,(14817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[155, 1, 15, 204, 111, 164],⟨areaIndex (0,8,9),false,(618487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[100, 40, 38, 203, 162, 11, 194],⟨areaIndex (2,4,6),false,(644629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[155, 38, 195, 197, 12, 110],⟨areaIndex (4,5,7),false,(489813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[156, 39, 196, 198, 193, 15, 12],⟨areaIndex (5,6,7),true,(138027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 182, 27, 196, 154, 152],⟨areaIndex (2,8,9),false,(41859/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 176, 193, 194, 217, 204, 146],⟨areaIndex (1,6,7),true,(28087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 177, 194, 195, 36, 191, 190],⟨areaIndex (3,4,7),true,(145703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 181, 184, 9, 191, 36, 187],⟨areaIndex (3,8,9),true,(4257/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[114, 118, 9, 186, 229, 226, 25],⟨areaIndex (0,5,8),true,(27849/200000)⟩⟩, .regular ⟨.polynomial 53,[34, 9, 201],⟨areaIndex (0,2,4),true,(248349/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(248349/500000)⟩, ⟨areaIndex (0,5,8),true,(27849/200000)⟩, ⟨areaIndex (3,8,9),true,(4257/31250)⟩,
   ⟨areaIndex (3,4,7),true,(145703/1000000)⟩, ⟨areaIndex (1,6,7),true,(28087/250000)⟩, ⟨areaIndex (2,8,9),false,(41859/100000)⟩,
   ⟨areaIndex (5,6,7),true,(138027/1000000)⟩, ⟨areaIndex (4,5,7),false,(489813/1000000)⟩, ⟨areaIndex (2,4,6),false,(644629/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(618487/1000000)⟩, ⟨areaIndex (0,4,8),true,(14817/125000)⟩, ⟨areaIndex (4,8,9),true,(128851/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[18, 218, 205],⟨areaIndex (1,2,3),true,(77969/250000)⟩⟩, .regular ⟨.polynomial 0,[17, 215, 203],⟨areaIndex (1,2,4),true,(20369/50000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 19, 183],⟨areaIndex (1,8,9),true,(344959/1000000)⟩⟩, .regular ⟨.polynomial 2,[208, 206, 6],⟨areaIndex (2,3,4),true,(331703/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[197, 6, 186],⟨areaIndex (3,5,9),true,(20139/62500)⟩⟩, .regular ⟨.polynomial 45,[234, 186, 231, 16, 14],⟨areaIndex (4,7,9),true,(123729/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 32, 29, 242, 226, 16, 171],⟨areaIndex (0,2,8),true,(144719/500000)⟩⟩, .regular ⟨.polynomial 13,[235, 221, 234, 224, 8, 223, 187],⟨areaIndex (5,6,8),true,(52751/500000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 222, 199, 6, 32, 224, 177],⟨areaIndex (2,6,8),true,(18181/125000)⟩⟩, .regular ⟨.polynomial 15,[192, 9, 235, 213, 36, 212, 169],⟨areaIndex (0,5,7),true,(261421/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[191, 10, 36, 213, 236, 212, 170],⟨areaIndex (0,7,8),true,(177771/1000000)⟩⟩, .regular ⟨.polynomial 46,[192, 9, 8, 214, 28, 213, 171],⟨areaIndex (1,7,8),true,(158273/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(158273/1000000)⟩, ⟨areaIndex (0,7,8),true,(177771/1000000)⟩, ⟨areaIndex (0,5,7),true,(261421/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(18181/125000)⟩, ⟨areaIndex (5,6,8),true,(52751/500000)⟩, ⟨areaIndex (0,2,8),true,(144719/500000)⟩,
   ⟨areaIndex (4,7,9),true,(123729/1000000)⟩, ⟨areaIndex (3,5,9),true,(20139/62500)⟩, ⟨areaIndex (2,3,4),true,(331703/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(344959/1000000)⟩, ⟨areaIndex (1,2,4),true,(20369/50000)⟩, ⟨areaIndex (1,2,3),true,(77969/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[193, 8, 14, 215, 202, 214, 172],⟨areaIndex (3,7,8),true,(2093/20000)⟩⟩, .regular ⟨.polynomial 22,[23, 2, 200],⟨areaIndex (0,4,7),true,(389307/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 240, 197],⟨areaIndex (0,5,9),true,(447421/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 241, 196],⟨areaIndex (0,8,9),true,(363771/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 33, 197],⟨areaIndex (1,8,9),true,(347281/1000000)⟩⟩, .regular ⟨.polynomial 49,[222, 216, 4],⟨areaIndex (2,3,8),true,(5813/20000)⟩⟩,
   .regular ⟨.polynomial 50,[221, 216, 12],⟨areaIndex (2,4,9),true,(309729/1000000)⟩⟩, .regular ⟨.polynomial 31,[212, 210, 11],⟨areaIndex (3,5,6),true,(145751/500000)⟩⟩,
   .regular ⟨.polynomial 54,[19],⟨areaIndex (1,2,5),true,(77969/250000)⟩⟩, .regular ⟨.polynomial 37,[17],⟨areaIndex (2,4,5),false,(668297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[35, 231, 249, 259, 253, 239, 34],⟨areaIndex (4,5,6),true,(30641/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[197, 17, 249, 9, 264, 21, 243],⟨areaIndex (1,2,7),true,(63319/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(63319/500000)⟩, ⟨areaIndex (4,5,6),true,(30641/200000)⟩, ⟨areaIndex (2,4,5),false,(668297/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(77969/250000)⟩, ⟨areaIndex (3,5,6),true,(145751/500000)⟩, ⟨areaIndex (2,4,9),true,(309729/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5813/20000)⟩, ⟨areaIndex (1,8,9),true,(347281/1000000)⟩, ⟨areaIndex (0,8,9),true,(363771/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(447421/1000000)⟩, ⟨areaIndex (0,4,7),true,(389307/1000000)⟩, ⟨areaIndex (3,7,8),true,(2093/20000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[198, 18, 250, 10, 145, 237],⟨areaIndex (1,7,9),true,(96011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[199, 36, 9, 35, 266, 23, 245],⟨areaIndex (1,2,8),true,(224577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[35, 207, 252, 15, 39, 203],⟨areaIndex (0,1,7),false,(444047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[193, 4, 239, 243, 25, 6],⟨areaIndex (1,2,6),true,(2333/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[194, 5, 240, 244, 27, 24, 234],⟨areaIndex (2,3,6),true,(364027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[139, 216, 17, 243, 209, 2],⟨areaIndex (0,1,8),false,(427983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[140, 217, 18, 244, 243, 24],⟨areaIndex (4,8,9),true,(64427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[196, 0, 14, 245, 270, 260],⟨areaIndex (0,4,8),true,(118537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[197, 1, 15, 246, 153, 206],⟨areaIndex (0,8,9),false,(154621/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[198, 2, 16, 247, 198],⟨areaIndex (1,8,9),false,(125183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[143, 40, 38, 246, 205, 12, 237],⟨areaIndex (2,4,6),false,(322199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[198, 38, 238, 240, 13, 153],⟨areaIndex (4,5,7),false,(244423/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(244423/500000)⟩, ⟨areaIndex (2,4,6),false,(322199/500000)⟩, ⟨areaIndex (1,8,9),false,(125183/200000)⟩,
   ⟨areaIndex (0,8,9),false,(154621/250000)⟩, ⟨areaIndex (0,4,8),true,(118537/1000000)⟩, ⟨areaIndex (4,8,9),true,(64427/500000)⟩,
   ⟨areaIndex (0,1,8),false,(427983/1000000)⟩, ⟨areaIndex (2,3,6),true,(364027/1000000)⟩, ⟨areaIndex (1,2,6),true,(2333/25000)⟩,
   ⟨areaIndex (0,1,7),false,(444047/1000000)⟩, ⟨areaIndex (1,2,8),true,(224577/1000000)⟩, ⟨areaIndex (1,7,9),true,(96011/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[199, 39, 239, 241, 236, 16, 13],⟨areaIndex (5,6,7),true,(138047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 225, 28, 239, 197, 195],⟨areaIndex (2,8,9),false,(418561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 219, 236, 237, 10, 247, 189],⟨areaIndex (1,6,7),true,(5621/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 220, 237, 238, 35, 234, 233],⟨areaIndex (3,4,7),true,(146037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 224, 227, 52, 234, 35, 230],⟨areaIndex (3,8,9),true,(4269/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[157, 161, 10, 229, 272, 269, 26],⟨areaIndex (0,5,8),true,(8711/62500)⟩⟩,
   .support 55 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (20164/15625)⟩ [239, 9] ⟨areaIndex (0,2,9),true,(72643/500000)⟩, .regular ⟨.polynomial 53,[36, 11, 245],⟨areaIndex (0,2,4),true,(20039/40000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 262, 249],⟨areaIndex (1,2,3),true,(156319/500000)⟩⟩, .regular ⟨.polynomial 0,[19, 259, 247],⟨areaIndex (1,2,4),true,(410577/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[264, 21, 236],⟨areaIndex (1,3,9),true,(282011/1000000)⟩⟩, .regular ⟨.polynomial 39,[35, 22, 228],⟨areaIndex (1,8,9),true,(86821/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(86821/250000)⟩, ⟨areaIndex (1,3,9),true,(282011/1000000)⟩, ⟨areaIndex (1,2,4),true,(410577/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(156319/500000)⟩, ⟨areaIndex (0,2,4),true,(20039/40000)⟩, ⟨areaIndex (0,2,9),true,(72643/500000)⟩,
   ⟨areaIndex (0,5,8),true,(8711/62500)⟩, ⟨areaIndex (3,8,9),true,(4269/31250)⟩, ⟨areaIndex (3,4,7),true,(146037/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(5621/50000)⟩, ⟨areaIndex (2,8,9),false,(418561/1000000)⟩, ⟨areaIndex (5,6,7),true,(138047/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[253, 251, 8],⟨areaIndex (2,3,4),true,(332037/1000000)⟩⟩, .regular ⟨.polynomial 40,[242, 8, 231],⟨areaIndex (3,5,9),true,(20163/62500)⟩⟩,
   .regular ⟨.polynomial 57,[62, 19, 232],⟨areaIndex (4,5,9),true,(32413/100000)⟩⟩, .regular ⟨.polynomial 45,[280, 232, 277, 20, 18],⟨areaIndex (4,7,9),true,(12373/100000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 36, 33, 288, 272, 20, 217],⟨areaIndex (0,2,8),true,(29111/100000)⟩⟩, .regular ⟨.polynomial 13,[281, 267, 280, 270, 11, 269, 233],⟨areaIndex (5,6,8),true,(4221/40000)⟩⟩,
   .regular ⟨.polynomial 52,[25, 268, 245, 8, 36, 270, 223],⟨areaIndex (2,6,8),true,(36539/250000)⟩⟩, .regular ⟨.polynomial 15,[238, 11, 281, 259, 40, 258, 215],⟨areaIndex (0,5,7),true,(52481/200000)⟩⟩,
   .regular ⟨.polynomial 16,[237, 12, 40, 259, 282, 258, 216],⟨areaIndex (0,7,8),true,(44671/250000)⟩⟩, .regular ⟨.polynomial 46,[238, 11, 9, 260, 32, 259, 217],⟨areaIndex (1,7,8),true,(19913/125000)⟩⟩,
   .regular ⟨.polynomial 47,[239, 9, 17, 261, 248, 260, 218],⟨areaIndex (3,7,8),true,(6549/62500)⟩⟩, .regular ⟨.polynomial 58,[6, 27, 261],⟨areaIndex (0,2,4),true,(502647/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(502647/1000000)⟩, ⟨areaIndex (3,7,8),true,(6549/62500)⟩, ⟨areaIndex (1,7,8),true,(19913/125000)⟩,
   ⟨areaIndex (0,7,8),true,(44671/250000)⟩, ⟨areaIndex (0,5,7),true,(52481/200000)⟩, ⟨areaIndex (2,6,8),true,(36539/250000)⟩,
   ⟨areaIndex (5,6,8),true,(4221/40000)⟩, ⟨areaIndex (0,2,8),true,(29111/100000)⟩, ⟨areaIndex (4,7,9),true,(12373/100000)⟩,
   ⟨areaIndex (4,5,9),true,(32413/100000)⟩, ⟨areaIndex (3,5,9),true,(20163/62500)⟩, ⟨areaIndex (2,3,4),true,(332037/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[28, 3, 247],⟨areaIndex (0,4,7),true,(390221/1000000)⟩⟩, .regular ⟨.polynomial 59,[235, 287, 9],⟨areaIndex (0,4,7),false,(652433/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 288, 245],⟨areaIndex (0,5,9),true,(89681/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 289, 244],⟨areaIndex (0,8,9),true,(91171/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 39, 245],⟨areaIndex (1,8,9),true,(69663/200000)⟩⟩, .regular ⟨.polynomial 49,[270, 264, 6],⟨areaIndex (2,3,8),true,(9087/31250)⟩⟩,
   .regular ⟨.polynomial 50,[269, 264, 14],⟨areaIndex (2,4,9),true,(30973/100000)⟩⟩, .regular ⟨.polynomial 31,[260, 258, 13],⟨areaIndex (3,5,6),true,(11661/40000)⟩⟩,
   .regular ⟨.polynomial 54,[23],⟨areaIndex (1,2,5),true,(156319/500000)⟩⟩, .regular ⟨.polynomial 37,[20],⟨areaIndex (2,4,5),false,(667963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[244, 18, 296, 9, 311, 24, 290],⟨areaIndex (1,2,7),true,(6349/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[245, 40, 7, 39, 312, 25, 291],⟨areaIndex (1,2,8),true,(226249/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(226249/1000000)⟩, ⟨areaIndex (1,2,7),true,(6349/50000)⟩, ⟨areaIndex (2,4,5),false,(667963/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(156319/500000)⟩, ⟨areaIndex (3,5,6),true,(11661/40000)⟩, ⟨areaIndex (2,4,9),true,(30973/100000)⟩,
   ⟨areaIndex (2,3,8),true,(9087/31250)⟩, ⟨areaIndex (1,8,9),true,(69663/200000)⟩, ⟨areaIndex (0,8,9),true,(91171/250000)⟩,
   ⟨areaIndex (0,5,9),true,(89681/200000)⟩, ⟨areaIndex (0,4,7),false,(652433/1000000)⟩, ⟨areaIndex (0,4,7),true,(390221/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[238, 49, 284, 288, 26, 3],⟨areaIndex (1,2,6),true,(46917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[239, 50, 285, 289, 28, 24, 279],⟨areaIndex (2,3,6),true,(72927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[183, 37, 35, 286, 245, 4, 277],⟨areaIndex (2,4,6),false,(40271/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[238, 35, 278, 280, 5, 193],⟨areaIndex (4,5,7),false,(122157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[239, 36, 279, 281, 276, 8, 53],⟨areaIndex (5,6,7),true,(138051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 265, 22, 279, 237, 235],⟨areaIndex (2,8,9),false,(418553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 259, 276, 277, 5, 287, 229],⟨areaIndex (1,6,7),true,(22507/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 260, 277, 278, 30, 274, 273],⟨areaIndex (3,4,7),true,(2283/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 264, 267, 92, 274, 30, 270],⟨areaIndex (3,8,9),true,(136701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[197, 201, 50, 269, 312, 309, 18],⟨areaIndex (0,5,8),true,(27901/200000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 300, 287],⟨areaIndex (1,2,3),true,(15649/50000)⟩⟩, .regular ⟨.polynomial 0,[11, 297, 285],⟨areaIndex (1,2,4),true,(412249/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(412249/1000000)⟩, ⟨areaIndex (1,2,3),true,(15649/50000)⟩, ⟨areaIndex (0,5,8),true,(27901/200000)⟩,
   ⟨areaIndex (3,8,9),true,(136701/1000000)⟩, ⟨areaIndex (3,4,7),true,(2283/15625)⟩, ⟨areaIndex (1,6,7),true,(22507/200000)⟩,
   ⟨areaIndex (2,8,9),false,(418553/1000000)⟩, ⟨areaIndex (5,6,7),true,(138051/1000000)⟩, ⟨areaIndex (4,5,7),false,(122157/250000)⟩,
   ⟨areaIndex (2,4,6),false,(40271/62500)⟩, ⟨areaIndex (2,3,6),true,(72927/200000)⟩, ⟨areaIndex (1,2,6),true,(46917/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 2,[289, 287, 4],⟨areaIndex (2,3,4),true,(20757/62500)⟩⟩, .regular ⟨.polynomial 40,[278, 4, 267],⟨areaIndex (3,5,9),true,(322701/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 22, 19, 322, 306, 54, 251],⟨areaIndex (0,2,8),true,(18267/62500)⟩⟩, .regular ⟨.polynomial 13,[315, 301, 314, 304, 5, 303, 267],⟨areaIndex (5,6,8),true,(26387/250000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 302, 279, 4, 22, 304, 257],⟨areaIndex (2,6,8),true,(146487/1000000)⟩⟩, .regular ⟨.polynomial 15,[272, 29, 315, 293, 26, 292, 249],⟨areaIndex (0,5,7),true,(262901/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[271, 30, 26, 293, 316, 292, 250],⟨areaIndex (0,7,8),true,(89583/500000)⟩⟩, .regular ⟨.polynomial 46,[272, 7, 26, 294, 66, 293, 251],⟨areaIndex (1,7,8),true,(2497/15625)⟩⟩,
   .regular ⟨.polynomial 47,[273, 7, 11, 295, 282, 294, 252],⟨areaIndex (3,7,8),true,(20963/200000)⟩⟩, .regular ⟨.polynomial 58,[6, 61, 295],⟨areaIndex (0,2,4),true,(503809/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 3, 281],⟨areaIndex (0,4,7),true,(390703/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 321, 278],⟨areaIndex (0,5,9),true,(448901/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(448901/1000000)⟩, ⟨areaIndex (0,4,7),true,(390703/1000000)⟩, ⟨areaIndex (0,2,4),true,(503809/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20963/200000)⟩, ⟨areaIndex (1,7,8),true,(2497/15625)⟩, ⟨areaIndex (0,7,8),true,(89583/500000)⟩,
   ⟨areaIndex (0,5,7),true,(262901/1000000)⟩, ⟨areaIndex (2,6,8),true,(146487/1000000)⟩, ⟨areaIndex (5,6,8),true,(26387/250000)⟩,
   ⟨areaIndex (0,2,8),true,(18267/62500)⟩, ⟨areaIndex (3,5,9),true,(322701/1000000)⟩, ⟨areaIndex (2,3,4),true,(20757/62500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[5, 322, 277],⟨areaIndex (0,8,9),true,(182583/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 72, 278],⟨areaIndex (1,8,9),true,(348819/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[303, 297, 5],⟨areaIndex (2,3,8),true,(58163/200000)⟩⟩, .regular ⟨.polynomial 31,[292, 290, 11],⟨areaIndex (3,5,6),true,(72887/250000)⟩⟩,
   .regular ⟨.polynomial 54,[17],⟨areaIndex (1,2,5),true,(15649/50000)⟩⟩, .regular ⟨.polynomial 37,[16],⟨areaIndex (2,4,5),false,(41743/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[276, 50, 328, 7, 343, 18, 322],⟨areaIndex (1,2,7),true,(127159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[277, 72, 6, 71, 344, 19, 323],⟨areaIndex (1,2,8),true,(227127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[270, 81, 316, 320, 20, 3],⟨areaIndex (1,2,6),true,(18819/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[271, 82, 317, 321, 22, 20, 311],⟨areaIndex (2,3,6),true,(182449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[215, 29, 27, 318, 277, 4, 309],⟨areaIndex (2,4,6),false,(161077/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[270, 27, 310, 312, 5, 225],⟨areaIndex (4,5,7),false,(488579/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(488579/1000000)⟩, ⟨areaIndex (2,4,6),false,(161077/250000)⟩, ⟨areaIndex (2,3,6),true,(182449/500000)⟩,
   ⟨areaIndex (1,2,6),true,(18819/200000)⟩, ⟨areaIndex (1,2,8),true,(227127/1000000)⟩, ⟨areaIndex (1,2,7),true,(127159/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(41743/62500)⟩, ⟨areaIndex (1,2,5),true,(15649/50000)⟩, ⟨areaIndex (3,5,6),true,(72887/250000)⟩,
   ⟨areaIndex (2,3,8),true,(58163/200000)⟩, ⟨areaIndex (1,8,9),true,(348819/1000000)⟩, ⟨areaIndex (0,8,9),true,(182583/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[271, 28, 311, 313, 308, 8, 85],⟨areaIndex (5,6,7),true,(27611/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 297, 20, 311, 269, 267],⟨areaIndex (2,8,9),false,(8371/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 291, 308, 309, 5, 319, 261],⟨areaIndex (1,6,7),true,(112593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 292, 309, 310, 26, 306, 305],⟨areaIndex (3,4,7),true,(146129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 296, 299, 124, 306, 26, 302],⟨areaIndex (3,8,9),true,(136723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[229, 233, 82, 301, 344, 341, 17],⟨areaIndex (0,5,8),true,(13957/100000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 332, 319],⟨areaIndex (1,2,3),true,(313159/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 329, 317],⟨areaIndex (1,2,4),true,(413127/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[321, 319, 4],⟨areaIndex (2,3,4),true,(332129/1000000)⟩⟩, .regular ⟨.polynomial 40,[310, 4, 299],⟨areaIndex (3,5,9),true,(322723/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[2, 330, 17, 334, 284],⟨areaIndex (1,2,6),true,(94209/1000000)⟩⟩, .regular ⟨.polynomial 51,[3, 22, 52, 355, 339, 87, 284],⟨areaIndex (0,2,8),true,(73221/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(73221/250000)⟩, ⟨areaIndex (1,2,6),true,(94209/1000000)⟩, ⟨areaIndex (3,5,9),true,(322723/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(332129/1000000)⟩, ⟨areaIndex (1,2,4),true,(413127/1000000)⟩, ⟨areaIndex (1,2,3),true,(313159/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13957/100000)⟩, ⟨areaIndex (3,8,9),true,(136723/1000000)⟩, ⟨areaIndex (3,4,7),true,(146129/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(112593/1000000)⟩, ⟨areaIndex (2,8,9),false,(8371/20000)⟩, ⟨areaIndex (5,6,7),true,(27611/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 13,[348, 334, 347, 337, 6, 336, 300],⟨areaIndex (5,6,8),true,(105559/1000000)⟩⟩, .regular ⟨.polynomial 52,[15, 335, 312, 5, 22, 337, 290],⟨areaIndex (2,6,8),true,(18331/125000)⟩⟩,
   .regular ⟨.polynomial 61,[5, 334, 318, 3, 328, 338, 20],⟨areaIndex (1,3,6),true,(156001/1000000)⟩⟩, .regular ⟨.polynomial 15,[306, 29, 349, 327, 27, 326, 283],⟨areaIndex (0,5,7),true,(26321/100000)⟩⟩,
   .regular ⟨.polynomial 16,[305, 30, 27, 327, 350, 326, 284],⟨areaIndex (0,7,8),true,(179473/1000000)⟩⟩, .regular ⟨.polynomial 46,[306, 9, 27, 328, 100, 327, 285],⟨areaIndex (1,7,8),true,(80033/500000)⟩⟩,
   .regular ⟨.polynomial 47,[307, 9, 13, 329, 316, 328, 286],⟨areaIndex (3,7,8),true,(104823/1000000)⟩⟩, .regular ⟨.polynomial 62,[364, 360, 4],⟨areaIndex (0,1,3),true,(342001/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 96, 330],⟨areaIndex (0,2,4),true,(504421/1000000)⟩⟩, .regular ⟨.polynomial 22,[97, 4, 316],⟨areaIndex (0,4,7),true,(39101/100000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 356, 313],⟨areaIndex (0,5,9),true,(44921/100000)⟩⟩, .regular ⟨.polynomial 25,[6, 357, 312],⟨areaIndex (0,8,9),true,(365473/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(365473/1000000)⟩, ⟨areaIndex (0,5,9),true,(44921/100000)⟩, ⟨areaIndex (0,4,7),true,(39101/100000)⟩,
   ⟨areaIndex (0,2,4),true,(504421/1000000)⟩, ⟨areaIndex (0,1,3),true,(342001/1000000)⟩, ⟨areaIndex (3,7,8),true,(104823/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(80033/500000)⟩, ⟨areaIndex (0,7,8),true,(179473/1000000)⟩, ⟨areaIndex (0,5,7),true,(26321/100000)⟩,
   ⟨areaIndex (1,3,6),true,(156001/1000000)⟩, ⟨areaIndex (2,6,8),true,(18331/125000)⟩, ⟨areaIndex (5,6,8),true,(105559/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[6, 107, 313],⟨areaIndex (1,8,9),true,(349077/1000000)⟩⟩, .regular ⟨.polynomial 49,[338, 332, 6],⟨areaIndex (2,3,8),true,(290823/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[327, 325, 13],⟨areaIndex (3,5,6),true,(291559/1000000)⟩⟩, .regular ⟨.polynomial 54,[20],⟨areaIndex (1,2,5),true,(313159/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19],⟨areaIndex (2,4,5),false,(667871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[311, 85, 363, 7, 378, 21, 357],⟨areaIndex (1,2,7),true,(127253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[312, 107, 6, 106, 379, 22, 358],⟨areaIndex (1,2,8),true,(227609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[305, 116, 351, 355, 23, 3],⟨areaIndex (1,2,6),true,(11779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[306, 117, 352, 356, 25, 23, 346],⟨areaIndex (2,3,6),true,(45629/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[250, 32, 30, 353, 312, 4, 344],⟨areaIndex (2,4,6),false,(644297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[305, 30, 345, 347, 5, 260],⟨areaIndex (4,5,7),false,(61071/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[306, 31, 346, 348, 343, 8, 120],⟨areaIndex (5,6,7),true,(138057/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(138057/1000000)⟩, ⟨areaIndex (4,5,7),false,(61071/125000)⟩, ⟨areaIndex (2,4,6),false,(644297/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(45629/125000)⟩, ⟨areaIndex (1,2,6),true,(11779/125000)⟩, ⟨areaIndex (1,2,8),true,(227609/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127253/1000000)⟩, ⟨areaIndex (2,4,5),false,(667871/1000000)⟩, ⟨areaIndex (1,2,5),true,(313159/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(291559/1000000)⟩, ⟨areaIndex (2,3,8),true,(290823/1000000)⟩, ⟨areaIndex (1,8,9),true,(349077/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[306, 17, 343, 349, 385, 16, 380],⟨areaIndex (0,1,7),true,(6809/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[3, 333, 23, 347, 305, 303],⟨areaIndex (2,8,9),false,(418549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 327, 344, 345, 6, 355, 297],⟨areaIndex (1,6,7),true,(7039/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 328, 345, 346, 30, 342, 341],⟨areaIndex (3,4,7),true,(146133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 332, 335, 160, 342, 30, 338],⟨areaIndex (3,8,9),true,(17091/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[265, 269, 118, 337, 380, 377, 18],⟨areaIndex (0,5,8),true,(13961/100000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 368, 355],⟨areaIndex (1,2,3),true,(313253/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 365, 353],⟨areaIndex (1,2,4),true,(413609/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[357, 355, 4],⟨areaIndex (2,3,4),true,(332133/1000000)⟩⟩, .regular ⟨.polynomial 40,[346, 4, 335],⟨areaIndex (3,5,9),true,(40341/125000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 22, 87, 390, 374, 122, 319],⟨areaIndex (0,2,8),true,(146621/500000)⟩⟩, .regular ⟨.polynomial 13,[383, 369, 382, 372, 5, 371, 335],⟨areaIndex (5,6,8),true,(52783/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(52783/500000)⟩, ⟨areaIndex (0,2,8),true,(146621/500000)⟩, ⟨areaIndex (3,5,9),true,(40341/125000)⟩,
   ⟨areaIndex (2,3,4),true,(332133/1000000)⟩, ⟨areaIndex (1,2,4),true,(413609/1000000)⟩, ⟨areaIndex (1,2,3),true,(313253/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13961/100000)⟩, ⟨areaIndex (3,8,9),true,(17091/125000)⟩, ⟨areaIndex (3,4,7),true,(146133/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(7039/62500)⟩, ⟨areaIndex (2,8,9),false,(418549/1000000)⟩, ⟨areaIndex (0,1,7),true,(6809/40000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[15, 370, 347, 4, 22, 372, 325],⟨areaIndex (2,6,8),true,(73367/500000)⟩⟩, .regular ⟨.polynomial 15,[340, 28, 383, 361, 26, 360, 317],⟨areaIndex (0,5,7),true,(131691/500000)⟩⟩,
   .regular ⟨.polynomial 16,[339, 29, 26, 361, 384, 360, 318],⟨areaIndex (0,7,8),true,(44911/250000)⟩⟩, .regular ⟨.polynomial 46,[340, 7, 26, 362, 134, 361, 319],⟨areaIndex (1,7,8),true,(40051/250000)⟩⟩,
   .regular ⟨.polynomial 47,[341, 7, 11, 363, 350, 362, 320],⟨areaIndex (3,7,8),true,(13103/125000)⟩⟩, .regular ⟨.polynomial 58,[6, 129, 363],⟨areaIndex (0,2,4),true,(504779/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[130, 3, 349],⟨areaIndex (0,4,7),true,(391181/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 389, 346],⟨areaIndex (0,5,9),true,(224691/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 390, 345],⟨areaIndex (0,8,9),true,(91411/250000)⟩⟩, .regular ⟨.polynomial 28,[5, 140, 346],⟨areaIndex (1,8,9),true,(69843/200000)⟩⟩,
   .regular ⟨.polynomial 49,[371, 365, 5],⟨areaIndex (2,3,8),true,(36353/125000)⟩⟩, .regular ⟨.polynomial 31,[360, 358, 11],⟨areaIndex (3,5,6),true,(145783/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(145783/500000)⟩, ⟨areaIndex (2,3,8),true,(36353/125000)⟩, ⟨areaIndex (1,8,9),true,(69843/200000)⟩,
   ⟨areaIndex (0,8,9),true,(91411/250000)⟩, ⟨areaIndex (0,5,9),true,(224691/500000)⟩, ⟨areaIndex (0,4,7),true,(391181/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(504779/1000000)⟩, ⟨areaIndex (3,7,8),true,(13103/125000)⟩, ⟨areaIndex (1,7,8),true,(40051/250000)⟩,
   ⟨areaIndex (0,7,8),true,(44911/250000)⟩, ⟨areaIndex (0,5,7),true,(131691/500000)⟩, ⟨areaIndex (2,6,8),true,(73367/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[17],⟨areaIndex (1,2,5),true,(313253/1000000)⟩⟩, .regular ⟨.polynomial 37,[16],⟨areaIndex (2,4,5),false,(667867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[344, 118, 396, 7, 411, 18, 390],⟨areaIndex (1,2,7),true,(25461/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[345, 140, 6, 139, 412, 19, 391],⟨areaIndex (1,2,8),true,(1823/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[338, 149, 384, 388, 20, 3],⟨areaIndex (1,2,6),true,(94307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[339, 150, 385, 389, 22, 20, 379],⟨areaIndex (2,3,6),true,(365103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[284, 361, 14, 388, 29, 112],⟨areaIndex (0,7,8),false,(83999/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[284, 31, 28, 387, 346, 5, 378],⟨areaIndex (2,4,6),false,(161073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[339, 28, 379, 381, 6, 294],⟨areaIndex (4,5,7),false,(97713/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[340, 29, 380, 382, 377, 9, 154],⟨areaIndex (5,6,7),true,(69029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 366, 21, 380, 338, 336],⟨areaIndex (2,8,9),false,(104637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 360, 377, 378, 6, 388, 330],⟨areaIndex (1,6,7),true,(352/3125)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(352/3125)⟩, ⟨areaIndex (2,8,9),false,(104637/250000)⟩, ⟨areaIndex (5,6,7),true,(69029/500000)⟩,
   ⟨areaIndex (4,5,7),false,(97713/200000)⟩, ⟨areaIndex (2,4,6),false,(161073/250000)⟩, ⟨areaIndex (0,7,8),false,(83999/200000)⟩,
   ⟨areaIndex (2,3,6),true,(365103/1000000)⟩, ⟨areaIndex (1,2,6),true,(94307/1000000)⟩, ⟨areaIndex (1,2,8),true,(1823/8000)⟩,
   ⟨areaIndex (1,2,7),true,(25461/200000)⟩, ⟨areaIndex (2,4,5),false,(667867/1000000)⟩, ⟨areaIndex (1,2,5),true,(313253/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 361, 378, 379, 27, 375, 374],⟨areaIndex (3,4,7),true,(73067/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[4, 365, 368, 193, 347, 290],⟨areaIndex (1,5,8),false,(292611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[5, 366, 369, 194, 378, 278],⟨areaIndex (3,5,8),false,(338357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 367, 370, 195, 377, 29, 373],⟨areaIndex (3,8,9),true,(136729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 368, 371, 196, 7],⟨areaIndex (4,5,8),false,(60513/200000)⟩⟩, .regular ⟨.polynomial 38,[14, 403, 390],⟨areaIndex (1,2,3),true,(62661/200000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 400, 388],⟨areaIndex (1,2,4),true,(3311/8000)⟩⟩, .regular ⟨.polynomial 2,[392, 390, 6],⟨areaIndex (2,3,4),true,(166067/500000)⟩⟩,
   .regular ⟨.polynomial 40,[381, 4, 370],⟨areaIndex (3,5,9),true,(322729/1000000)⟩⟩, .regular ⟨.polynomial 60,[2, 401, 20, 405, 355],⟨areaIndex (1,2,6),true,(47171/500000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 25, 123, 426, 410, 158, 355],⟨areaIndex (0,2,8),true,(917/3125)⟩⟩, .regular ⟨.polynomial 52,[17, 405, 382, 4, 24, 407, 360],⟨areaIndex (2,6,8),true,(7339/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(7339/50000)⟩, ⟨areaIndex (0,2,8),true,(917/3125)⟩, ⟨areaIndex (1,2,6),true,(47171/500000)⟩,
   ⟨areaIndex (3,5,9),true,(322729/1000000)⟩, ⟨areaIndex (2,3,4),true,(166067/500000)⟩, ⟨areaIndex (1,2,4),true,(3311/8000)⟩,
   ⟨areaIndex (1,2,3),true,(62661/200000)⟩, ⟨areaIndex (4,5,8),false,(60513/200000)⟩, ⟨areaIndex (3,8,9),true,(136729/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(338357/1000000)⟩, ⟨areaIndex (1,5,8),false,(292611/500000)⟩, ⟨areaIndex (3,4,7),true,(73067/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 61,[4, 404, 388, 2, 398, 408, 22],⟨areaIndex (1,3,6),true,(6241/40000)⟩⟩, .regular ⟨.polynomial 15,[376, 31, 419, 397, 29, 396, 353],⟨areaIndex (0,5,7),true,(263481/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[375, 32, 29, 397, 420, 396, 354],⟨areaIndex (0,7,8),true,(179743/1000000)⟩⟩, .regular ⟨.polynomial 46,[376, 8, 29, 398, 170, 397, 355],⟨areaIndex (1,7,8),true,(4007/25000)⟩⟩,
   .regular ⟨.polynomial 62,[433, 429, 3],⟨areaIndex (0,1,3),true,(13681/40000)⟩⟩, .regular ⟨.polynomial 58,[6, 165, 399],⟨areaIndex (0,2,4),true,(504977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[166, 3, 385],⟨areaIndex (0,4,7),true,(4891/12500)⟩⟩, .regular ⟨.polynomial 24,[5, 425, 382],⟨areaIndex (0,5,9),true,(449481/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 426, 381],⟨areaIndex (0,8,9),true,(365743/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 176, 382],⟨areaIndex (1,8,9),true,(349291/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[25, 296, 385],⟨areaIndex (4,5,9),false,(11004/15625)⟩⟩, .regular ⟨.polynomial 54,[17],⟨areaIndex (1,2,5),true,(62661/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(62661/200000)⟩, ⟨areaIndex (4,5,9),false,(11004/15625)⟩, ⟨areaIndex (1,8,9),true,(349291/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(365743/1000000)⟩, ⟨areaIndex (0,5,9),true,(449481/1000000)⟩, ⟨areaIndex (0,4,7),true,(4891/12500)⟩,
   ⟨areaIndex (0,2,4),true,(504977/1000000)⟩, ⟨areaIndex (0,1,3),true,(13681/40000)⟩, ⟨areaIndex (1,7,8),true,(4007/25000)⟩,
   ⟨areaIndex (0,7,8),true,(179743/1000000)⟩, ⟨areaIndex (0,5,7),true,(263481/1000000)⟩, ⟨areaIndex (1,3,6),true,(6241/40000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 37,[16],⟨areaIndex (2,4,5),false,(333933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[379, 153, 431, 6, 446, 18, 425],⟨areaIndex (1,2,7),true,(127333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[380, 175, 5, 174, 447, 19, 426],⟨areaIndex (1,2,8),true,(28503/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,5,9, true⟩,[317, 394, 11, 421, 418, 4, 390],⟨areaIndex (5,8,9),false,(358297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[317, 30, 28, 420, 379, 3, 411],⟨areaIndex (2,4,6),false,(64429/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,5, false⟩,[0, 397, 17, 411, 4, 409],⟨areaIndex (2,5,8),false,(115409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[326, 330, 179, 398, 441, 438, 10],⟨areaIndex (0,5,8),true,(27929/200000)⟩⟩, .regular ⟨.polynomial 64,[443, 0, 404],⟨areaIndex (0,3,5),true,(65129/200000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 430, 417],⟨areaIndex (1,2,3),true,(313333/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 427, 415],⟨areaIndex (1,2,4),true,(51753/125000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 426, 10, 430, 380],⟨areaIndex (1,2,6),true,(2949/31250)⟩⟩, .regular ⟨.polynomial 51,[1, 14, 148, 451, 435, 183, 380],⟨areaIndex (0,2,8),true,(18347/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(18347/62500)⟩, ⟨areaIndex (1,2,6),true,(2949/31250)⟩, ⟨areaIndex (1,2,4),true,(51753/125000)⟩,
   ⟨areaIndex (1,2,3),true,(313333/1000000)⟩, ⟨areaIndex (0,3,5),true,(65129/200000)⟩, ⟨areaIndex (0,5,8),true,(27929/200000)⟩,
   ⟨areaIndex (2,5,8),false,(115409/250000)⟩, ⟨areaIndex (2,4,6),false,(64429/100000)⟩, ⟨areaIndex (5,8,9),false,(358297/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(28503/125000)⟩, ⟨areaIndex (1,2,7),true,(127333/1000000)⟩, ⟨areaIndex (2,4,5),false,(333933/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 13,[444, 430, 443, 433, 5, 432, 396],⟨areaIndex (5,6,8),true,(105573/1000000)⟩⟩, .regular ⟨.polynomial 65,[399, 3, 414, 434, 342, 431, 382],⟨areaIndex (2,5,8),true,(51641/250000)⟩⟩,
   .regular ⟨.polynomial 61,[30, 430, 414, 3, 424, 434, 13],⟨areaIndex (1,3,6),true,(156029/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 421, 451, 5, 455, 31, 395],⟨areaIndex (1,3,8),true,(190453/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[401, 22, 19, 423, 446, 422, 380],⟨areaIndex (0,7,8),true,(89899/500000)⟩⟩, .regular ⟨.polynomial 46,[402, 7, 19, 424, 196, 423, 381],⟨areaIndex (1,7,8),true,(80161/500000)⟩⟩,
   .regular ⟨.polynomial 62,[459, 455, 3],⟨areaIndex (0,1,3),true,(342029/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 191, 425],⟨areaIndex (0,2,4),true,(505089/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[192, 3, 411],⟨areaIndex (0,4,7),true,(78267/200000)⟩⟩, .regular ⟨.polynomial 25,[4, 451, 406],⟨areaIndex (0,8,9),true,(182899/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 440, 421],⟨areaIndex (1,3,4),true,(376453/1000000)⟩⟩, .regular ⟨.polynomial 66,[441, 5, 414],⟨areaIndex (1,4,7),true,(173161/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(173161/500000)⟩, ⟨areaIndex (1,3,4),true,(376453/1000000)⟩, ⟨areaIndex (0,8,9),true,(182899/500000)⟩,
   ⟨areaIndex (0,4,7),true,(78267/200000)⟩, ⟨areaIndex (0,2,4),true,(505089/1000000)⟩, ⟨areaIndex (0,1,3),true,(342029/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(80161/500000)⟩, ⟨areaIndex (0,7,8),true,(89899/500000)⟩, ⟨areaIndex (1,3,8),true,(190453/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(156029/1000000)⟩, ⟨areaIndex (2,5,8),true,(51641/250000)⟩, ⟨areaIndex (5,6,8),true,(105573/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 67,[440, 437, 11],⟨areaIndex (1,5,8),true,(291573/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 204, 410],⟨areaIndex (1,8,9),true,(349333/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17],⟨areaIndex (1,2,5),true,(313333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[405, 179, 457, 6, 472, 17, 451],⟨areaIndex (1,2,7),true,(127349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[406, 201, 6, 200, 473, 18, 452],⟨areaIndex (1,2,8),true,(228107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[407, 202, 7, 201, 407],⟨areaIndex (4,8,9),false,(96207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[394, 182, 432, 437, 3, 451, 445],⟨areaIndex (1,5,7),true,(196603/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(196603/500000)⟩, ⟨areaIndex (4,8,9),false,(96207/250000)⟩, ⟨areaIndex (1,2,8),true,(228107/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127349/1000000)⟩, ⟨areaIndex (1,2,5),true,(313333/1000000)⟩, ⟨areaIndex (1,8,9),true,(349333/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(291573/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(342029/1000000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,4),false,(522759355271/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,8),false,(427983/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(30563/200000)⟩, ⟨areaIndex (0,1,9),false,(27149324941/50000000000)⟩, ⟨areaIndex (0,2,4),true,(505089/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(18347/62500)⟩, ⟨areaIndex (0,2,8),false,(159539/250000)⟩, ⟨areaIndex (0,2,9),true,(72643/500000)⟩,
   ⟨areaIndex (0,2,9),false,(32101784999/62500000000)⟩, ⟨areaIndex (0,3,5),true,(65129/200000)⟩, ⟨areaIndex (0,4,8),true,(118537/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(6790331133/7812500000)⟩, ⟨areaIndex (0,7,8),true,(89899/500000)⟩, ⟨areaIndex (0,7,8),false,(83999/200000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(182899/500000)⟩, ⟨areaIndex (0,8,9),false,(154621/250000)⟩,
   ⟨areaIndex (1,2,3),true,(313333/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(51753/125000)⟩,
   ⟨areaIndex (1,2,4),false,(385641/500000)⟩, ⟨areaIndex (1,2,7),true,(127349/1000000)⟩, ⟨areaIndex (1,2,8),true,(228107/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(186065226603/500000000000)⟩, ⟨areaIndex (1,3,4),true,(376453/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),false,(197948513/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),false,(224777/500000)⟩, ⟨areaIndex (1,3,9),true,(282011/1000000)⟩, ⟨areaIndex (1,3,9),false,(5597490037/8000000000)⟩,
   ⟨areaIndex (1,4,5),true,(180394652121/500000000000)⟩, ⟨areaIndex (1,4,7),true,(173161/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),false,(16955375477/20000000000)⟩, ⟨areaIndex (1,5,7),true,(196603/500000)⟩, ⟨areaIndex (1,5,7),false,(90583/125000)⟩,
   ⟨areaIndex (1,5,8),true,(291573/1000000)⟩, ⟨areaIndex (1,5,8),false,(292611/500000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(80161/500000)⟩, ⟨areaIndex (1,8,9),true,(349333/1000000)⟩, ⟨areaIndex (1,8,9),false,(125183/200000)⟩,
   ⟨areaIndex (2,3,4),true,(166067/500000)⟩, ⟨areaIndex (2,3,4),false,(534099649/1000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(458097/1000000)⟩, ⟨areaIndex (2,4,5),false,(333933/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(30973/100000)⟩,
   ⟨areaIndex (2,4,9),false,(498479701081/1000000000000)⟩, ⟨areaIndex (2,5,8),true,(51641/250000)⟩, ⟨areaIndex (2,5,8),false,(115409/250000)⟩,
   ⟨areaIndex (2,5,9),true,(24163/62500)⟩, ⟨areaIndex (2,5,9),false,(179875928983/250000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,8,9),false,(104637/250000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(73067/500000)⟩,
   ⟨areaIndex (3,4,7),false,(3481/10000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(338357/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(322729/1000000)⟩, ⟨areaIndex (3,5,9),false,(800725517/1000000000)⟩, ⟨areaIndex (3,8,9),true,(136729/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(60513/200000)⟩, ⟨areaIndex (4,5,9),true,(32413/100000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(12373/100000)⟩, ⟨areaIndex (4,8,9),true,(64427/500000)⟩, ⟨areaIndex (4,8,9),false,(96207/250000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(358297/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage2
