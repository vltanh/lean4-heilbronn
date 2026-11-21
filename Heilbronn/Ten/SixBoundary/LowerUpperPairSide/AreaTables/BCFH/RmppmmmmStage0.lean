module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61477/500000),(543813/1000000)), ((106037/1000000),(160467/500000)), ((299111/500000),(21557/25000)), ((606293/1000000),(9977/12500)), ((299111/500000),(21557/25000)), ((606273/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((367993/1000000),(11366/15625)), ((32463/250000),(112691/250000)), ((138691/500000),(162577/250000)), ((349579/500000),(2788/3125)), ((776503/1000000),(1)), ((122959/1000000),(565003/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(75023745089/125000000000)⟩, ⟨areaIndex (4,5,9),false,(10130987449/12500000000)⟩, ⟨areaIndex (3,5,9),false,(9003895431/12500000000)⟩,
   ⟨areaIndex (3,4,5),false,(393707/1000000)⟩, ⟨areaIndex (2,5,8),false,(160194706111/250000000000)⟩, ⟨areaIndex (2,4,5),false,(21557/25000)⟩,
   ⟨areaIndex (2,3,5),false,(5495342947/6250000000)⟩, ⟨areaIndex (1,4,9),false,(166688884917/200000000000)⟩, ⟨areaIndex (1,3,9),false,(603604711563/1000000000000)⟩,
   ⟨areaIndex (1,2,8),false,(527101371/781250000)⟩, ⟨areaIndex (1,2,7),false,(85221779913/250000000000)⟩, ⟨areaIndex (1,2,4),false,(756243/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(7545036411/12500000000)⟩, ⟨areaIndex (0,4,9),false,(87704300889/100000000000)⟩, ⟨areaIndex (0,4,5),false,(9453240311/12500000000)⟩,
   ⟨areaIndex (0,3,9),false,(675201/1000000)⟩, ⟨areaIndex (0,2,8),false,(92903614939/125000000000)⟩, ⟨areaIndex (0,2,4),false,(21557/25000)⟩,
   ⟨areaIndex (0,1,4),false,(307662496149/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(7775817993/50000000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(642875731/6250000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(56201294889/250000000000)⟩, ⟨areaIndex (2,3,5),true,(15157124111/25000000000)⟩,
   ⟨areaIndex (2,3,4),true,(3443/25000)⟩, ⟨areaIndex (1,5,9),true,(315660908043/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(80887095301/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(30313756037/50000000000)⟩,
   ⟨areaIndex (1,3,4),true,(1543657979/6250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(21014028453/125000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(299111/500000)⟩, ⟨areaIndex (0,2,3),true,(206049011629/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16655311449/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(174205817543/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (75023745089/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (10130987449/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (9003895431/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (393707/1000000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (160194706111/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (21557/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (5495342947/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (166688884917/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (603604711563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (527101371/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (85221779913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (756243/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (7545036411/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87704300889/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (9453240311/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (675201/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (92903614939/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (21557/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (307662496149/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (7775817993/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (642875731/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (56201294889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (15157124111/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (3443/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (315660908043/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (80887095301/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (30313756037/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (1543657979/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (21014028453/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (299111/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (206049011629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16655311449/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (174205817543/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 2 4 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 0 2 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 0 2 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 5 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 3 2 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 7 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 7 3 4 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 4 0 1 3 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 8 3 5 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 8 4 5 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 9 1 3 5 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 9 2 5 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 1 2 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 1 3 4 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 9 2 4 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 2 4 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 0 2 4 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,5,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (4,5,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (5,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[(1,4,7),(4,7,8)]), ((1023/1000),[(1,4,7)]), ((1023/1000),[(1,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,2,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,2,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (4,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,2,3,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 8 2 3 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 4 1 3 5 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 5 0 3 4 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 5 0 3 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 5 1 3 4 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 9 2 3 7 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,3,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,4,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,7,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,4,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (4,5,7,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,2,4) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,4,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (2,4,5) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (2,5,8) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (4,5,9) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 4 1 2 3 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 4 2 5 7 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 0 5 1 2 4 7

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 1 3 0 2 4 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 1 3 0 4 5 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19],⟨areaIndex (4,7,8),false,(210629/1000000)⟩⟩, .regular ⟨.polynomial 1,[28, 26, 21],⟨areaIndex (3,5,9),true,(85379/250000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 57, 63, 60, 20],⟨areaIndex (0,2,5),true,(132583/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 42, 52, 44, 15],⟨areaIndex (2,5,9),true,(23863/200000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 38, 44, 39, 8],⟨areaIndex (2,3,7),true,(120621/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 39, 42, 40, 9],⟨areaIndex (2,4,7),true,(114221/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 1, 52, 47, 18],⟨areaIndex (3,5,7),true,(26821/125000)⟩⟩, .regular ⟨.polynomial 7,[55, 33, 54, 36, 10],⟨areaIndex (1,3,8),true,(201553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 39, 63, 50, 13],⟨areaIndex (0,3,4),true,(238121/1000000)⟩⟩, .regular ⟨.polynomial 9,[67, 32, 63, 47, 23],⟨areaIndex (2,4,8),true,(158909/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 32, 65, 46, 15],⟨areaIndex (0,4,9),true,(102313/200000)⟩⟩, .regular ⟨.polynomial 11,[65, 33, 0, 34, 25],⟨areaIndex (4,8,9),true,(37063/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(37063/250000)⟩, ⟨areaIndex (0,4,9),true,(102313/200000)⟩, ⟨areaIndex (2,4,8),true,(158909/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(238121/1000000)⟩, ⟨areaIndex (1,3,8),true,(201553/1000000)⟩, ⟨areaIndex (3,5,7),true,(26821/125000)⟩,
   ⟨areaIndex (2,4,7),true,(114221/1000000)⟩, ⟨areaIndex (2,3,7),true,(120621/1000000)⟩, ⟨areaIndex (2,5,9),true,(23863/200000)⟩,
   ⟨areaIndex (0,2,5),true,(132583/1000000)⟩, ⟨areaIndex (3,5,9),true,(85379/250000)⟩, ⟨areaIndex (4,7,8),false,(210629/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 43, 67, 53, 17],⟨areaIndex (0,3,5),true,(59767/250000)⟩⟩, .regular ⟨.polynomial 13,[0, 36, 68, 39, 16],⟨areaIndex (0,5,8),true,(15297/125000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 37, 59, 40, 17],⟨areaIndex (1,5,8),true,(119373/500000)⟩⟩, .regular ⟨.polynomial 15,[62, 35, 58, 8, 17],⟨areaIndex (1,5,7),true,(86153/500000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 39, 54, 42, 19],⟨areaIndex (2,5,8),true,(76787/250000)⟩⟩, .regular ⟨.polynomial 17,[55, 37, 13, 41, 18],⟨areaIndex (2,5,7),true,(120707/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 40, 14, 46, 20],⟨areaIndex (2,4,9),true,(105007/1000000)⟩⟩, .regular ⟨.polynomial 19,[41, 38, 7, 39, 19],⟨areaIndex (4,7,9),true,(130507/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 76, 40, 78, 0, 17, 21],⟨areaIndex (0,2,7),true,(122007/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 67, 15, 84, 0, 69, 33],⟨areaIndex (0,4,7),true,(175059/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 14, 56, 85, 79, 68, 34],⟨areaIndex (0,7,8),true,(110567/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 15, 57, 70, 6, 69, 35],⟨areaIndex (5,7,8),true,(181041/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(181041/1000000)⟩, ⟨areaIndex (0,7,8),true,(110567/1000000)⟩, ⟨areaIndex (0,4,7),true,(175059/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(122007/1000000)⟩, ⟨areaIndex (4,7,9),true,(130507/1000000)⟩, ⟨areaIndex (2,4,9),true,(105007/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(120707/1000000)⟩, ⟨areaIndex (2,5,8),true,(76787/250000)⟩, ⟨areaIndex (1,5,7),true,(86153/500000)⟩,
   ⟨areaIndex (1,5,8),true,(119373/500000)⟩, ⟨areaIndex (0,5,8),true,(15297/125000)⟩, ⟨areaIndex (0,3,5),true,(59767/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[44, 77, 57, 71, 20, 70, 32],⟨areaIndex (2,5,7),true,(154781/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 9, 56, 76, 63, 71, 31],⟨areaIndex (1,4,7),true,(8119/62500)⟩⟩,
   .regular ⟨.polynomial 26,[49, 72, 52, 0, 55, 10, 29],⟨areaIndex (1,7,8),true,(18671/200000)⟩⟩, .regular ⟨.polynomial 27,[90, 21, 73, 85, 87, 69, 38],⟨areaIndex (0,3,7),true,(23363/200000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 60, 48, 68, 26, 62, 32],⟨areaIndex (3,7,9),true,(22667/200000)⟩⟩, .regular ⟨.polynomial 29,[53, 61, 49, 19, 51, 63, 33],⟨areaIndex (4,7,9),true,(4107/25000)⟩⟩,
   .regular ⟨.polynomial 30,[77, 0, 14, 58, 76, 52, 37],⟨areaIndex (3,5,7),true,(216169/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 19, 7, 12, 65, 53, 35],⟨areaIndex (4,7,9),true,(83101/500000)⟩⟩,
   .regular ⟨.polynomial 32,[66, 75, 5, 28, 82, 52, 32],⟨areaIndex (1,2,7),true,(110701/1000000)⟩⟩, .regular ⟨.polynomial 33,[81, 53, 63, 76, 79, 55, 35],⟨areaIndex (1,4,7),true,(166567/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[55, 30, 68, 56, 24, 54, 34],⟨areaIndex (2,4,7),true,(150647/1000000)⟩⟩, .regular ⟨.polynomial 35,[57, 69, 31, 56, 16, 11, 40],⟨areaIndex (7,8,9),true,(21953/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(21953/200000)⟩, ⟨areaIndex (2,4,7),true,(150647/1000000)⟩, ⟨areaIndex (1,4,7),true,(166567/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(110701/1000000)⟩, ⟨areaIndex (4,7,9),true,(83101/500000)⟩, ⟨areaIndex (3,5,7),true,(216169/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(4107/25000)⟩, ⟨areaIndex (3,7,9),true,(22667/200000)⟩, ⟨areaIndex (0,3,7),true,(23363/200000)⟩,
   ⟨areaIndex (1,7,8),true,(18671/200000)⟩, ⟨areaIndex (1,4,7),true,(8119/62500)⟩, ⟨areaIndex (2,5,7),true,(154781/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[94, 56, 91, 69, 33, 4, 41],⟨areaIndex (0,7,9),true,(60083/500000)⟩⟩, .regular ⟨.polynomial 37,[90, 57, 84, 70, 89, 8, 43],⟨areaIndex (1,7,9),true,(57653/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 1, 9],⟨areaIndex (0,3,9),true,(87579/250000)⟩⟩, .regular ⟨.polynomial 39,[93, 25, 62],⟨areaIndex (0,4,5),true,(38547/125000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 86, 35],⟨areaIndex (1,2,3),true,(162161/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 7, 6],⟨areaIndex (1,2,4),true,(85583/200000)⟩⟩,
   .regular ⟨.polynomial 42,[88, 4, 13],⟨areaIndex (1,3,9),true,(321641/1000000)⟩⟩, .regular ⟨.polynomial 43,[87, 28, 66],⟨areaIndex (1,4,5),true,(212373/500000)⟩⟩,
   .regular ⟨.polynomial 44,[49, 34, 67],⟨areaIndex (2,5,8),false,(610371/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 79, 21],⟨areaIndex (2,5,8),true,(214411/500000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 17, 66],⟨areaIndex (3,5,9),true,(52813/125000)⟩⟩, .regular ⟨.polynomial 47,[48, 15, 67],⟨areaIndex (4,5,7),false,(551277/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(551277/1000000)⟩, ⟨areaIndex (3,5,9),true,(52813/125000)⟩, ⟨areaIndex (2,5,8),true,(214411/500000)⟩,
   ⟨areaIndex (2,5,8),false,(610371/1000000)⟩, ⟨areaIndex (1,4,5),true,(212373/500000)⟩, ⟨areaIndex (1,3,9),true,(321641/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(85583/200000)⟩, ⟨areaIndex (1,2,3),true,(162161/500000)⟩, ⟨areaIndex (0,4,5),true,(38547/125000)⟩,
   ⟨areaIndex (0,3,9),true,(87579/250000)⟩, ⟨areaIndex (1,7,9),true,(57653/500000)⟩, ⟨areaIndex (0,7,9),true,(60083/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[24, 68, 12],⟨areaIndex (5,8,9),true,(191903/500000)⟩⟩, .support 49 ⟨areaIndex (1,4,7), areaIndex (4,7,8), areaIndex (1,7,8), (1023/1000)⟩ [15, 48] ⟨areaIndex (1,7,8),true,(132271/1000000)⟩,
   .regular ⟨.polynomial 50,[9],⟨areaIndex (1,2,5),true,(162161/500000)⟩⟩, .regular ⟨.polynomial 51,[11],⟨areaIndex (0,2,5),true,(38547/125000)⟩⟩,
   .regular ⟨.polynomial 52,[83],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[69, 87, 30, 32, 44, 95, 82],⟨areaIndex (3,4,7),true,(117811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[68, 77, 40, 108, 113, 96, 95],⟨areaIndex (2,3,8),true,(114541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[69, 78, 41, 109, 27, 1, 24],⟨areaIndex (3,7,8),true,(64597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[70, 79, 42, 110, 17, 84, 9],⟨areaIndex (3,8,9),true,(165163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[70, 25, 20, 35, 121, 15, 106],⟨areaIndex (1,2,7),true,(138887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[70, 53, 104, 0, 120, 116, 49],⟨areaIndex (0,4,7),true,(249529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[71, 54, 105, 1, 103, 49, 88],⟨areaIndex (4,7,8),true,(51577/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(51577/500000)⟩, ⟨areaIndex (0,4,7),true,(249529/1000000)⟩, ⟨areaIndex (1,2,7),true,(138887/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(165163/1000000)⟩, ⟨areaIndex (3,7,8),true,(64597/500000)⟩, ⟨areaIndex (2,3,8),true,(114541/500000)⟩,
   ⟨areaIndex (3,4,7),true,(117811/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(38547/125000)⟩,
   ⟨areaIndex (1,2,5),true,(162161/500000)⟩, ⟨areaIndex (1,7,8),true,(132271/1000000)⟩, ⟨areaIndex (5,8,9),true,(191903/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[69, 94, 10, 2, 17, 99, 3],⟨areaIndex (3,7,9),true,(139371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[69, 0, 23, 107, 17, 92, 83],⟨areaIndex (4,5,7),true,(376593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 31, 37, 57, 126, 125, 123],⟨areaIndex (0,1,7),true,(3451/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[68, 1, 38, 28, 11, 23],⟨areaIndex (0,5,7),true,(95017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[69, 87, 18, 54, 128, 126, 125],⟨areaIndex (0,1,8),true,(64789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[70, 88, 19, 55, 13, 25],⟨areaIndex (0,5,8),true,(93309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[71, 89, 20, 56, 71],⟨areaIndex (2,4,8),false,(170229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[22, 43, 101, 42, 108, 12],⟨areaIndex (2,3,7),true,(150469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[23, 44, 102, 43, 110, 99, 97],⟨areaIndex (3,4,7),true,(33651/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[24, 45, 103, 44, 108, 22, 12],⟨areaIndex (3,7,9),true,(5047/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[25, 46, 104, 45, 51, 92, 58],⟨areaIndex (4,7,9),true,(51429/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[74, 94, 97, 100, 43, 12, 7],⟨areaIndex (0,7,8),true,(165459/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(165459/1000000)⟩, ⟨areaIndex (4,7,9),true,(51429/250000)⟩, ⟨areaIndex (3,7,9),true,(5047/31250)⟩,
   ⟨areaIndex (3,4,7),true,(33651/250000)⟩, ⟨areaIndex (2,3,7),true,(150469/1000000)⟩, ⟨areaIndex (2,4,8),false,(170229/500000)⟩,
   ⟨areaIndex (0,5,8),true,(93309/500000)⟩, ⟨areaIndex (0,1,8),true,(64789/500000)⟩, ⟨areaIndex (0,5,7),true,(95017/500000)⟩,
   ⟨areaIndex (0,1,7),true,(3451/31250)⟩, ⟨areaIndex (4,5,7),true,(376593/1000000)⟩, ⟨areaIndex (3,7,9),true,(139371/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[24, 48, 12, 95, 94, 1],⟨areaIndex (4,8,9),true,(41141/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[74, 93, 2, 11, 131, 21, 129],⟨areaIndex (0,2,7),true,(205639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[75, 94, 3, 12, 32, 23, 123],⟨areaIndex (1,2,7),true,(2971/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[76, 95, 4, 13, 76],⟨areaIndex (4,5,7),false,(511763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[77, 27, 3, 99, 77],⟨areaIndex (5,8,9),false,(110583/200000)⟩⟩, .regular ⟨.polynomial 53,[111, 17],⟨areaIndex (2,4,5),true,(175751/250000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 42],⟨areaIndex (4,5,9),true,(719769/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 20, 44],⟨areaIndex (0,2,4),true,(121163/200000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 8, 114],⟨areaIndex (0,2,8),true,(232049/500000)⟩⟩, .regular ⟨.polynomial 56,[135, 15, 104],⟨areaIndex (0,4,5),true,(186309/500000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 128, 14],⟨areaIndex (1,2,3),true,(433613/1000000)⟩⟩, .regular ⟨.polynomial 1,[52, 13, 103],⟨areaIndex (3,5,9),true,(470673/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(470673/1000000)⟩, ⟨areaIndex (1,2,3),true,(433613/1000000)⟩, ⟨areaIndex (0,4,5),true,(186309/500000)⟩,
   ⟨areaIndex (0,2,8),true,(232049/500000)⟩, ⟨areaIndex (0,2,4),true,(121163/200000)⟩, ⟨areaIndex (4,5,9),true,(719769/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(175751/250000)⟩, ⟨areaIndex (5,8,9),false,(110583/200000)⟩, ⟨areaIndex (4,5,7),false,(511763/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2971/15625)⟩, ⟨areaIndex (0,2,7),true,(205639/1000000)⟩, ⟨areaIndex (4,8,9),true,(41141/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[107, 24, 60],⟨areaIndex (4,5,7),true,(75439/200000)⟩⟩, .regular ⟨.polynomial 58,[9, 108, 25],⟨areaIndex (5,7,8),false,(315609/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 132, 11, 133, 98],⟨areaIndex (1,5,7),true,(48191/200000)⟩⟩, .regular ⟨.polynomial 3,[36, 126, 136, 128, 99],⟨areaIndex (2,5,9),true,(143383/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[130, 0, 127, 10, 35],⟨areaIndex (2,4,9),true,(59033/500000)⟩⟩, .regular ⟨.polynomial 61,[6, 120, 136, 131, 36],⟨areaIndex (1,3,4),true,(141799/500000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 116, 137, 35, 37],⟨areaIndex (1,3,8),true,(248561/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 122, 9, 133, 96],⟨areaIndex (0,3,4),true,(255531/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 32, 57, 115, 16],⟨areaIndex (2,4,8),true,(169077/1000000)⟩⟩, .regular ⟨.polynomial 64,[116, 22, 14, 33, 17],⟨areaIndex (4,8,9),true,(2851/15625)⟩⟩,
   .regular ⟨.polynomial 65,[69, 34, 128, 9, 8],⟨areaIndex (2,4,7),true,(20217/125000)⟩⟩, .regular ⟨.polynomial 66,[14, 118, 149, 49, 28],⟨areaIndex (0,5,8),true,(243911/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(243911/1000000)⟩, ⟨areaIndex (2,4,7),true,(20217/125000)⟩, ⟨areaIndex (4,8,9),true,(2851/15625)⟩,
   ⟨areaIndex (2,4,8),true,(169077/1000000)⟩, ⟨areaIndex (0,3,4),true,(255531/1000000)⟩, ⟨areaIndex (1,3,8),true,(248561/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(141799/500000)⟩, ⟨areaIndex (2,4,9),true,(59033/500000)⟩, ⟨areaIndex (2,5,9),true,(143383/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(48191/200000)⟩, ⟨areaIndex (5,7,8),false,(315609/1000000)⟩, ⟨areaIndex (4,5,7),true,(75439/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 67,[138, 0, 127, 15, 137, 150, 101],⟨areaIndex (0,3,8),true,(25451/100000)⟩⟩, .regular ⟨.polynomial 23,[72, 6, 131, 144, 51, 143, 109],⟨areaIndex (5,7,8),true,(11161/50000)⟩⟩,
   .regular ⟨.polynomial 24,[118, 15, 131, 145, 10, 144, 106],⟨areaIndex (2,5,7),true,(182311/1000000)⟩⟩, .regular ⟨.polynomial 27,[162, 4, 145, 19, 36, 141, 110],⟨areaIndex (0,3,7),true,(32967/250000)⟩⟩,
   .regular ⟨.polynomial 68,[147, 5, 13, 142, 146, 22, 111],⟨areaIndex (3,5,7),true,(64999/250000)⟩⟩, .regular ⟨.polynomial 69,[9, 2, 32, 49, 1, 23, 48],⟨areaIndex (0,4,7),true,(6269/25000)⟩⟩,
   .regular ⟨.polynomial 70,[2, 56, 46, 50, 5, 3, 49],⟨areaIndex (0,7,8),true,(198041/1000000)⟩⟩, .regular ⟨.polynomial 71,[13, 4, 34, 52, 149, 25, 50],⟨areaIndex (1,4,7),true,(27867/125000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 10, 6, 15, 138, 25, 59],⟨areaIndex (4,7,9),true,(103673/500000)⟩⟩, .regular ⟨.polynomial 72,[49, 17, 139, 21, 50, 125, 28],⟨areaIndex (2,3,7),true,(151201/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 18, 140, 27, 13, 126, 29],⟨areaIndex (2,4,7),true,(176253/1000000)⟩⟩, .regular ⟨.polynomial 35,[28, 141, 19, 47, 18, 9, 112],⟨areaIndex (7,8,9),true,(62673/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(62673/500000)⟩, ⟨areaIndex (2,4,7),true,(176253/1000000)⟩, ⟨areaIndex (2,3,7),true,(151201/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(103673/500000)⟩, ⟨areaIndex (1,4,7),true,(27867/125000)⟩, ⟨areaIndex (0,7,8),true,(198041/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(6269/25000)⟩, ⟨areaIndex (3,5,7),true,(64999/250000)⟩, ⟨areaIndex (0,3,7),true,(32967/250000)⟩,
   ⟨areaIndex (2,5,7),true,(182311/1000000)⟩, ⟨areaIndex (5,7,8),true,(11161/50000)⟩, ⟨areaIndex (0,3,8),true,(25451/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[28, 128, 26, 141, 56, 3, 113],⟨areaIndex (0,7,9),true,(1123/6250)⟩⟩, .regular ⟨.polynomial 37,[26, 129, 156, 142, 58, 39, 56],⟨areaIndex (1,7,9),true,(10339/50000)⟩⟩,
   .regular ⟨.polynomial 73,[36, 10, 4],⟨areaIndex (0,2,3),true,(122177/250000)⟩⟩, .regular ⟨.polynomial 74,[37, 9, 4],⟨areaIndex (0,2,4),true,(158163/250000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 3, 42],⟨areaIndex (0,3,9),true,(118263/250000)⟩⟩, .regular ⟨.polynomial 39,[167, 17, 136],⟨areaIndex (0,4,5),true,(429911/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 5, 9],⟨areaIndex (0,4,9),true,(318893/500000)⟩⟩, .regular ⟨.polynomial 76,[12, 6, 7],⟨areaIndex (0,8,9),true,(503067/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 162, 10],⟨areaIndex (1,2,3),true,(86869/200000)⟩⟩, .regular ⟨.polynomial 41,[42, 13, 10],⟨areaIndex (1,2,4),true,(589333/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[164, 8, 48],⟨areaIndex (1,3,9),true,(115321/250000)⟩⟩, .regular ⟨.polynomial 77,[12, 20, 34],⟨areaIndex (2,4,5),true,(735759/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(735759/1000000)⟩, ⟨areaIndex (1,3,9),true,(115321/250000)⟩, ⟨areaIndex (1,2,4),true,(589333/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(86869/200000)⟩, ⟨areaIndex (0,8,9),true,(503067/1000000)⟩, ⟨areaIndex (0,4,9),true,(318893/500000)⟩,
   ⟨areaIndex (0,4,5),true,(429911/1000000)⟩, ⟨areaIndex (0,3,9),true,(118263/250000)⟩, ⟨areaIndex (0,2,4),true,(158163/250000)⟩,
   ⟨areaIndex (0,2,3),true,(122177/250000)⟩, ⟨areaIndex (1,7,9),true,(10339/50000)⟩, ⟨areaIndex (0,7,9),true,(1123/6250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 77,[125, 13, 21],⟨areaIndex (4,5,7),false,(125929/250000)⟩⟩, .regular ⟨.polynomial 45,[22, 155, 23],⟨areaIndex (2,5,8),true,(498531/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 52, 142],⟨areaIndex (3,5,9),true,(1029/2000)⟩⟩, .regular ⟨.polynomial 78,[146, 63, 25],⟨areaIndex (4,5,7),true,(209687/500000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 125, 144],⟨areaIndex (4,7,9),false,(59621/200000)⟩⟩, .regular ⟨.polynomial 50,[8],⟨areaIndex (1,2,5),true,(86869/200000)⟩⟩,
   .regular ⟨.polynomial 51,[12],⟨areaIndex (0,2,5),true,(429911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[144, 20, 25, 53, 14, 166, 155],⟨areaIndex (3,7,9),true,(170683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[143, 0, 19, 28, 182, 157, 34],⟨areaIndex (4,7,8),true,(13809/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[143, 152, 33, 183, 18, 171, 170],⟨areaIndex (2,3,8),true,(238503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[144, 153, 34, 184, 3, 135],⟨areaIndex (2,5,8),false,(597337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[145, 154, 35, 185, 31, 62, 30],⟨areaIndex (3,7,8),true,(74253/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(74253/500000)⟩, ⟨areaIndex (2,5,8),false,(597337/1000000)⟩, ⟨areaIndex (2,3,8),true,(238503/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(13809/125000)⟩, ⟨areaIndex (3,7,9),true,(170683/1000000)⟩, ⟨areaIndex (0,2,5),true,(429911/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(86869/200000)⟩, ⟨areaIndex (4,7,9),false,(59621/200000)⟩, ⟨areaIndex (4,5,7),true,(209687/500000)⟩,
   ⟨areaIndex (3,5,9),true,(1029/2000)⟩, ⟨areaIndex (2,5,8),true,(498531/1000000)⟩, ⟨areaIndex (4,5,7),false,(125929/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[146, 155, 36, 186, 19, 160, 9],⟨areaIndex (3,8,9),true,(191569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[146, 28, 24, 31, 197, 15, 182],⟨areaIndex (1,2,7),true,(194683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[145, 27, 30, 0, 15, 173, 162],⟨areaIndex (3,7,9),true,(178833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[143, 0, 25, 181, 197, 43, 20],⟨areaIndex (0,4,7),true,(269639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[144, 1, 26, 182, 71, 39, 20],⟨areaIndex (0,7,8),true,(229921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[142, 13, 38, 30, 142],⟨areaIndex (2,5,7),false,(266653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[143, 161, 16, 45, 11, 24],⟨areaIndex (0,5,8),true,(147461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[144, 162, 17, 46, 144],⟨areaIndex (2,4,8),false,(270749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 42, 174, 41, 181, 10],⟨areaIndex (2,3,7),true,(33437/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[10, 43, 175, 42, 183, 172, 170],⟨areaIndex (3,4,7),true,(13867/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[11, 44, 176, 43, 89, 168],⟨areaIndex (3,5,7),false,(360309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 45, 177, 44, 182, 20, 10],⟨areaIndex (3,7,9),true,(188707/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(188707/1000000)⟩, ⟨areaIndex (3,5,7),false,(360309/1000000)⟩, ⟨areaIndex (3,4,7),true,(13867/100000)⟩,
   ⟨areaIndex (2,3,7),true,(33437/200000)⟩, ⟨areaIndex (2,4,8),false,(270749/1000000)⟩, ⟨areaIndex (0,5,8),true,(147461/500000)⟩,
   ⟨areaIndex (2,5,7),false,(266653/1000000)⟩, ⟨areaIndex (0,7,8),true,(229921/1000000)⟩, ⟨areaIndex (0,4,7),true,(269639/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(178833/1000000)⟩, ⟨areaIndex (1,2,7),true,(194683/1000000)⟩, ⟨areaIndex (3,8,9),true,(191569/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[13, 46, 178, 45, 55, 65, 50],⟨areaIndex (4,7,9),true,(1157/5000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[24, 47, 16, 168, 25, 38],⟨areaIndex (2,4,8),true,(193903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[25, 48, 17, 169, 151, 8],⟨areaIndex (2,5,8),false,(563201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[26, 49, 18, 170, 68, 2],⟨areaIndex (4,8,9),true,(100289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, true⟩,[27, 50, 19, 171, 23, 168],⟨areaIndex (7,8,9),false,(39323/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[150, 169, 4, 25, 37, 22, 205],⟨areaIndex (0,2,7),true,(125557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[151, 170, 5, 26, 32, 24, 199],⟨areaIndex (1,2,7),true,(24741/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[152, 171, 6, 27, 152],⟨areaIndex (4,5,7),false,(486079/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 16, 45],⟨areaIndex (0,2,4),true,(348503/500000)⟩⟩, .regular ⟨.polynomial 55,[3, 16, 187],⟨areaIndex (0,2,8),true,(114807/200000)⟩⟩,
   .regular ⟨.polynomial 56,[208, 15, 177],⟨areaIndex (0,4,5),true,(240461/500000)⟩⟩, .regular ⟨.polynomial 57,[4, 201, 14],⟨areaIndex (1,2,3),true,(101519/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(101519/200000)⟩, ⟨areaIndex (0,4,5),true,(240461/500000)⟩, ⟨areaIndex (0,2,8),true,(114807/200000)⟩,
   ⟨areaIndex (0,2,4),true,(348503/500000)⟩, ⟨areaIndex (4,5,7),false,(486079/1000000)⟩, ⟨areaIndex (1,2,7),true,(24741/100000)⟩,
   ⟨areaIndex (0,2,7),true,(125557/500000)⟩, ⟨areaIndex (7,8,9),false,(39323/250000)⟩, ⟨areaIndex (4,8,9),true,(100289/500000)⟩,
   ⟨areaIndex (2,5,8),false,(563201/1000000)⟩, ⟨areaIndex (2,4,8),true,(193903/1000000)⟩, ⟨areaIndex (4,7,9),true,(1157/5000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 79,[5, 52, 49],⟨areaIndex (1,2,4),true,(646599/1000000)⟩⟩, .regular ⟨.polynomial 80,[53, 47, 12],⟨areaIndex (1,4,9),true,(165279/250000)⟩⟩,
   .regular ⟨.polynomial 81,[12, 36, 181],⟨areaIndex (2,4,5),true,(392717/500000)⟩⟩, .regular ⟨.polynomial 82,[12, 193, 61],⟨areaIndex (2,5,7),false,(246981/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[183, 31, 62],⟨areaIndex (4,5,7),true,(106673/250000)⟩⟩, .regular ⟨.polynomial 58,[9, 184, 32],⟨areaIndex (5,7,8),false,(282607/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[163, 1, 182],⟨areaIndex (4,7,9),false,(290787/1000000)⟩⟩, .regular ⟨.polynomial 84,[36, 197, 9, 64, 16],⟨areaIndex (0,2,7),true,(32101/125000)⟩⟩,
   .regular ⟨.polynomial 85,[38, 197, 213, 65, 174],⟨areaIndex (2,5,9),true,(84117/500000)⟩⟩, .regular ⟨.polynomial 61,[9, 196, 212, 207, 112],⟨areaIndex (1,3,4),true,(156113/500000)⟩⟩,
   .regular ⟨.polynomial 86,[228, 18, 220, 8, 179],⟨areaIndex (1,4,8),true,(108193/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 198, 12, 209, 172],⟨areaIndex (0,3,4),true,(151167/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(151167/500000)⟩, ⟨areaIndex (1,4,8),true,(108193/1000000)⟩, ⟨areaIndex (1,3,4),true,(156113/500000)⟩,
   ⟨areaIndex (2,5,9),true,(84117/500000)⟩, ⟨areaIndex (0,2,7),true,(32101/125000)⟩, ⟨areaIndex (4,7,9),false,(290787/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(282607/1000000)⟩, ⟨areaIndex (4,5,7),true,(106673/250000)⟩, ⟨areaIndex (2,5,7),false,(246981/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(392717/500000)⟩, ⟨areaIndex (1,4,9),true,(165279/250000)⟩, ⟨areaIndex (1,2,4),true,(646599/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[15, 191, 222, 9, 28],⟨areaIndex (0,4,5),true,(101841/200000)⟩⟩, .regular ⟨.polynomial 87,[12, 192, 2, 10, 29],⟨areaIndex (1,4,5),true,(107193/200000)⟩⟩,
   .regular ⟨.polynomial 88,[43, 9, 1, 71, 175],⟨areaIndex (0,5,7),true,(160199/500000)⟩⟩, .regular ⟨.polynomial 89,[45, 10, 1, 72, 176],⟨areaIndex (1,5,7),true,(1313/4000)⟩⟩,
   .regular ⟨.polynomial 90,[8, 192, 1, 205, 12],⟨areaIndex (0,7,9),true,(43469/200000)⟩⟩, .regular ⟨.polynomial 91,[36, 206, 0, 207, 24],⟨areaIndex (0,2,7),true,(264449/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[220, 13, 2, 32, 31],⟨areaIndex (1,4,7),true,(47293/200000)⟩⟩, .regular ⟨.polynomial 93,[209, 31, 208, 43, 26],⟨areaIndex (2,3,7),true,(199379/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[77, 47, 210, 15, 14],⟨areaIndex (2,4,7),true,(211681/1000000)⟩⟩, .regular ⟨.polynomial 94,[0, 197, 210, 16, 14],⟨areaIndex (2,5,7),true,(40833/200000)⟩⟩,
   .regular ⟨.polynomial 95,[56, 49, 212, 201, 16],⟨areaIndex (2,4,8),true,(225481/1000000)⟩⟩, .regular ⟨.polynomial 96,[3, 241, 225, 26, 28, 11, 191],⟨areaIndex (0,4,7),true,(286329/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(286329/1000000)⟩, ⟨areaIndex (2,4,8),true,(225481/1000000)⟩, ⟨areaIndex (2,5,7),true,(40833/200000)⟩,
   ⟨areaIndex (2,4,7),true,(211681/1000000)⟩, ⟨areaIndex (2,3,7),true,(199379/1000000)⟩, ⟨areaIndex (1,4,7),true,(47293/200000)⟩,
   ⟨areaIndex (0,2,7),true,(264449/1000000)⟩, ⟨areaIndex (0,7,9),true,(43469/200000)⟩, ⟨areaIndex (1,5,7),true,(1313/4000)⟩,
   ⟨areaIndex (0,5,7),true,(160199/500000)⟩, ⟨areaIndex (1,4,5),true,(107193/200000)⟩, ⟨areaIndex (0,4,5),true,(101841/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 97,[2, 234, 214, 11, 58, 0, 18],⟨areaIndex (0,2,4),true,(739851/1000000)⟩⟩, .regular ⟨.polynomial 97,[19, 198, 3, 235, 215, 12, 59],⟨areaIndex (0,4,7),false,(88933/250000)⟩⟩,
   .regular ⟨.polynomial 98,[5, 243, 7, 55, 31, 13, 193],⟨areaIndex (0,5,7),true,(327047/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 229, 6, 246, 9, 17, 1],⟨areaIndex (1,2,3),true,(52919/100000)⟩⟩,
   .regular ⟨.polynomial 99,[5, 247, 238, 0, 30, 18, 201],⟨areaIndex (1,3,8),true,(310483/1000000)⟩⟩, .regular ⟨.polynomial 100,[16, 231, 24, 248, 2, 19, 3],⟨areaIndex (1,3,5),true,(629127/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 198, 220, 0, 64, 232, 1],⟨areaIndex (2,5,7),false,(211639/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 2, 221, 1, 65, 233, 25],⟨areaIndex (1,2,3),true,(9303/15625)⟩⟩,
   .regular ⟨.polynomial 24,[208, 0, 221, 2, 23, 234, 196],⟨areaIndex (2,5,7),true,(214587/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(214587/1000000)⟩, ⟨areaIndex (1,2,3),true,(9303/15625)⟩, ⟨areaIndex (2,5,7),false,(211639/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(629127/1000000)⟩, ⟨areaIndex (1,3,8),true,(310483/1000000)⟩, ⟨areaIndex (1,2,3),true,(52919/100000)⟩,
   ⟨areaIndex (0,5,7),true,(327047/1000000)⟩, ⟨areaIndex (0,4,7),false,(88933/250000)⟩, ⟨areaIndex (0,2,4),true,(739851/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (2,5,7)) (low := (214587/1000000))
    (high := (211639/1000000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmmmStage0
