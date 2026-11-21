module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmmpStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393707/1000000)⟩, ⟨areaIndex (2,5,8),false,(160194706111/250000000000)⟩, ⟨areaIndex (2,4,5),false,(21557/25000)⟩,
   ⟨areaIndex (2,3,5),false,(5495342947/6250000000)⟩, ⟨areaIndex (1,4,5),false,(21557/25000)⟩, ⟨areaIndex (1,3,4),false,(119110935959/200000000000)⟩,
   ⟨areaIndex (1,2,8),false,(527101371/781250000)⟩, ⟨areaIndex (1,2,5),false,(756243/1000000)⟩, ⟨areaIndex (1,2,4),false,(756243/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(7545036411/12500000000)⟩, ⟨areaIndex (0,4,9),false,(87704300889/100000000000)⟩, ⟨areaIndex (0,4,5),false,(9453240311/12500000000)⟩,
   ⟨areaIndex (0,3,9),false,(675201/1000000)⟩, ⟨areaIndex (0,2,5),false,(9453240311/12500000000)⟩, ⟨areaIndex (0,2,4),false,(21557/25000)⟩,
   ⟨areaIndex (0,2,3),false,(19078283279/25000000000)⟩, ⟨areaIndex (0,1,4),false,(307662496149/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(56201294889/250000000000)⟩, ⟨areaIndex (2,3,5),true,(15157124111/25000000000)⟩,
   ⟨areaIndex (2,3,4),true,(3443/25000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(80887095301/200000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(30313756037/50000000000)⟩, ⟨areaIndex (1,3,4),true,(1543657979/6250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(299111/500000)⟩, ⟨areaIndex (0,2,3),true,(206049011629/500000000000)⟩, ⟨areaIndex (0,1,9),true,(95474680047/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16655311449/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(174205817543/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,5) true (393707/1000000) (by decide) (by decide +kernel) (by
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (21557/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (119110935959/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (756243/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (9453240311/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (19078283279/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (80887095301/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (95474680047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 9 1 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 0 2 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 1 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,3,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,5,7)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 1 3 7 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 0 8 2 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 46, 52, 48, 16],⟨areaIndex (0,2,5),true,(132583/1000000)⟩⟩, .regular ⟨.polynomial 1,[33, 27, 32, 28, 2],⟨areaIndex (2,3,7),true,(120621/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 28, 30, 29, 3],⟨areaIndex (2,4,7),true,(114221/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 1, 41, 35, 12],⟨areaIndex (3,5,7),true,(26821/125000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 25, 43, 27, 4],⟨areaIndex (1,3,8),true,(201553/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 27, 42, 29, 10],⟨areaIndex (3,5,9),true,(225377/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 30, 52, 39, 8],⟨areaIndex (0,3,4),true,(238121/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 26, 52, 36, 18],⟨areaIndex (2,4,8),true,(158909/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 32, 54, 40, 10],⟨areaIndex (0,3,5),true,(59767/250000)⟩⟩, .regular ⟨.polynomial 9,[0, 28, 55, 30, 9],⟨areaIndex (0,5,8),true,(15297/125000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 29, 46, 31, 10],⟨areaIndex (1,5,8),true,(119373/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 30, 40, 32, 11],⟨areaIndex (2,5,8),true,(76787/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(76787/250000)⟩, ⟨areaIndex (1,5,8),true,(119373/500000)⟩, ⟨areaIndex (0,5,8),true,(15297/125000)⟩,
   ⟨areaIndex (0,3,5),true,(59767/250000)⟩, ⟨areaIndex (2,4,8),true,(158909/1000000)⟩, ⟨areaIndex (0,3,4),true,(238121/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(225377/1000000)⟩, ⟨areaIndex (1,3,8),true,(201553/1000000)⟩, ⟨areaIndex (3,5,7),true,(26821/125000)⟩,
   ⟨areaIndex (2,4,7),true,(114221/1000000)⟩, ⟨areaIndex (2,3,7),true,(120621/1000000)⟩, ⟨areaIndex (0,2,5),true,(132583/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 55, 8, 62, 50, 56, 24],⟨areaIndex (1,5,7),true,(6091/40000)⟩⟩, .regular ⟨.polynomial 13,[61, 51, 10, 67, 60, 53, 22],⟨areaIndex (0,4,7),true,(16319/100000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 9, 40, 53, 2, 52, 23],⟨areaIndex (5,7,8),true,(171789/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 2, 39, 57, 44, 53, 18],⟨areaIndex (1,4,7),true,(63383/500000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 13, 54, 64, 67, 49, 24],⟨areaIndex (0,3,7),true,(23363/200000)⟩⟩, .regular ⟨.polynomial 17,[0, 60, 37],⟨areaIndex (0,3,9),true,(60563/200000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 8, 37],⟨areaIndex (0,4,5),true,(38547/125000)⟩⟩, .regular ⟨.polynomial 19,[61, 57, 17],⟨areaIndex (1,2,3),true,(306621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 12, 39],⟨areaIndex (2,5,8),false,(610371/1000000)⟩⟩, .regular ⟨.polynomial 21,[48, 47, 6],⟨areaIndex (2,5,8),true,(357789/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 40, 7],⟨areaIndex (4,5,7),true,(357789/1000000)⟩⟩, .support 23 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 23] ⟨areaIndex (3,5,7),true,(220091/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(220091/1000000)⟩, ⟨areaIndex (4,5,7),true,(357789/1000000)⟩, ⟨areaIndex (2,5,8),true,(357789/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(610371/1000000)⟩, ⟨areaIndex (1,2,3),true,(306621/1000000)⟩, ⟨areaIndex (0,4,5),true,(38547/125000)⟩,
   ⟨areaIndex (0,3,9),true,(60563/200000)⟩, ⟨areaIndex (0,3,7),true,(23363/200000)⟩, ⟨areaIndex (1,4,7),true,(63383/500000)⟩,
   ⟨areaIndex (5,7,8),true,(171789/1000000)⟩, ⟨areaIndex (0,4,7),true,(16319/100000)⟩, ⟨areaIndex (1,5,7),true,(6091/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(306621/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(38547/125000)⟩⟩,
   .regular ⟨.polynomial 26,[50],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[56],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[42, 25, 14, 75, 10, 58, 50],⟨areaIndex (3,7,9),true,(15099/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 0, 72, 12, 84, 9, 70],⟨areaIndex (1,2,7),true,(122423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[41, 49, 20, 75, 44, 43],⟨areaIndex (0,2,8),false,(148641/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[42, 50, 21, 76, 85, 71, 70],⟨areaIndex (1,3,8),true,(47823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[43, 51, 22, 77, 83, 16, 19],⟨areaIndex (1,7,8),true,(105753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[44, 52, 23, 78, 82, 66, 65],⟨areaIndex (2,3,8),true,(114541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[45, 53, 24, 79, 16, 56, 28],⟨areaIndex (3,8,9),true,(3377/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[44, 33, 73, 5, 88, 83, 28],⟨areaIndex (0,4,7),true,(247577/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(247577/1000000)⟩, ⟨areaIndex (3,8,9),true,(3377/25000)⟩, ⟨areaIndex (2,3,8),true,(114541/500000)⟩,
   ⟨areaIndex (1,7,8),true,(105753/1000000)⟩, ⟨areaIndex (1,3,8),true,(47823/200000)⟩, ⟨areaIndex (0,2,8),false,(148641/200000)⟩,
   ⟨areaIndex (1,2,7),true,(122423/1000000)⟩, ⟨areaIndex (3,7,9),true,(15099/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(38547/125000)⟩, ⟨areaIndex (1,2,5),true,(306621/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[45, 34, 74, 6, 71, 28, 59],⟨areaIndex (4,7,8),true,(51577/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 63, 4, 7, 74, 67, 2],⟨areaIndex (3,7,9),true,(126273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[42, 57, 27, 73, 46, 45],⟨areaIndex (1,2,8),false,(16867/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 15, 66, 37, 94, 93, 91],⟨areaIndex (0,1,7),true,(51737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[42, 59, 18, 32, 14, 21],⟨areaIndex (0,5,8),true,(32243/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 26, 67, 68, 73, 7],⟨areaIndex (2,3,7),true,(127281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[21, 27, 68, 69, 71, 34],⟨areaIndex (2,4,7),true,(64977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[22, 28, 69, 70, 76, 67, 66],⟨areaIndex (3,4,7),true,(66963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[23, 29, 70, 71, 17, 65],⟨areaIndex (3,5,7),false,(243559/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[45, 64, 66, 68, 99, 98, 97],⟨areaIndex (0,1,8),true,(32389/250000)⟩⟩,
   .regular ⟨.polynomial 28,[72, 9],⟨areaIndex (2,4,5),true,(175751/250000)⟩⟩, .regular ⟨.polynomial 29,[92, 6, 66],⟨areaIndex (0,4,5),true,(69443/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(69443/200000)⟩, ⟨areaIndex (2,4,5),true,(175751/250000)⟩, ⟨areaIndex (0,1,8),true,(32389/250000)⟩,
   ⟨areaIndex (3,5,7),false,(243559/500000)⟩, ⟨areaIndex (3,4,7),true,(66963/500000)⟩, ⟨areaIndex (2,4,7),true,(64977/500000)⟩,
   ⟨areaIndex (2,3,7),true,(127281/1000000)⟩, ⟨areaIndex (0,5,8),true,(32243/200000)⟩, ⟨areaIndex (0,1,7),true,(51737/500000)⟩,
   ⟨areaIndex (1,2,8),false,(16867/25000)⟩, ⟨areaIndex (3,7,9),true,(126273/1000000)⟩, ⟨areaIndex (4,7,8),true,(51577/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[18, 86, 6],⟨areaIndex (1,2,3),true,(21419/62500)⟩⟩, .regular ⟨.polynomial 31,[87, 83, 11],⟨areaIndex (1,3,9),true,(312273/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[98, 77, 24, 7, 52],⟨areaIndex (0,2,7),true,(22199/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 77, 43, 78, 30],⟨areaIndex (2,4,7),true,(65663/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 76, 91, 85, 25],⟨areaIndex (1,3,4),true,(248419/1000000)⟩⟩, .regular ⟨.polynomial 34,[85, 75, 83, 77, 25],⟨areaIndex (3,5,9),true,(269057/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 78, 6, 87, 56],⟨areaIndex (0,3,4),true,(249017/1000000)⟩⟩, .regular ⟨.polynomial 7,[103, 74, 100, 8, 66],⟨areaIndex (2,4,8),true,(10001/62500)⟩⟩,
   .regular ⟨.polynomial 35,[30, 75, 8, 34, 58],⟨areaIndex (0,5,8),true,(17733/100000)⟩⟩, .regular ⟨.polynomial 14,[84, 25, 83, 96, 35, 95, 66],⟨areaIndex (5,7,8),true,(185379/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[112, 6, 96, 106, 18, 91, 66],⟨areaIndex (0,3,7),true,(61331/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 86, 15, 34, 97, 12, 32],⟨areaIndex (1,4,7),true,(44919/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(44919/250000)⟩, ⟨areaIndex (0,3,7),true,(61331/500000)⟩, ⟨areaIndex (5,7,8),true,(185379/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17733/100000)⟩, ⟨areaIndex (2,4,8),true,(10001/62500)⟩, ⟨areaIndex (0,3,4),true,(249017/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(269057/1000000)⟩, ⟨areaIndex (1,3,4),true,(248419/1000000)⟩, ⟨areaIndex (2,4,7),true,(65663/500000)⟩,
   ⟨areaIndex (0,2,7),true,(22199/200000)⟩, ⟨areaIndex (1,3,9),true,(312273/1000000)⟩, ⟨areaIndex (1,2,3),true,(21419/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[93, 77, 84, 85, 13, 22, 33],⟨areaIndex (4,7,9),true,(22109/125000)⟩⟩, .regular ⟨.polynomial 17,[2, 104, 23],⟨areaIndex (0,3,9),true,(68387/200000)⟩⟩,
   .regular ⟨.polynomial 18,[107, 5, 81],⟨areaIndex (0,4,5),true,(36333/100000)⟩⟩, .regular ⟨.polynomial 38,[33, 3, 11],⟨areaIndex (1,2,4),true,(17337/40000)⟩⟩,
   .regular ⟨.polynomial 39,[103, 102, 19],⟨areaIndex (1,5,7),true,(212157/1000000)⟩⟩, .regular ⟨.polynomial 21,[92, 91, 7],⟨areaIndex (2,5,8),true,(371379/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[85, 29, 8],⟨areaIndex (4,5,7),true,(381533/1000000)⟩⟩, .support 23 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 67] ⟨areaIndex (3,5,7),true,(234697/1000000)⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(21419/62500)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(36333/100000)⟩⟩,
   .regular ⟨.polynomial 27,[23],⟨areaIndex (2,3,4),false,(74249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[86, 29, 12, 20, 116, 15, 94],⟨areaIndex (4,7,8),true,(103771/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(103771/1000000)⟩, ⟨areaIndex (2,3,4),false,(74249/250000)⟩, ⟨areaIndex (0,2,5),true,(36333/100000)⟩,
   ⟨areaIndex (1,2,5),true,(21419/62500)⟩, ⟨areaIndex (3,5,7),true,(234697/1000000)⟩, ⟨areaIndex (4,5,7),true,(381533/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(371379/1000000)⟩, ⟨areaIndex (1,5,7),true,(212157/1000000)⟩, ⟨areaIndex (1,2,4),true,(17337/40000)⟩,
   ⟨areaIndex (0,4,5),true,(36333/100000)⟩, ⟨areaIndex (0,3,9),true,(68387/200000)⟩, ⟨areaIndex (4,7,9),true,(22109/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[83, 91, 15, 117, 126, 19, 111],⟨areaIndex (1,3,8),true,(12237/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[84, 92, 16, 118, 33, 13, 8],⟨areaIndex (1,7,8),true,(134707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[85, 93, 17, 119, 4, 76],⟨areaIndex (2,5,8),false,(24221/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[86, 94, 18, 120, 16, 31, 7],⟨areaIndex (3,7,8),true,(3477/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[87, 95, 19, 121, 14, 98, 22],⟨areaIndex (3,8,9),true,(72631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[87, 16, 120, 41, 132, 13, 118],⟨areaIndex (1,2,7),true,(64549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[87, 36, 116, 0, 131, 126, 23],⟨areaIndex (0,4,7),true,(250699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[40, 105, 5, 1, 29, 109, 2],⟨areaIndex (3,7,9),true,(5329/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[82, 99, 14, 24, 10, 17],⟨areaIndex (0,5,8),true,(19567/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 23, 107, 108, 113, 47],⟨areaIndex (2,3,7),true,(1283/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 24, 108, 109, 115, 106, 105],⟨areaIndex (3,4,7),true,(135257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[83, 102, 104, 106, 132, 131, 13],⟨areaIndex (0,2,8),true,(86067/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(86067/200000)⟩, ⟨areaIndex (3,4,7),true,(135257/1000000)⟩, ⟨areaIndex (2,3,7),true,(1283/10000)⟩,
   ⟨areaIndex (0,5,8),true,(19567/100000)⟩, ⟨areaIndex (3,7,9),true,(5329/40000)⟩, ⟨areaIndex (0,4,7),true,(250699/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(64549/500000)⟩, ⟨areaIndex (3,8,9),true,(72631/500000)⟩, ⟨areaIndex (3,7,8),true,(3477/25000)⟩,
   ⟨areaIndex (2,5,8),false,(24221/40000)⟩, ⟨areaIndex (1,7,8),true,(134707/1000000)⟩, ⟨areaIndex (1,3,8),true,(12237/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[110, 12],⟨areaIndex (2,4,5),true,(703621/1000000)⟩⟩, .regular ⟨.polynomial 29,[130, 4, 104],⟨areaIndex (0,4,5),true,(38167/100000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 124, 4],⟨areaIndex (1,2,3),true,(175199/500000)⟩⟩, .regular ⟨.polynomial 31,[125, 121, 7],⟨areaIndex (1,3,9),true,(12769/40000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 114, 4, 115, 13],⟨areaIndex (0,2,7),true,(24379/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 115, 33, 116, 14],⟨areaIndex (2,4,7),true,(66321/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 114, 129, 123, 63],⟨areaIndex (1,3,4),true,(251397/1000000)⟩⟩, .regular ⟨.polynomial 34,[123, 113, 121, 115, 20],⟨areaIndex (3,5,9),true,(138607/500000)⟩⟩,
   .regular ⟨.polynomial 6,[140, 116, 6, 125, 94],⟨areaIndex (0,3,4),true,(6363/25000)⟩⟩, .regular ⟨.polynomial 7,[141, 112, 138, 8, 104],⟨areaIndex (2,4,8),true,(40023/250000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 113, 8, 28, 96],⟨areaIndex (0,5,8),true,(203569/1000000)⟩⟩, .regular ⟨.polynomial 14,[122, 22, 121, 134, 29, 133, 104],⟨areaIndex (5,7,8),true,(9417/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(9417/50000)⟩, ⟨areaIndex (0,5,8),true,(203569/1000000)⟩, ⟨areaIndex (2,4,8),true,(40023/250000)⟩,
   ⟨areaIndex (0,3,4),true,(6363/25000)⟩, ⟨areaIndex (3,5,9),true,(138607/500000)⟩, ⟨areaIndex (1,3,4),true,(251397/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(66321/500000)⟩, ⟨areaIndex (0,2,7),true,(24379/200000)⟩, ⟨areaIndex (1,3,9),true,(12769/40000)⟩,
   ⟨areaIndex (1,2,3),true,(175199/500000)⟩, ⟨areaIndex (0,4,5),true,(38167/100000)⟩, ⟨areaIndex (2,4,5),true,(703621/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[150, 6, 134, 144, 56, 129, 104],⟨areaIndex (0,3,7),true,(24593/200000)⟩⟩, .regular ⟨.polynomial 36,[6, 124, 14, 28, 135, 12, 70],⟨areaIndex (1,4,7),true,(7499/40000)⟩⟩,
   .regular ⟨.polynomial 41,[136, 32, 22, 29, 25, 125, 71],⟨areaIndex (1,7,8),true,(72789/500000)⟩⟩, .regular ⟨.polynomial 37,[132, 116, 123, 124, 14, 19, 72],⟨areaIndex (4,7,9),true,(36753/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 143, 20],⟨areaIndex (0,3,9),true,(34919/100000)⟩⟩, .regular ⟨.polynomial 18,[146, 6, 120],⟨areaIndex (0,4,5),true,(389569/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 4, 12],⟨areaIndex (1,2,4),true,(89843/200000)⟩⟩, .regular ⟨.polynomial 21,[130, 129, 7],⟨areaIndex (2,5,8),true,(18717/50000)⟩⟩,
   .regular ⟨.polynomial 22,[123, 32, 8],⟨areaIndex (4,5,7),true,(385111/1000000)⟩⟩, .support 23 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 105] ⟨areaIndex (3,5,7),true,(118449/500000)⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(175199/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(389569/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(389569/1000000)⟩, ⟨areaIndex (1,2,5),true,(175199/500000)⟩, ⟨areaIndex (3,5,7),true,(118449/500000)⟩,
   ⟨areaIndex (4,5,7),true,(385111/1000000)⟩, ⟨areaIndex (2,5,8),true,(18717/50000)⟩, ⟨areaIndex (1,2,4),true,(89843/200000)⟩,
   ⟨areaIndex (0,4,5),true,(389569/1000000)⟩, ⟨areaIndex (0,3,9),true,(34919/100000)⟩, ⟨areaIndex (4,7,9),true,(36753/200000)⟩,
   ⟨areaIndex (1,7,8),true,(72789/500000)⟩, ⟨areaIndex (1,4,7),true,(7499/40000)⟩, ⟨areaIndex (0,3,7),true,(24593/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[23],⟨areaIndex (2,3,4),false,(296379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[124, 27, 12, 20, 154, 15, 132],⟨areaIndex (4,7,8),true,(10381/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[121, 129, 15, 155, 164, 19, 149],⟨areaIndex (1,3,8),true,(248117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[122, 130, 16, 156, 3, 113],⟨areaIndex (2,5,8),false,(301149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[123, 131, 17, 157, 15, 29, 6],⟨areaIndex (3,7,8),true,(35071/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[124, 132, 18, 158, 12, 135, 21],⟨areaIndex (3,8,9),true,(73579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[124, 14, 157, 35, 169, 11, 155],⟨areaIndex (1,2,7),true,(32693/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[124, 33, 153, 0, 168, 163, 22],⟨areaIndex (0,4,7),true,(6303/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[77, 142, 17, 1, 28, 146, 2],⟨areaIndex (3,7,9),true,(3367/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[119, 136, 13, 23, 9, 15],⟨areaIndex (0,5,8),true,(211139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 22, 144, 145, 150, 84],⟨areaIndex (2,3,7),true,(128987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 23, 145, 146, 152, 143, 142],⟨areaIndex (3,4,7),true,(16963/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16963/125000)⟩, ⟨areaIndex (2,3,7),true,(128987/1000000)⟩, ⟨areaIndex (0,5,8),true,(211139/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3367/25000)⟩, ⟨areaIndex (0,4,7),true,(6303/25000)⟩, ⟨areaIndex (1,2,7),true,(32693/250000)⟩,
   ⟨areaIndex (3,8,9),true,(73579/500000)⟩, ⟨areaIndex (3,7,8),true,(35071/250000)⟩, ⟨areaIndex (2,5,8),false,(301149/500000)⟩,
   ⟨areaIndex (1,3,8),true,(248117/1000000)⟩, ⟨areaIndex (4,7,8),true,(10381/100000)⟩, ⟨areaIndex (2,3,4),false,(296379/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[120, 139, 141, 143, 169, 168, 12],⟨areaIndex (0,2,8),true,(444177/1000000)⟩⟩, .regular ⟨.polynomial 28,[147, 11],⟨areaIndex (2,4,5),true,(35183/50000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 4, 141],⟨areaIndex (0,4,5),true,(397139/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 161, 4],⟨areaIndex (1,2,3),true,(352759/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[162, 158, 7],⟨areaIndex (1,3,9),true,(8017/25000)⟩⟩, .regular ⟨.polynomial 40,[17, 151, 4, 152, 13],⟨areaIndex (0,2,7),true,(128737/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 152, 32, 153, 14],⟨areaIndex (2,4,7),true,(13337/100000)⟩⟩, .regular ⟨.polynomial 33,[3, 151, 166, 160, 100],⟨areaIndex (1,3,4),true,(25231/100000)⟩⟩,
   .regular ⟨.polynomial 34,[160, 150, 158, 152, 19],⟨areaIndex (3,5,9),true,(277791/1000000)⟩⟩, .regular ⟨.polynomial 6,[177, 153, 6, 162, 131],⟨areaIndex (0,3,4),true,(25699/100000)⟩⟩,
   .regular ⟨.polynomial 7,[178, 149, 175, 8, 141],⟨areaIndex (2,4,8),true,(160097/1000000)⟩⟩, .regular ⟨.polynomial 35,[23, 150, 8, 27, 133],⟨areaIndex (0,5,8),true,(8577/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8577/40000)⟩, ⟨areaIndex (2,4,8),true,(160097/1000000)⟩, ⟨areaIndex (0,3,4),true,(25699/100000)⟩,
   ⟨areaIndex (3,5,9),true,(277791/1000000)⟩, ⟨areaIndex (1,3,4),true,(25231/100000)⟩, ⟨areaIndex (2,4,7),true,(13337/100000)⟩,
   ⟨areaIndex (0,2,7),true,(128737/1000000)⟩, ⟨areaIndex (1,3,9),true,(8017/25000)⟩, ⟨areaIndex (1,2,3),true,(352759/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(397139/1000000)⟩, ⟨areaIndex (2,4,5),true,(35183/50000)⟩, ⟨areaIndex (0,2,8),true,(444177/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[159, 21, 158, 171, 28, 170, 141],⟨areaIndex (5,7,8),true,(47329/250000)⟩⟩, .regular ⟨.polynomial 16,[187, 6, 171, 181, 93, 166, 141],⟨areaIndex (0,3,7),true,(123133/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 161, 14, 27, 172, 12, 107],⟨areaIndex (1,4,7),true,(94629/500000)⟩⟩, .regular ⟨.polynomial 41,[173, 31, 22, 28, 24, 162, 108],⟨areaIndex (1,7,8),true,(29693/200000)⟩⟩,
   .regular ⟨.polynomial 37,[169, 153, 160, 161, 14, 19, 109],⟨areaIndex (4,7,9),true,(23149/125000)⟩⟩, .regular ⟨.polynomial 17,[3, 180, 20],⟨areaIndex (0,3,9),true,(350813/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[183, 6, 157],⟨areaIndex (0,4,5),true,(16017/40000)⟩⟩, .regular ⟨.polynomial 38,[24, 4, 12],⟨areaIndex (1,2,4),true,(2267/5000)⟩⟩,
   .regular ⟨.polynomial 21,[167, 166, 7],⟨areaIndex (2,5,8),true,(93829/250000)⟩⟩, .regular ⟨.polynomial 22,[160, 31, 8],⟨areaIndex (4,5,7),true,(193063/500000)⟩⟩,
   .support 23 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 142] ⟨areaIndex (3,5,7),true,(237523/1000000)⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(352759/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(352759/1000000)⟩, ⟨areaIndex (3,5,7),true,(237523/1000000)⟩, ⟨areaIndex (4,5,7),true,(193063/500000)⟩,
   ⟨areaIndex (2,5,8),true,(93829/250000)⟩, ⟨areaIndex (1,2,4),true,(2267/5000)⟩, ⟨areaIndex (0,4,5),true,(16017/40000)⟩,
   ⟨areaIndex (0,3,9),true,(350813/1000000)⟩, ⟨areaIndex (4,7,9),true,(23149/125000)⟩, ⟨areaIndex (1,7,8),true,(29693/200000)⟩,
   ⟨areaIndex (1,4,7),true,(94629/500000)⟩, ⟨areaIndex (0,3,7),true,(123133/1000000)⟩, ⟨areaIndex (5,7,8),true,(47329/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(16017/40000)⟩⟩, .regular ⟨.polynomial 27,[23],⟨areaIndex (2,3,4),false,(14817/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[161, 27, 12, 20, 191, 15, 169],⟨areaIndex (4,7,8),true,(51913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[158, 166, 15, 192, 201, 19, 186],⟨areaIndex (1,3,8),true,(62371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[159, 167, 16, 193, 3, 150],⟨areaIndex (2,5,8),false,(600963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[160, 168, 17, 194, 15, 29, 6],⟨areaIndex (3,7,8),true,(35191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[161, 169, 18, 195, 12, 172, 21],⟨areaIndex (3,8,9),true,(36857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[161, 14, 194, 35, 206, 11, 192],⟨areaIndex (1,2,7),true,(8201/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[161, 33, 190, 0, 205, 200, 22],⟨areaIndex (0,4,7),true,(126361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[114, 179, 17, 1, 28, 183, 2],⟨areaIndex (3,7,9),true,(134969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[156, 173, 13, 23, 9, 15],⟨areaIndex (0,5,8),true,(54369/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 22, 181, 182, 187, 121],⟨areaIndex (2,3,7),true,(64637/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(64637/500000)⟩, ⟨areaIndex (0,5,8),true,(54369/250000)⟩, ⟨areaIndex (3,7,9),true,(134969/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(126361/500000)⟩, ⟨areaIndex (1,2,7),true,(8201/62500)⟩, ⟨areaIndex (3,8,9),true,(36857/250000)⟩,
   ⟨areaIndex (3,7,8),true,(35191/250000)⟩, ⟨areaIndex (2,5,8),false,(600963/1000000)⟩, ⟨areaIndex (1,3,8),true,(62371/250000)⟩,
   ⟨areaIndex (4,7,8),true,(51913/500000)⟩, ⟨areaIndex (2,3,4),false,(14817/50000)⟩, ⟨areaIndex (0,2,5),true,(16017/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 23, 182, 183, 189, 180, 179],⟨areaIndex (3,4,7),true,(135871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[157, 176, 178, 180, 206, 205, 12],⟨areaIndex (0,2,8),true,(89981/200000)⟩⟩,
   .regular ⟨.polynomial 28,[184, 11],⟨areaIndex (2,4,5),true,(175919/250000)⟩⟩, .regular ⟨.polynomial 29,[204, 4, 178],⟨areaIndex (0,4,5),true,(100869/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 198, 4],⟨areaIndex (1,2,3),true,(35349/100000)⟩⟩, .regular ⟨.polynomial 31,[199, 195, 7],⟨areaIndex (1,3,9),true,(320969/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 188, 4, 189, 13],⟨areaIndex (0,2,7),true,(131589/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 189, 32, 190, 14],⟨areaIndex (2,4,7),true,(13367/100000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 188, 203, 197, 137],⟨areaIndex (1,3,4),true,(252593/1000000)⟩⟩, .regular ⟨.polynomial 34,[197, 187, 195, 189, 19],⟨areaIndex (3,5,9),true,(277827/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[214, 190, 6, 199, 168],⟨areaIndex (0,3,4),true,(129001/500000)⟩⟩, .regular ⟨.polynomial 7,[215, 186, 212, 8, 178],⟨areaIndex (2,4,8),true,(160099/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(160099/1000000)⟩, ⟨areaIndex (0,3,4),true,(129001/500000)⟩, ⟨areaIndex (3,5,9),true,(277827/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(252593/1000000)⟩, ⟨areaIndex (2,4,7),true,(13367/100000)⟩, ⟨areaIndex (0,2,7),true,(131589/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(320969/1000000)⟩, ⟨areaIndex (1,2,3),true,(35349/100000)⟩, ⟨areaIndex (0,4,5),true,(100869/250000)⟩,
   ⟨areaIndex (2,4,5),true,(175919/250000)⟩, ⟨areaIndex (0,2,8),true,(89981/200000)⟩, ⟨areaIndex (3,4,7),true,(135871/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[23, 187, 8, 27, 170],⟨areaIndex (0,5,8),true,(54701/250000)⟩⟩, .regular ⟨.polynomial 42,[202, 0, 193, 11, 201, 214, 171],⟨areaIndex (0,3,8),true,(61477/250000)⟩⟩,
   .regular ⟨.polynomial 14,[197, 22, 196, 209, 29, 208, 179],⟨areaIndex (5,7,8),true,(189677/1000000)⟩⟩, .regular ⟨.polynomial 16,[225, 7, 209, 219, 131, 204, 179],⟨areaIndex (0,3,7),true,(61601/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 199, 15, 28, 210, 13, 145],⟨areaIndex (1,4,7),true,(189823/1000000)⟩⟩, .regular ⟨.polynomial 41,[211, 32, 23, 29, 25, 200, 146],⟨areaIndex (1,7,8),true,(74731/500000)⟩⟩,
   .regular ⟨.polynomial 37,[207, 191, 198, 199, 15, 20, 147],⟨areaIndex (4,7,9),true,(185477/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 218, 21],⟨areaIndex (0,3,9),true,(351171/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[221, 7, 195],⟨areaIndex (0,4,5),true,(101201/250000)⟩⟩, .regular ⟨.polynomial 38,[25, 4, 13],⟨areaIndex (1,2,4),true,(454709/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[205, 204, 7],⟨areaIndex (2,5,8),true,(375677/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (1,2,5),true,(35349/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(35349/100000)⟩, ⟨areaIndex (2,5,8),true,(375677/1000000)⟩, ⟨areaIndex (1,2,4),true,(454709/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(101201/250000)⟩, ⟨areaIndex (0,3,9),true,(351171/1000000)⟩, ⟨areaIndex (4,7,9),true,(185477/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(74731/500000)⟩, ⟨areaIndex (1,4,7),true,(189823/1000000)⟩, ⟨areaIndex (0,3,7),true,(61601/500000)⟩,
   ⟨areaIndex (5,7,8),true,(189677/1000000)⟩, ⟨areaIndex (0,3,8),true,(61477/250000)⟩, ⟨areaIndex (0,5,8),true,(54701/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(101201/250000)⟩⟩, .regular ⟨.polynomial 27,[22],⟨areaIndex (2,3,4),false,(74081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[197, 26, 10, 19, 227, 14, 205],⟨areaIndex (4,7,8),true,(12979/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[194, 202, 14, 228, 237, 18, 222],⟨areaIndex (1,3,8),true,(125009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[195, 203, 15, 229, 3, 186],⟨areaIndex (2,5,8),false,(24017/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[196, 204, 16, 230, 9, 207, 19],⟨areaIndex (3,8,9),true,(147477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[196, 11, 229, 33, 241, 8, 227],⟨areaIndex (1,2,7),true,(65677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[196, 31, 225, 0, 240, 235, 20],⟨areaIndex (0,4,7),true,(252963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[197, 32, 226, 1, 142, 30, 18],⟨areaIndex (0,7,8),true,(204233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[150, 215, 15, 2, 27, 219, 3],⟨areaIndex (3,7,9),true,(13503/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[192, 209, 11, 22, 9, 13],⟨areaIndex (0,5,8),true,(27503/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 20, 217, 218, 223, 157],⟨areaIndex (2,3,7),true,(12939/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(12939/100000)⟩, ⟨areaIndex (0,5,8),true,(27503/125000)⟩, ⟨areaIndex (3,7,9),true,(13503/100000)⟩,
   ⟨areaIndex (0,7,8),true,(204233/1000000)⟩, ⟨areaIndex (0,4,7),true,(252963/1000000)⟩, ⟨areaIndex (1,2,7),true,(65677/500000)⟩,
   ⟨areaIndex (3,8,9),true,(147477/1000000)⟩, ⟨areaIndex (2,5,8),false,(24017/40000)⟩, ⟨areaIndex (1,3,8),true,(125009/500000)⟩,
   ⟨areaIndex (4,7,8),true,(12979/125000)⟩, ⟨areaIndex (2,3,4),false,(74081/250000)⟩, ⟨areaIndex (0,2,5),true,(101201/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 21, 218, 219, 225, 216, 215],⟨areaIndex (3,4,7),true,(2124/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[193, 212, 214, 216, 242, 241, 12],⟨areaIndex (0,2,8),true,(90443/200000)⟩⟩,
   .regular ⟨.polynomial 28,[220, 11],⟨areaIndex (2,4,5),true,(351841/500000)⟩⟩, .regular ⟨.polynomial 29,[240, 4, 214],⟨areaIndex (0,4,5),true,(50753/125000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 234, 4],⟨areaIndex (1,2,3),true,(22109/62500)⟩⟩, .regular ⟨.polynomial 40,[16, 223, 3, 224, 12],⟨areaIndex (0,2,7),true,(132743/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 224, 30, 225, 13],⟨areaIndex (2,4,7),true,(133791/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 223, 238, 232, 172],⟨areaIndex (1,3,4),true,(252691/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[232, 222, 230, 224, 18],⟨areaIndex (3,5,9),true,(138921/500000)⟩⟩, .regular ⟨.polynomial 6,[249, 225, 5, 234, 203],⟨areaIndex (0,3,4),true,(258409/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 221, 6, 23, 204],⟨areaIndex (0,5,8),true,(44111/200000)⟩⟩, .regular ⟨.polynomial 42,[236, 0, 227, 9, 235, 248, 205],⟨areaIndex (0,3,8),true,(49387/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(49387/200000)⟩, ⟨areaIndex (0,5,8),true,(44111/200000)⟩, ⟨areaIndex (0,3,4),true,(258409/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(138921/500000)⟩, ⟨areaIndex (1,3,4),true,(252691/1000000)⟩, ⟨areaIndex (2,4,7),true,(133791/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(132743/1000000)⟩, ⟨areaIndex (1,2,3),true,(22109/62500)⟩, ⟨areaIndex (0,4,5),true,(50753/125000)⟩,
   ⟨areaIndex (2,4,5),true,(351841/500000)⟩, ⟨areaIndex (0,2,8),true,(90443/200000)⟩, ⟨areaIndex (3,4,7),true,(2124/15625)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[231, 20, 230, 243, 25, 242, 213],⟨areaIndex (5,7,8),true,(37963/200000)⟩⟩, .regular ⟨.polynomial 16,[259, 6, 243, 253, 165, 238, 213],⟨areaIndex (0,3,7),true,(12323/100000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 233, 13, 26, 244, 11, 179],⟨areaIndex (1,4,7),true,(95003/500000)⟩⟩, .regular ⟨.polynomial 37,[240, 224, 231, 232, 12, 17, 180],⟨areaIndex (4,7,9),true,(92769/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 251, 18],⟨areaIndex (0,3,9),true,(17563/50000)⟩⟩, .regular ⟨.polynomial 18,[254, 6, 228],⟨areaIndex (0,4,5),true,(81311/200000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 3, 11],⟨areaIndex (1,2,4),true,(455151/1000000)⟩⟩, .regular ⟨.polynomial 21,[238, 237, 6],⟨areaIndex (2,5,8),true,(75163/200000)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (1,2,5),true,(22109/62500)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(81311/200000)⟩⟩,
   .regular ⟨.polynomial 27,[19],⟨areaIndex (2,3,4),false,(148159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[230, 23, 9, 17, 260, 47, 238],⟨areaIndex (4,7,8),true,(20767/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20767/200000)⟩, ⟨areaIndex (2,3,4),false,(148159/500000)⟩, ⟨areaIndex (0,2,5),true,(81311/200000)⟩,
   ⟨areaIndex (1,2,5),true,(22109/62500)⟩, ⟨areaIndex (2,5,8),true,(75163/200000)⟩, ⟨areaIndex (1,2,4),true,(455151/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(81311/200000)⟩, ⟨areaIndex (0,3,9),true,(17563/50000)⟩, ⟨areaIndex (4,7,9),true,(92769/500000)⟩,
   ⟨areaIndex (1,4,7),true,(95003/500000)⟩, ⟨areaIndex (0,3,7),true,(12323/100000)⟩, ⟨areaIndex (5,7,8),true,(37963/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[185, 242, 27, 18, 7, 246, 30],⟨areaIndex (3,7,9),true,(135047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[228, 236, 14, 262, 271, 17, 256],⟨areaIndex (1,3,8),true,(62557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[229, 237, 15, 263, 4, 220],⟨areaIndex (2,5,8),false,(600209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[230, 238, 16, 264, 10, 241, 18],⟨areaIndex (3,8,9),true,(147489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[230, 12, 263, 32, 275, 9, 261],⟨areaIndex (1,2,7),true,(131401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[230, 29, 259, 0, 274, 269, 19],⟨areaIndex (0,4,7),true,(126529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[231, 30, 260, 1, 176, 28, 18],⟨areaIndex (0,7,8),true,(102411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[225, 242, 11, 55, 9, 13],⟨areaIndex (0,5,8),true,(2763/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 19, 250, 251, 256, 190],⟨areaIndex (2,3,7),true,(32359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 20, 251, 252, 30, 57],⟨areaIndex (2,4,7),true,(133839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 21, 252, 253, 259, 250, 249],⟨areaIndex (3,4,7),true,(67981/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[227, 246, 248, 250, 276, 275, 13],⟨areaIndex (0,2,8),true,(453139/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(453139/1000000)⟩, ⟨areaIndex (3,4,7),true,(67981/500000)⟩, ⟨areaIndex (2,4,7),true,(133839/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32359/250000)⟩, ⟨areaIndex (0,5,8),true,(2763/12500)⟩, ⟨areaIndex (0,7,8),true,(102411/500000)⟩,
   ⟨areaIndex (0,4,7),true,(126529/500000)⟩, ⟨areaIndex (1,2,7),true,(131401/1000000)⟩, ⟨areaIndex (3,8,9),true,(147489/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(600209/1000000)⟩, ⟨areaIndex (1,3,8),true,(62557/250000)⟩, ⟨areaIndex (3,7,9),true,(135047/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[254, 12],⟨areaIndex (2,4,5),true,(140737/200000)⟩⟩, .regular ⟨.polynomial 29,[274, 5, 248],⟨areaIndex (0,4,5),true,(1272/3125)⟩⟩,
   .regular ⟨.polynomial 30,[9, 268, 5],⟨areaIndex (1,2,3),true,(353837/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 257, 3, 258, 12],⟨areaIndex (0,2,7),true,(66603/500000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 256, 271, 265, 205],⟨areaIndex (1,3,4),true,(252727/1000000)⟩⟩, .regular ⟨.polynomial 34,[265, 255, 263, 257, 18],⟨areaIndex (3,5,9),true,(34731/125000)⟩⟩,
   .regular ⟨.polynomial 6,[282, 258, 4, 267, 236],⟨areaIndex (0,3,4),true,(64643/250000)⟩⟩, .regular ⟨.polynomial 7,[283, 254, 280, 6, 246],⟨areaIndex (2,4,8),true,(1601/10000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 255, 6, 24, 238],⟨areaIndex (0,5,8),true,(55313/250000)⟩⟩, .regular ⟨.polynomial 42,[270, 0, 261, 9, 269, 282, 239],⟨areaIndex (0,3,8),true,(49469/200000)⟩⟩,
   .regular ⟨.polynomial 14,[265, 20, 264, 277, 26, 276, 247],⟨areaIndex (5,7,8),true,(189869/1000000)⟩⟩, .regular ⟨.polynomial 16,[293, 13, 277, 287, 199, 272, 247],⟨areaIndex (0,3,7),true,(123241/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(123241/1000000)⟩, ⟨areaIndex (5,7,8),true,(189869/1000000)⟩, ⟨areaIndex (0,3,8),true,(49469/200000)⟩,
   ⟨areaIndex (0,5,8),true,(55313/250000)⟩, ⟨areaIndex (2,4,8),true,(1601/10000)⟩, ⟨areaIndex (0,3,4),true,(64643/250000)⟩,
   ⟨areaIndex (3,5,9),true,(34731/125000)⟩, ⟨areaIndex (1,3,4),true,(252727/1000000)⟩, ⟨areaIndex (0,2,7),true,(66603/500000)⟩,
   ⟨areaIndex (1,2,3),true,(353837/1000000)⟩, ⟨areaIndex (0,4,5),true,(1272/3125)⟩, ⟨areaIndex (2,4,5),true,(140737/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[7, 267, 13, 27, 278, 11, 213],⟨areaIndex (1,4,7),true,(23759/125000)⟩⟩, .regular ⟨.polynomial 37,[274, 258, 265, 266, 12, 24, 214],⟨areaIndex (4,7,9),true,(37111/200000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 285, 25],⟨areaIndex (0,3,9),true,(43911/125000)⟩⟩, .regular ⟨.polynomial 18,[288, 6, 262],⟨areaIndex (0,4,5),true,(101813/250000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 3, 18],⟨areaIndex (1,2,4),true,(28457/62500)⟩⟩, .regular ⟨.polynomial 21,[272, 271, 6],⟨areaIndex (2,5,8),true,(375869/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (1,2,5),true,(353837/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(101813/250000)⟩⟩,
   .regular ⟨.polynomial 27,[19],⟨areaIndex (2,3,4),false,(59263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[264, 24, 9, 17, 294, 13, 272],⟨areaIndex (4,7,8),true,(25959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[219, 276, 27, 18, 7, 280, 30],⟨areaIndex (3,7,9),true,(67543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[262, 270, 14, 296, 305, 18, 290],⟨areaIndex (1,3,8),true,(250311/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(250311/1000000)⟩, ⟨areaIndex (3,7,9),true,(67543/500000)⟩, ⟨areaIndex (4,7,8),true,(25959/250000)⟩,
   ⟨areaIndex (2,3,4),false,(59263/200000)⟩, ⟨areaIndex (0,2,5),true,(101813/250000)⟩, ⟨areaIndex (1,2,5),true,(353837/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(375869/1000000)⟩, ⟨areaIndex (1,2,4),true,(28457/62500)⟩, ⟨areaIndex (0,4,5),true,(101813/250000)⟩,
   ⟨areaIndex (0,3,9),true,(43911/125000)⟩, ⟨areaIndex (4,7,9),true,(37111/200000)⟩, ⟨areaIndex (1,4,7),true,(23759/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[263, 271, 15, 297, 4, 254],⟨areaIndex (2,5,8),false,(150031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[264, 272, 16, 298, 10, 275, 19],⟨areaIndex (3,8,9),true,(73747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[264, 12, 297, 32, 309, 9, 295],⟨areaIndex (1,2,7),true,(65709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[264, 30, 293, 0, 308, 303, 20],⟨areaIndex (0,4,7),true,(253097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[265, 31, 294, 1, 210, 28, 18],⟨areaIndex (0,7,8),true,(205057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[259, 276, 11, 21, 9, 13],⟨areaIndex (0,5,8),true,(44289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 19, 284, 285, 290, 224],⟨areaIndex (2,3,7),true,(25891/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 20, 285, 286, 30, 23],⟨areaIndex (2,4,7),true,(133859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 21, 286, 287, 293, 284, 283],⟨areaIndex (3,4,7),true,(33993/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[261, 280, 282, 284, 310, 309, 13],⟨areaIndex (0,2,8),true,(226753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[262, 281, 283, 285, 13, 235],⟨areaIndex (2,3,8),false,(450371/1000000)⟩⟩, .regular ⟨.polynomial 28,[289, 13],⟨areaIndex (2,4,5),true,(351843/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(351843/500000)⟩, ⟨areaIndex (2,3,8),false,(450371/1000000)⟩, ⟨areaIndex (0,2,8),true,(226753/500000)⟩,
   ⟨areaIndex (3,4,7),true,(33993/250000)⟩, ⟨areaIndex (2,4,7),true,(133859/1000000)⟩, ⟨areaIndex (2,3,7),true,(25891/200000)⟩,
   ⟨areaIndex (0,5,8),true,(44289/200000)⟩, ⟨areaIndex (0,7,8),true,(205057/1000000)⟩, ⟨areaIndex (0,4,7),true,(253097/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(65709/500000)⟩, ⟨areaIndex (3,8,9),true,(73747/500000)⟩, ⟨areaIndex (2,5,8),false,(150031/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[309, 6, 283],⟨areaIndex (0,4,5),true,(81489/200000)⟩⟩, .regular ⟨.polynomial 30,[10, 303, 6],⟨areaIndex (1,2,3),true,(353873/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 292, 4, 293, 13],⟨areaIndex (0,2,7),true,(133389/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 291, 306, 300, 240],⟨areaIndex (1,3,4),true,(252741/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[300, 290, 298, 292, 19],⟨areaIndex (3,5,9),true,(277851/1000000)⟩⟩, .regular ⟨.polynomial 6,[317, 293, 4, 302, 271],⟨areaIndex (0,3,4),true,(64659/250000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 289, 5, 24, 272],⟨areaIndex (0,5,8),true,(221529/1000000)⟩⟩, .regular ⟨.polynomial 42,[304, 0, 295, 9, 303, 316, 273],⟨areaIndex (0,3,8),true,(61877/250000)⟩⟩,
   .regular ⟨.polynomial 14,[299, 20, 298, 311, 26, 310, 281],⟨areaIndex (5,7,8),true,(18989/100000)⟩⟩, .regular ⟨.polynomial 16,[327, 13, 311, 321, 233, 306, 281],⟨areaIndex (0,3,7),true,(61623/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 301, 13, 27, 312, 10, 247],⟨areaIndex (1,4,7),true,(11881/62500)⟩⟩, .regular ⟨.polynomial 37,[308, 292, 299, 300, 11, 24, 248],⟨areaIndex (4,7,9),true,(185593/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(185593/1000000)⟩, ⟨areaIndex (1,4,7),true,(11881/62500)⟩, ⟨areaIndex (0,3,7),true,(61623/500000)⟩,
   ⟨areaIndex (5,7,8),true,(18989/100000)⟩, ⟨areaIndex (0,3,8),true,(61877/250000)⟩, ⟨areaIndex (0,5,8),true,(221529/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(64659/250000)⟩, ⟨areaIndex (3,5,9),true,(277851/1000000)⟩, ⟨areaIndex (1,3,4),true,(252741/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(133389/1000000)⟩, ⟨areaIndex (1,2,3),true,(353873/1000000)⟩, ⟨areaIndex (0,4,5),true,(81489/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[2, 319, 25],⟨areaIndex (0,3,9),true,(87833/250000)⟩⟩, .regular ⟨.polynomial 18,[322, 6, 296],⟨areaIndex (0,4,5),true,(407529/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 3, 18],⟨areaIndex (1,2,4),true,(455373/1000000)⟩⟩, .regular ⟨.polynomial 21,[306, 305, 6],⟨areaIndex (2,5,8),true,(37589/100000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (1,2,5),true,(353873/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(407529/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18],⟨areaIndex (2,3,4),false,(148157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[252, 309, 26, 16, 6, 313, 29],⟨areaIndex (3,7,9),true,(67553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[295, 303, 13, 329, 338, 16, 323],⟨areaIndex (1,3,8),true,(31293/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[296, 304, 14, 330, 3, 287],⟨areaIndex (2,5,8),false,(60009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[297, 305, 15, 331, 9, 308, 17],⟨areaIndex (3,8,9),true,(147499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[297, 11, 330, 31, 342, 8, 328],⟨areaIndex (1,2,7),true,(5257/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5257/40000)⟩, ⟨areaIndex (3,8,9),true,(147499/1000000)⟩, ⟨areaIndex (2,5,8),false,(60009/100000)⟩,
   ⟨areaIndex (1,3,8),true,(31293/125000)⟩, ⟨areaIndex (3,7,9),true,(67553/500000)⟩, ⟨areaIndex (2,3,4),false,(148157/500000)⟩,
   ⟨areaIndex (0,2,5),true,(407529/1000000)⟩, ⟨areaIndex (1,2,5),true,(353873/1000000)⟩, ⟨areaIndex (2,5,8),true,(37589/100000)⟩,
   ⟨areaIndex (1,2,4),true,(455373/1000000)⟩, ⟨areaIndex (0,4,5),true,(407529/1000000)⟩, ⟨areaIndex (0,3,9),true,(87833/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[297, 29, 326, 0, 341, 336, 18],⟨areaIndex (0,4,7),true,(31639/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[298, 30, 327, 1, 243, 27, 17],⟨areaIndex (0,7,8),true,(4103/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[292, 309, 10, 54, 8, 12],⟨areaIndex (0,5,8),true,(44321/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 18, 317, 318, 323, 257],⟨areaIndex (2,3,7),true,(64731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 19, 318, 319, 28, 56],⟨areaIndex (2,4,7),true,(66933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 20, 319, 320, 326, 317, 316],⟨areaIndex (3,4,7),true,(16997/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[294, 313, 315, 317, 343, 342, 12],⟨areaIndex (0,2,8),true,(453653/1000000)⟩⟩, .regular ⟨.polynomial 29,[340, 4, 314],⟨areaIndex (0,4,5),true,(81521/200000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 334, 4],⟨areaIndex (1,2,3),true,(353887/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 323, 2, 324, 11],⟨areaIndex (0,2,7),true,(133463/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 322, 337, 331, 271],⟨areaIndex (1,3,4),true,(252747/1000000)⟩⟩, .regular ⟨.polynomial 6,[347, 323, 3, 332, 301],⟨areaIndex (0,3,4),true,(129331/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(129331/500000)⟩, ⟨areaIndex (1,3,4),true,(252747/1000000)⟩, ⟨areaIndex (0,2,7),true,(133463/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(353887/1000000)⟩, ⟨areaIndex (0,4,5),true,(81521/200000)⟩, ⟨areaIndex (0,2,8),true,(453653/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(16997/125000)⟩, ⟨areaIndex (2,4,7),true,(66933/500000)⟩, ⟨areaIndex (2,3,7),true,(64731/500000)⟩,
   ⟨areaIndex (0,5,8),true,(44321/200000)⟩, ⟨areaIndex (0,7,8),true,(4103/20000)⟩, ⟨areaIndex (0,4,7),true,(31639/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[18, 319, 4, 20, 302],⟨areaIndex (0,5,8),true,(110819/500000)⟩⟩, .regular ⟨.polynomial 14,[328, 16, 327, 340, 21, 339, 310],⟨areaIndex (5,7,8),true,(94949/500000)⟩⟩,
   .regular ⟨.polynomial 16,[356, 9, 340, 350, 262, 335, 310],⟨areaIndex (0,3,7),true,(123247/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 330, 9, 22, 341, 39, 276],⟨areaIndex (1,4,7),true,(95053/500000)⟩⟩,
   .regular ⟨.polynomial 37,[337, 321, 328, 329, 40, 20, 277],⟨areaIndex (4,7,9),true,(185613/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 348, 21],⟨areaIndex (0,3,9),true,(351353/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[351, 5, 325],⟨areaIndex (0,4,5),true,(203819/500000)⟩⟩, .regular ⟨.polynomial 38,[19, 3, 14],⟨areaIndex (1,2,4),true,(455397/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[335, 334, 6],⟨areaIndex (2,5,8),true,(187949/500000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(353887/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(203819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[280, 337, 21, 13, 5, 341, 24],⟨areaIndex (3,7,9),true,(27023/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(27023/200000)⟩, ⟨areaIndex (0,2,5),true,(203819/500000)⟩, ⟨areaIndex (1,2,5),true,(353887/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(187949/500000)⟩, ⟨areaIndex (1,2,4),true,(455397/1000000)⟩, ⟨areaIndex (0,4,5),true,(203819/500000)⟩,
   ⟨areaIndex (0,3,9),true,(351353/1000000)⟩, ⟨areaIndex (4,7,9),true,(185613/1000000)⟩, ⟨areaIndex (1,4,7),true,(95053/500000)⟩,
   ⟨areaIndex (0,3,7),true,(123247/1000000)⟩, ⟨areaIndex (5,7,8),true,(94949/500000)⟩, ⟨areaIndex (0,5,8),true,(110819/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[323, 331, 11, 357, 1, 314],⟨areaIndex (2,5,8),false,(150019/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[323, 8, 356, 24, 368, 5, 354],⟨areaIndex (1,2,7),true,(131427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[323, 22, 352, 0, 367, 362, 14],⟨areaIndex (0,4,7),true,(253117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[317, 334, 6, 79, 4, 8],⟨areaIndex (0,5,8),true,(55417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 14, 342, 343, 348, 282],⟨areaIndex (2,3,7),true,(25893/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 15, 343, 344, 53, 81],⟨areaIndex (2,4,7),true,(133869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 16, 344, 345, 351, 342, 341],⟨areaIndex (3,4,7),true,(67989/500000)⟩⟩, .regular ⟨.polynomial 29,[364, 3, 338],⟨areaIndex (0,4,5),true,(101917/250000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 358, 3],⟨areaIndex (1,2,3),true,(88473/250000)⟩⟩, .regular ⟨.polynomial 31,[359, 355, 9],⟨areaIndex (1,3,9),true,(64223/200000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 346, 361, 355, 295],⟨areaIndex (1,3,4),true,(252749/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 342, 3, 14, 325],⟨areaIndex (0,5,8),true,(221681/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(221681/1000000)⟩, ⟨areaIndex (1,3,4),true,(252749/1000000)⟩, ⟨areaIndex (1,3,9),true,(64223/200000)⟩,
   ⟨areaIndex (1,2,3),true,(88473/250000)⟩, ⟨areaIndex (0,4,5),true,(101917/250000)⟩, ⟨areaIndex (3,4,7),true,(67989/500000)⟩,
   ⟨areaIndex (2,4,7),true,(133869/1000000)⟩, ⟨areaIndex (2,3,7),true,(25893/200000)⟩, ⟨areaIndex (0,5,8),true,(55417/250000)⟩,
   ⟨areaIndex (0,4,7),true,(253117/1000000)⟩, ⟨areaIndex (1,2,7),true,(131427/1000000)⟩, ⟨areaIndex (2,5,8),false,(150019/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 16,[378, 6, 362, 372, 284, 357, 332],⟨areaIndex (0,3,7),true,(7703/62500)⟩⟩, .regular ⟨.polynomial 36,[2, 352, 6, 15, 363, 61, 298],⟨areaIndex (1,4,7),true,(190109/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[359, 343, 350, 351, 62, 14, 299],⟨areaIndex (4,7,9),true,(92811/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 370, 15],⟨areaIndex (0,3,9),true,(351363/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[373, 4, 347],⟨areaIndex (0,4,5),true,(407681/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 3, 11],⟨areaIndex (1,2,4),true,(91081/200000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (0,2,5),true,(407681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[341, 4, 374, 16, 386, 1, 372],⟨areaIndex (1,2,7),true,(32857/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32857/250000)⟩, ⟨areaIndex (0,2,5),true,(407681/1000000)⟩, ⟨areaIndex (1,2,4),true,(91081/200000)⟩,
   ⟨areaIndex (0,4,5),true,(407681/1000000)⟩, ⟨areaIndex (0,3,9),true,(351363/1000000)⟩, ⟨areaIndex (4,7,9),true,(92811/500000)⟩,
   ⟨areaIndex (1,4,7),true,(190109/1000000)⟩, ⟨areaIndex (0,3,7),true,(7703/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(407681/1000000)⟩, ⟨areaIndex (0,3,9),true,(351363/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(32857/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(64223/200000)⟩,
   ⟨areaIndex (2,3,4),false,(148157/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,8),false,(450371/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmmpStage0
