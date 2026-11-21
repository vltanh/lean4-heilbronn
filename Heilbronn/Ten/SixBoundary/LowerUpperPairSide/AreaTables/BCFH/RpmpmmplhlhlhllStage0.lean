module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLHLHLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31657/250000),(140267/400000)), ((1331/12500),(568129/2000000)), ((130161/200000),(840919/1000000)), ((1127541/2000000),(711211/1000000)), ((130161/200000),(840919/1000000)), ((1545591/2000000),(3545591/4000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((104659/250000),(639959/1000000)), ((402621/1000000),(301399/500000)), ((845329/2000000),(39247/62500)), ((734537/1000000),(889407/1000000)), ((42187/50000),(1)), ((31657/250000),(218679/800000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(479517843141/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(16119103759/40000000000)⟩, ⟨areaIndex (2,5,9),false,(97484479111/200000000000)⟩,
   ⟨areaIndex (2,5,8),false,(1166678611569/2000000000000)⟩, ⟨areaIndex (2,4,5),false,(840919/1000000)⟩, ⟨areaIndex (2,3,5),false,(617908269733/800000000000)⟩,
   ⟨areaIndex (1,5,9),false,(1283000457/1562500000)⟩, ⟨areaIndex (1,3,5),false,(43387193243/50000000000)⟩, ⟨areaIndex (1,3,4),false,(46931649807/80000000000)⟩,
   ⟨areaIndex (1,2,4),false,(734439/1000000)⟩, ⟨areaIndex (0,5,9),false,(3039079/4000000)⟩, ⟨areaIndex (0,4,5),false,(2555619273601/4000000000000)⟩,
   ⟨areaIndex (0,3,8),false,(462411507047/800000000000)⟩, ⟨areaIndex (0,3,5),false,(3039079/4000000)⟩, ⟨areaIndex (0,3,4),false,(47110198023/80000000000)⟩,
   ⟨areaIndex (0,2,5),false,(2555619273601/4000000000000)⟩, ⟨areaIndex (0,2,4),false,(840919/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(24741305843/50000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(1161687/4000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(23880896241/40000000000)⟩, ⟨areaIndex (2,3,4),true,(159081/1000000)⟩, ⟨areaIndex (1,5,9),true,(374788181893/800000000000)⟩,
   ⟨areaIndex (1,5,8),true,(631530683873/2000000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(42170552843/80000000000)⟩,
   ⟨areaIndex (1,3,5),true,(57073513431/80000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(733481/2000000)⟩,
   ⟨areaIndex (1,2,3),true,(827029900221/4000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩,
   ⟨areaIndex (0,5,7),true,(2761218397/15625000000)⟩, ⟨areaIndex (0,4,9),true,(95709957223/160000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(4442277259/20000000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(26383/62500)⟩,
   ⟨areaIndex (0,3,4),true,(692289241047/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(318431114801/800000000000)⟩, ⟨areaIndex (0,2,4),true,(130161/200000)⟩,
   ⟨areaIndex (0,2,3),true,(32889801977/80000000000)⟩, ⟨areaIndex (0,1,9),true,(1335513859/12500000000)⟩, ⟨areaIndex (0,1,8),true,(59125655313/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1754067861/10000000000)⟩,
   ⟨areaIndex (0,1,3),true,(865874667/5000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (479517843141/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (16119103759/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (97484479111/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (1166678611569/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (840919/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (617908269733/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1283000457/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (43387193243/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (46931649807/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (734439/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (3039079/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (2555619273601/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (462411507047/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (3039079/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47110198023/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (2555619273601/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (840919/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (24741305843/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (1161687/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (23880896241/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (159081/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (374788181893/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (631530683873/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (42170552843/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (57073513431/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (733481/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (827029900221/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (2761218397/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (95709957223/160000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (4442277259/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (26383/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (692289241047/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (318431114801/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (130161/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (32889801977/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (1335513859/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (59125655313/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1754067861/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (865874667/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 4 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 1 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 4 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 0 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 8 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 1 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 0 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(3,4,5),(4,5,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(3,4,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation38 : Relation := .fan (0,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 3 1 4 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 4 0 3 7 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (3,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 44, 20],⟨areaIndex (0,4,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 1,[46, 44, 18],⟨areaIndex (0,5,9),true,(362717/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 30, 34, 33, 7],⟨areaIndex (2,4,9),true,(4407/31250)⟩⟩, .regular ⟨.polynomial 3,[34, 30, 33, 32, 6],⟨areaIndex (2,4,7),true,(125469/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 26, 43, 36, 9],⟨areaIndex (1,3,9),true,(81821/500000)⟩⟩, .regular ⟨.polynomial 5,[64, 25, 52, 43, 16],⟨areaIndex (1,4,8),true,(51131/500000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 26, 53, 37, 17],⟨areaIndex (2,4,8),true,(195751/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 26, 53, 27, 18],⟨areaIndex (4,8,9),true,(1591/10000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 28, 7, 31, 9],⟨areaIndex (0,5,8),true,(2269/12500)⟩⟩, .regular ⟨.polynomial 9,[42, 29, 40, 32, 10],⟨areaIndex (2,5,8),true,(37243/125000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 27, 39, 32, 12],⟨areaIndex (3,5,7),true,(169323/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 60, 7, 71, 48, 65, 25],⟨areaIndex (1,2,7),true,(159743/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(159743/1000000)⟩, ⟨areaIndex (3,5,7),true,(169323/1000000)⟩, ⟨areaIndex (2,5,8),true,(37243/125000)⟩,
   ⟨areaIndex (0,5,8),true,(2269/12500)⟩, ⟨areaIndex (4,8,9),true,(1591/10000)⟩, ⟨areaIndex (2,4,8),true,(195751/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(51131/500000)⟩, ⟨areaIndex (1,3,9),true,(81821/500000)⟩, ⟨areaIndex (2,4,7),true,(125469/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(4407/31250)⟩, ⟨areaIndex (0,5,9),true,(362717/1000000)⟩, ⟨areaIndex (0,4,5),true,(182209/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 61, 33, 72, 49, 62, 26],⟨areaIndex (1,5,7),true,(231961/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 61, 30, 73, 48, 62, 26],⟨areaIndex (1,7,9),true,(29271/200000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 68, 41, 65, 7, 63, 26],⟨areaIndex (2,4,7),true,(19167/125000)⟩⟩, .regular ⟨.polynomial 15,[44, 63, 32, 69, 43, 64, 28],⟨areaIndex (2,7,9),true,(55831/500000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 64, 33, 67, 35, 65, 29],⟨areaIndex (4,7,9),true,(184503/1000000)⟩⟩, .regular ⟨.polynomial 17,[67, 54, 6, 76, 66, 55, 25],⟨areaIndex (0,5,7),true,(25139/125000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 12, 45, 56, 8, 55, 27],⟨areaIndex (5,7,8),true,(58713/500000)⟩⟩, .regular ⟨.polynomial 19,[79, 39, 58, 66, 77, 44, 32],⟨areaIndex (1,4,8),true,(119907/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 37, 69, 55, 77, 42, 30],⟨areaIndex (1,3,7),true,(114091/1000000)⟩⟩, .regular ⟨.polynomial 21,[80, 38, 58, 19, 78, 40, 27],⟨areaIndex (0,4,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 39, 0, 44, 71, 41, 32],⟨areaIndex (3,4,7),true,(147659/1000000)⟩⟩, .regular ⟨.polynomial 23,[72, 1, 0],⟨areaIndex (0,3,4),true,(7153/20000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(7153/20000)⟩, ⟨areaIndex (3,4,7),true,(147659/1000000)⟩, ⟨areaIndex (0,4,7),true,(116991/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(114091/1000000)⟩, ⟨areaIndex (1,4,8),true,(119907/1000000)⟩, ⟨areaIndex (5,7,8),true,(58713/500000)⟩,
   ⟨areaIndex (0,5,7),true,(25139/125000)⟩, ⟨areaIndex (4,7,9),true,(184503/1000000)⟩, ⟨areaIndex (2,7,9),true,(55831/500000)⟩,
   ⟨areaIndex (2,4,7),true,(19167/125000)⟩, ⟨areaIndex (1,7,9),true,(29271/200000)⟩, ⟨areaIndex (1,5,7),true,(231961/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 6, 13],⟨areaIndex (0,3,5),true,(92687/200000)⟩⟩, .regular ⟨.polynomial 25,[72, 16, 45],⟨areaIndex (0,4,5),true,(2297/6250)⟩⟩,
   .regular ⟨.polynomial 26,[14, 63, 11],⟨areaIndex (1,2,4),true,(406079/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 64, 4],⟨areaIndex (1,3,4),true,(1419/4000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 64, 48],⟨areaIndex (1,4,5),true,(16521/31250)⟩⟩, .regular ⟨.polynomial 29,[66, 15, 12],⟨areaIndex (1,4,9),true,(211929/500000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 57, 11],⟨areaIndex (2,5,8),true,(151713/500000)⟩⟩, .regular ⟨.polynomial 31,[60, 15, 48],⟨areaIndex (2,5,9),true,(148831/500000)⟩⟩,
   .regular ⟨.polynomial 32,[52, 50, 13],⟨areaIndex (4,5,7),true,(151713/500000)⟩⟩, .support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 34] ⟨areaIndex (3,5,7),true,(183901/1000000)⟩,
   .support 34 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [60, 34] ⟨areaIndex (3,4,7),true,(74111/500000)⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(2297/6250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(2297/6250)⟩, ⟨areaIndex (3,4,7),true,(74111/500000)⟩, ⟨areaIndex (3,5,7),true,(183901/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(151713/500000)⟩, ⟨areaIndex (2,5,9),true,(148831/500000)⟩, ⟨areaIndex (2,5,8),true,(151713/500000)⟩,
   ⟨areaIndex (1,4,9),true,(211929/500000)⟩, ⟨areaIndex (1,4,5),true,(16521/31250)⟩, ⟨areaIndex (1,3,4),true,(1419/4000)⟩,
   ⟨areaIndex (1,2,4),true,(406079/1000000)⟩, ⟨areaIndex (0,4,5),true,(2297/6250)⟩, ⟨areaIndex (0,3,5),true,(92687/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[62],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 37,[68],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[52, 3, 16, 87, 86, 84],⟨areaIndex (0,7,9),true,(138597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[53, 4, 17, 88, 100, 81, 12],⟨areaIndex (1,2,7),true,(165043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[54, 5, 18, 89, 95, 35, 10],⟨areaIndex (1,7,9),true,(168191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[54, 7, 23, 90, 101, 80],⟨areaIndex (1,3,7),true,(129243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[55, 8, 24, 91, 96, 75],⟨areaIndex (2,3,7),true,(17259/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[54, 63, 34, 90, 59, 58],⟨areaIndex (0,2,8),false,(172277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[55, 64, 35, 91, 98, 78, 77],⟨areaIndex (2,3,8),true,(64879/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[56, 65, 36, 92, 9, 49],⟨areaIndex (2,5,8),false,(135653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[57, 66, 37, 93, 94, 70, 68],⟨areaIndex (3,8,9),true,(140531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[57, 64, 8, 29, 23, 73, 71],⟨areaIndex (3,4,7),true,(39831/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(39831/250000)⟩, ⟨areaIndex (3,8,9),true,(140531/1000000)⟩, ⟨areaIndex (2,5,8),false,(135653/250000)⟩,
   ⟨areaIndex (2,3,8),true,(64879/250000)⟩, ⟨areaIndex (0,2,8),false,(172277/250000)⟩, ⟨areaIndex (2,3,7),true,(17259/100000)⟩,
   ⟨areaIndex (1,3,7),true,(129243/1000000)⟩, ⟨areaIndex (1,7,9),true,(168191/1000000)⟩, ⟨areaIndex (1,2,7),true,(165043/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(138597/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,4, true⟩,[57, 33, 85, 8, 107, 101],⟨areaIndex (0,4,7),true,(119031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[58, 34, 86, 9, 105, 101, 96],⟨areaIndex (0,7,8),true,(68449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[58, 2, 87, 8, 108, 25, 24],⟨areaIndex (0,5,7),true,(212203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[58, 17, 38, 9, 91, 83, 19],⟨areaIndex (2,7,9),true,(61741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[58, 69, 11, 39, 24, 78, 76],⟨areaIndex (3,4,7),true,(20093/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 19, 82, 10, 114, 113, 111],⟨areaIndex (0,1,7),true,(103341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 35, 81, 83, 86, 76, 7],⟨areaIndex (3,7,9),true,(134983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 36, 82, 84, 52, 74, 47],⟨areaIndex (4,7,9),true,(204761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[58, 73, 4, 85, 11, 79, 9],⟨areaIndex (3,7,8),true,(1673/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[58, 77, 80, 82, 117, 116, 115],⟨areaIndex (0,1,8),true,(3263/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[59, 78, 81, 83, 33, 32],⟨areaIndex (0,5,8),true,(191769/1000000)⟩⟩, .regular ⟨.polynomial 38,[108, 10, 6],⟨areaIndex (0,3,4),true,(14911/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(14911/40000)⟩, ⟨areaIndex (0,5,8),true,(191769/1000000)⟩, ⟨areaIndex (0,1,8),true,(3263/25000)⟩,
   ⟨areaIndex (3,7,8),true,(1673/12500)⟩, ⟨areaIndex (4,7,9),true,(204761/1000000)⟩, ⟨areaIndex (3,7,9),true,(134983/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(103341/1000000)⟩, ⟨areaIndex (3,4,7),true,(20093/125000)⟩, ⟨areaIndex (2,7,9),true,(61741/500000)⟩,
   ⟨areaIndex (0,5,7),true,(212203/1000000)⟩, ⟨areaIndex (0,7,8),true,(68449/500000)⟩, ⟨areaIndex (0,4,7),true,(119031/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[109, 9, 26],⟨areaIndex (0,3,5),true,(30569/62500)⟩⟩, .regular ⟨.polynomial 40,[110, 11, 4],⟨areaIndex (0,3,8),true,(181869/500000)⟩⟩,
   .regular ⟨.polynomial 0,[109, 3, 82],⟨areaIndex (0,4,5),true,(377769/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 24, 80],⟨areaIndex (0,5,9),true,(2219/5000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 101, 11],⟨areaIndex (1,3,4),true,(382987/1000000)⟩⟩, .regular ⟨.polynomial 42,[102, 24, 9],⟨areaIndex (1,4,9),true,(14561/31250)⟩⟩,
   .regular ⟨.polynomial 43,[95, 14, 83],⟨areaIndex (2,5,9),true,(154741/500000)⟩⟩, .regular ⟨.polynomial 44,[121, 18, 120, 116, 81],⟨areaIndex (0,2,7),true,(185881/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[102, 1, 100, 99, 31],⟨areaIndex (2,4,9),true,(157801/1000000)⟩⟩, .regular ⟨.polynomial 45,[123, 93, 9, 101, 31],⟨areaIndex (0,3,9),true,(238243/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[112, 94, 5, 102, 32],⟨areaIndex (1,3,9),true,(44809/250000)⟩⟩, .regular ⟨.polynomial 47,[11, 91, 118, 97, 82],⟨areaIndex (3,4,8),true,(94873/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(94873/1000000)⟩, ⟨areaIndex (1,3,9),true,(44809/250000)⟩, ⟨areaIndex (0,3,9),true,(238243/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(157801/1000000)⟩, ⟨areaIndex (0,2,7),true,(185881/1000000)⟩, ⟨areaIndex (2,5,9),true,(154741/500000)⟩,
   ⟨areaIndex (1,4,9),true,(14561/31250)⟩, ⟨areaIndex (1,3,4),true,(382987/1000000)⟩, ⟨areaIndex (0,5,9),true,(2219/5000)⟩,
   ⟨areaIndex (0,4,5),true,(377769/1000000)⟩, ⟨areaIndex (0,3,8),true,(181869/500000)⟩, ⟨areaIndex (0,3,5),true,(30569/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[11, 92, 9, 95, 73],⟨areaIndex (0,5,8),true,(100029/500000)⟩⟩, .regular ⟨.polynomial 12,[44, 122, 40, 133, 110, 12, 87],⟨areaIndex (1,5,7),true,(49993/200000)⟩⟩,
   .regular ⟨.polynomial 48,[111, 4, 18, 134, 8, 123, 88],⟨areaIndex (1,7,9),true,(171427/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 112, 41, 134, 124, 46, 83],⟨areaIndex (0,5,7),true,(54083/250000)⟩⟩,
   .regular ⟨.polynomial 49,[125, 10, 21, 135, 6, 113, 84],⟨areaIndex (0,7,9),true,(75997/500000)⟩⟩, .regular ⟨.polynomial 18,[106, 57, 104, 48, 46, 114, 86],⟨areaIndex (5,7,8),true,(120549/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 98, 117, 125, 136, 6, 91],⟨areaIndex (1,4,8),true,(15017/125000)⟩⟩, .regular ⟨.polynomial 21,[138, 96, 116, 15, 25, 98, 85],⟨areaIndex (0,4,7),true,(66203/500000)⟩⟩,
   .regular ⟨.polynomial 23,[129, 0, 27],⟨areaIndex (0,3,4),true,(7723/20000)⟩⟩, .regular ⟨.polynomial 24,[130, 5, 47],⟨areaIndex (0,3,5),true,(493233/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[129, 9, 102],⟨areaIndex (0,4,5),true,(193029/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 119, 103],⟨areaIndex (1,4,5),true,(528901/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(528901/1000000)⟩, ⟨areaIndex (0,4,5),true,(193029/500000)⟩, ⟨areaIndex (0,3,5),true,(493233/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(7723/20000)⟩, ⟨areaIndex (0,4,7),true,(66203/500000)⟩, ⟨areaIndex (1,4,8),true,(15017/125000)⟩,
   ⟨areaIndex (5,7,8),true,(120549/1000000)⟩, ⟨areaIndex (0,7,9),true,(75997/500000)⟩, ⟨areaIndex (0,5,7),true,(54083/250000)⟩,
   ⟨areaIndex (1,7,9),true,(171427/1000000)⟩, ⟨areaIndex (1,5,7),true,(49993/200000)⟩, ⟨areaIndex (0,5,8),true,(100029/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[121, 9, 28],⟨areaIndex (1,4,9),true,(117297/250000)⟩⟩, .regular ⟨.polynomial 30,[114, 112, 7],⟨areaIndex (2,5,8),true,(306549/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 109, 106],⟨areaIndex (3,4,5),true,(280873/1000000)⟩⟩, .regular ⟨.polynomial 32,[107, 105, 9],⟨areaIndex (4,5,7),true,(306549/1000000)⟩⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 89] ⟨areaIndex (3,5,7),true,(185793/1000000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (0,2,5),true,(193029/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,5),false,(719127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[47, 118, 41, 23, 137, 22, 83],⟨areaIndex (4,7,9),true,(13599/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[106, 39, 12, 141, 146, 145],⟨areaIndex (0,2,7),true,(97609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[107, 40, 13, 142, 148, 22, 8],⟨areaIndex (1,7,9),true,(180343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[107, 5, 18, 143, 154, 133],⟨areaIndex (1,3,7),true,(64837/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[108, 6, 19, 144, 149, 128],⟨areaIndex (2,3,7),true,(86807/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(86807/500000)⟩, ⟨areaIndex (1,3,7),true,(64837/500000)⟩, ⟨areaIndex (1,7,9),true,(180343/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(97609/500000)⟩, ⟨areaIndex (4,7,9),true,(13599/62500)⟩, ⟨areaIndex (2,3,5),false,(719127/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(193029/500000)⟩, ⟨areaIndex (3,5,7),true,(185793/1000000)⟩, ⟨areaIndex (4,5,7),true,(306549/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(280873/1000000)⟩, ⟨areaIndex (2,5,8),true,(306549/1000000)⟩, ⟨areaIndex (1,4,9),true,(117297/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[107, 116, 23, 143, 6, 100],⟨areaIndex (2,5,8),false,(539913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[108, 117, 24, 144, 16, 10],⟨areaIndex (3,4,8),true,(24273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[109, 118, 25, 145, 28, 122, 120],⟨areaIndex (3,8,9),true,(71439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[109, 116, 22, 23, 18, 12, 123],⟨areaIndex (3,4,7),true,(166467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[110, 117, 23, 24, 38, 123, 1],⟨areaIndex (3,7,8),true,(140341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[109, 1, 138, 6, 159, 19, 18],⟨areaIndex (0,5,7),true,(110613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[110, 2, 139, 7, 44, 40, 149],⟨areaIndex (0,7,8),true,(73283/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[110, 14, 29, 8, 143, 135, 36],⟨areaIndex (2,7,9),true,(2507/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[110, 121, 10, 30, 39, 17, 128],⟨areaIndex (3,4,7),true,(83553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 16, 134, 9, 166, 165, 163],⟨areaIndex (0,1,7),true,(12921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 28, 133, 135, 138, 128, 7],⟨areaIndex (3,7,9),true,(135597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[108, 127, 130, 9, 25, 24],⟨areaIndex (0,5,8),true,(50731/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(50731/250000)⟩, ⟨areaIndex (3,7,9),true,(135597/1000000)⟩, ⟨areaIndex (0,1,7),true,(12921/125000)⟩,
   ⟨areaIndex (3,4,7),true,(83553/500000)⟩, ⟨areaIndex (2,7,9),true,(2507/20000)⟩, ⟨areaIndex (0,7,8),true,(73283/500000)⟩,
   ⟨areaIndex (0,5,7),true,(110613/500000)⟩, ⟨areaIndex (3,7,8),true,(140341/1000000)⟩, ⟨areaIndex (3,4,7),true,(166467/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(71439/500000)⟩, ⟨areaIndex (3,4,8),true,(24273/250000)⟩, ⟨areaIndex (2,5,8),false,(539913/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[157, 28, 3],⟨areaIndex (0,3,4),true,(6133/15625)⟩⟩, .regular ⟨.polynomial 39,[158, 7, 20],⟨areaIndex (0,3,5),true,(500019/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[159, 7, 9],⟨areaIndex (0,3,8),true,(379907/1000000)⟩⟩, .regular ⟨.polynomial 0,[158, 3, 131],⟨areaIndex (0,4,5),true,(97231/250000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 35, 129],⟨areaIndex (0,5,9),true,(23311/50000)⟩⟩, .regular ⟨.polynomial 41,[18, 150, 8],⟨areaIndex (1,3,4),true,(19489/50000)⟩⟩,
   .regular ⟨.polynomial 42,[151, 20, 22],⟨areaIndex (1,4,9),true,(490927/1000000)⟩⟩, .regular ⟨.polynomial 43,[144, 11, 132],⟨areaIndex (2,5,9),true,(6227/20000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 139, 136],⟨areaIndex (3,4,5),true,(70773/250000)⟩⟩, .regular ⟨.polynomial 2,[151, 1, 149, 148, 26],⟨areaIndex (2,4,9),true,(1269/8000)⟩⟩,
   .regular ⟨.polynomial 45,[172, 142, 9, 150, 80],⟨areaIndex (0,3,9),true,(244241/1000000)⟩⟩, .regular ⟨.polynomial 46,[161, 143, 5, 151, 81],⟨areaIndex (1,3,9),true,(1813/10000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(1813/10000)⟩, ⟨areaIndex (0,3,9),true,(244241/1000000)⟩, ⟨areaIndex (2,4,9),true,(1269/8000)⟩,
   ⟨areaIndex (3,4,5),true,(70773/250000)⟩, ⟨areaIndex (2,5,9),true,(6227/20000)⟩, ⟨areaIndex (1,4,9),true,(490927/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(19489/50000)⟩, ⟨areaIndex (0,5,9),true,(23311/50000)⟩, ⟨areaIndex (0,4,5),true,(97231/250000)⟩,
   ⟨areaIndex (0,3,8),true,(379907/1000000)⟩, ⟨areaIndex (0,3,5),true,(500019/1000000)⟩, ⟨areaIndex (0,3,4),true,(6133/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[11, 140, 167, 3, 131],⟨areaIndex (3,4,8),true,(98341/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 141, 9, 144, 122],⟨areaIndex (0,5,8),true,(6411/31250)⟩⟩,
   .regular ⟨.polynomial 12,[38, 171, 34, 182, 159, 12, 136],⟨areaIndex (1,5,7),true,(252643/1000000)⟩⟩, .regular ⟨.polynomial 49,[172, 8, 16, 182, 4, 160, 131],⟨areaIndex (0,7,9),true,(4909/31250)⟩⟩,
   .regular ⟨.polynomial 18,[153, 45, 151, 40, 38, 161, 133],⟨areaIndex (5,7,8),true,(121003/1000000)⟩⟩, .regular ⟨.polynomial 19,[185, 145, 164, 172, 183, 4, 138],⟨areaIndex (1,4,8),true,(120561/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[185, 143, 163, 13, 20, 145, 132],⟨areaIndex (0,4,7),true,(67481/500000)⟩⟩, .regular ⟨.polynomial 23,[176, 0, 22],⟨areaIndex (0,3,4),true,(98767/250000)⟩⟩,
   .regular ⟨.polynomial 25,[175, 6, 148],⟨areaIndex (0,4,5),true,(24447/62500)⟩⟩, .regular ⟨.polynomial 28,[3, 165, 149],⟨areaIndex (1,4,5),true,(264663/500000)⟩⟩,
   .regular ⟨.polynomial 30,[159, 157, 5],⟨areaIndex (2,5,8),true,(307003/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 154, 151],⟨areaIndex (3,4,5),true,(284341/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(284341/1000000)⟩, ⟨areaIndex (2,5,8),true,(307003/1000000)⟩, ⟨areaIndex (1,4,5),true,(264663/500000)⟩,
   ⟨areaIndex (0,4,5),true,(24447/62500)⟩, ⟨areaIndex (0,3,4),true,(98767/250000)⟩, ⟨areaIndex (0,4,7),true,(67481/500000)⟩,
   ⟨areaIndex (1,4,8),true,(120561/1000000)⟩, ⟨areaIndex (5,7,8),true,(121003/1000000)⟩, ⟨areaIndex (0,7,9),true,(4909/31250)⟩,
   ⟨areaIndex (1,5,7),true,(252643/1000000)⟩, ⟨areaIndex (0,5,8),true,(6411/31250)⟩, ⟨areaIndex (3,4,8),true,(98341/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[152, 150, 7],⟨areaIndex (4,5,7),true,(307003/1000000)⟩⟩, .regular ⟨.polynomial 52,[17],⟨areaIndex (4,5,9),false,(13773/20000)⟩⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 135] ⟨areaIndex (3,5,7),true,(186069/1000000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (0,2,5),true,(24447/62500)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(715659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[93, 164, 34, 44, 183, 19, 129],⟨areaIndex (4,7,9),true,(218081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[152, 33, 11, 187, 192, 191],⟨areaIndex (0,2,7),true,(197003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[153, 34, 12, 188, 194, 19, 24],⟨areaIndex (1,7,9),true,(184563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[153, 5, 38, 189, 200, 179],⟨areaIndex (1,3,7),true,(129737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[154, 6, 39, 190, 195, 174],⟨areaIndex (2,3,7),true,(173763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[153, 162, 20, 189, 6, 146],⟨areaIndex (2,5,8),false,(134793/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[154, 163, 21, 190, 15, 11],⟨areaIndex (3,4,8),true,(19779/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19779/200000)⟩, ⟨areaIndex (2,5,8),false,(134793/250000)⟩, ⟨areaIndex (2,3,7),true,(173763/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(129737/1000000)⟩, ⟨areaIndex (1,7,9),true,(184563/1000000)⟩, ⟨areaIndex (0,2,7),true,(197003/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(218081/1000000)⟩, ⟨areaIndex (2,3,5),false,(715659/1000000)⟩, ⟨areaIndex (0,2,5),true,(24447/62500)⟩,
   ⟨areaIndex (3,5,7),true,(186069/1000000)⟩, ⟨areaIndex (4,5,9),false,(13773/20000)⟩, ⟨areaIndex (4,5,7),true,(307003/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[155, 164, 22, 191, 25, 168, 166],⟨areaIndex (3,8,9),true,(143751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[155, 162, 21, 43, 17, 13, 169],⟨areaIndex (3,4,7),true,(33907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[156, 163, 22, 44, 35, 169, 1],⟨areaIndex (3,7,8),true,(8931/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[155, 1, 184, 6, 205, 37, 18],⟨areaIndex (0,5,7),true,(11173/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[156, 2, 185, 7, 90, 37, 195],⟨areaIndex (0,7,8),true,(5973/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[156, 14, 26, 8, 189, 181, 33],⟨areaIndex (2,7,9),true,(25129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[156, 167, 10, 27, 36, 18, 174],⟨areaIndex (3,4,7),true,(8481/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 16, 180, 9, 212, 211, 209],⟨areaIndex (0,1,7),true,(51709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 27, 179, 181, 184, 174, 7],⟨areaIndex (3,7,9),true,(67903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[154, 173, 176, 9, 43, 24],⟨areaIndex (0,5,8),true,(102833/500000)⟩⟩,
   .regular ⟨.polynomial 38,[203, 27, 3],⟨areaIndex (0,3,4),true,(198791/500000)⟩⟩, .regular ⟨.polynomial 39,[204, 7, 20],⟨areaIndex (0,3,5),true,(502529/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(502529/1000000)⟩, ⟨areaIndex (0,3,4),true,(198791/500000)⟩, ⟨areaIndex (0,5,8),true,(102833/500000)⟩,
   ⟨areaIndex (3,7,9),true,(67903/500000)⟩, ⟨areaIndex (0,1,7),true,(51709/500000)⟩, ⟨areaIndex (3,4,7),true,(8481/50000)⟩,
   ⟨areaIndex (2,7,9),true,(25129/200000)⟩, ⟨areaIndex (0,7,8),true,(5973/40000)⟩, ⟨areaIndex (0,5,7),true,(11173/50000)⟩,
   ⟨areaIndex (3,7,8),true,(8931/62500)⟩, ⟨areaIndex (3,4,7),true,(33907/200000)⟩, ⟨areaIndex (3,8,9),true,(143751/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[205, 7, 9],⟨areaIndex (0,3,8),true,(385221/1000000)⟩⟩, .regular ⟨.polynomial 0,[204, 3, 177],⟨areaIndex (0,4,5),true,(195833/500000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 34, 175],⟨areaIndex (0,5,9),true,(118387/250000)⟩⟩, .regular ⟨.polynomial 41,[18, 196, 8],⟨areaIndex (1,3,4),true,(392357/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[197, 20, 22],⟨areaIndex (1,4,9),true,(123911/250000)⟩⟩, .regular ⟨.polynomial 43,[190, 11, 178],⟨areaIndex (2,5,9),true,(62329/200000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 185, 182],⟨areaIndex (3,4,5),true,(56979/200000)⟩⟩, .regular ⟨.polynomial 2,[197, 1, 195, 194, 26],⟨areaIndex (2,4,9),true,(159459/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[218, 188, 9, 196, 126],⟨areaIndex (0,3,9),true,(122891/500000)⟩⟩, .regular ⟨.polynomial 46,[207, 189, 5, 197, 127],⟨areaIndex (1,3,9),true,(182083/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 186, 213, 3, 177],⟨areaIndex (3,4,8),true,(49671/500000)⟩⟩, .regular ⟨.polynomial 53,[198, 191, 3, 4, 33],⟨areaIndex (2,3,4),true,(15969/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15969/100000)⟩, ⟨areaIndex (3,4,8),true,(49671/500000)⟩, ⟨areaIndex (1,3,9),true,(182083/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(122891/500000)⟩, ⟨areaIndex (2,4,9),true,(159459/1000000)⟩, ⟨areaIndex (3,4,5),true,(56979/200000)⟩,
   ⟨areaIndex (2,5,9),true,(62329/200000)⟩, ⟨areaIndex (1,4,9),true,(123911/250000)⟩, ⟨areaIndex (1,3,4),true,(392357/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(118387/250000)⟩, ⟨areaIndex (0,4,5),true,(195833/500000)⟩, ⟨areaIndex (0,3,8),true,(385221/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[12, 188, 10, 191, 169],⟨areaIndex (0,5,8),true,(51591/250000)⟩⟩, .regular ⟨.polynomial 12,[39, 218, 36, 229, 206, 13, 183],⟨areaIndex (1,5,7),true,(6331/25000)⟩⟩,
   .regular ⟨.polynomial 49,[219, 9, 17, 229, 5, 207, 178],⟨areaIndex (0,7,9),true,(158143/1000000)⟩⟩, .regular ⟨.polynomial 18,[200, 45, 198, 41, 40, 208, 180],⟨areaIndex (5,7,8),true,(7573/62500)⟩⟩,
   .regular ⟨.polynomial 19,[232, 192, 211, 219, 230, 5, 185],⟨areaIndex (1,4,8),true,(120683/1000000)⟩⟩, .regular ⟨.polynomial 21,[232, 190, 210, 14, 21, 192, 179],⟨areaIndex (0,4,7),true,(67911/500000)⟩⟩,
   .regular ⟨.polynomial 23,[223, 0, 23],⟨areaIndex (0,3,4),true,(199221/500000)⟩⟩, .regular ⟨.polynomial 25,[222, 6, 195],⟨areaIndex (0,4,5),true,(98091/250000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 212, 196],⟨areaIndex (1,4,5),true,(66181/125000)⟩⟩, .regular ⟨.polynomial 30,[206, 204, 5],⟨areaIndex (2,5,8),true,(9599/31250)⟩⟩,
   .regular ⟨.polynomial 50,[11, 201, 198],⟨areaIndex (3,4,5),true,(142671/500000)⟩⟩, .regular ⟨.polynomial 32,[199, 197, 7],⟨areaIndex (4,5,7),true,(9599/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9599/31250)⟩, ⟨areaIndex (3,4,5),true,(142671/500000)⟩, ⟨areaIndex (2,5,8),true,(9599/31250)⟩,
   ⟨areaIndex (1,4,5),true,(66181/125000)⟩, ⟨areaIndex (0,4,5),true,(98091/250000)⟩, ⟨areaIndex (0,3,4),true,(199221/500000)⟩,
   ⟨areaIndex (0,4,7),true,(67911/500000)⟩, ⟨areaIndex (1,4,8),true,(120683/1000000)⟩, ⟨areaIndex (5,7,8),true,(7573/62500)⟩,
   ⟨areaIndex (0,7,9),true,(158143/1000000)⟩, ⟨areaIndex (1,5,7),true,(6331/25000)⟩, ⟨areaIndex (0,5,8),true,(51591/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 52,[18],⟨areaIndex (4,5,9),false,(137671/200000)⟩⟩, .support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 182] ⟨areaIndex (3,5,7),true,(186169/1000000)⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (0,2,5),true,(98091/250000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(357329/500000)⟩⟩,
   .regular ⟨.polynomial 37,[16],⟨areaIndex (2,4,5),false,(84031/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[141, 212, 36, 46, 231, 21, 177],⟨areaIndex (4,7,9),true,(43687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[200, 35, 12, 235, 240, 239],⟨areaIndex (0,2,7),true,(197603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[201, 36, 13, 236, 242, 21, 26],⟨areaIndex (1,7,9),true,(92799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[201, 6, 40, 237, 248, 227],⟨areaIndex (1,3,7),true,(811/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[202, 7, 41, 238, 243, 222],⟨areaIndex (2,3,7),true,(173817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[201, 210, 21, 237, 7, 5],⟨areaIndex (2,5,8),false,(134641/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[202, 211, 22, 238, 16, 12],⟨areaIndex (3,4,8),true,(24883/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(24883/250000)⟩, ⟨areaIndex (2,5,8),false,(134641/250000)⟩, ⟨areaIndex (2,3,7),true,(173817/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(811/6250)⟩, ⟨areaIndex (1,7,9),true,(92799/500000)⟩, ⟨areaIndex (0,2,7),true,(197603/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(43687/200000)⟩, ⟨areaIndex (2,4,5),false,(84031/100000)⟩, ⟨areaIndex (2,3,5),false,(357329/500000)⟩,
   ⟨areaIndex (0,2,5),true,(98091/250000)⟩, ⟨areaIndex (3,5,7),true,(186169/1000000)⟩, ⟨areaIndex (4,5,9),false,(137671/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[203, 212, 23, 239, 27, 216, 214],⟨areaIndex (3,8,9),true,(17997/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[203, 210, 22, 45, 18, 14, 217],⟨areaIndex (3,4,7),true,(85211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[204, 211, 23, 46, 37, 217, 1],⟨areaIndex (3,7,8),true,(71881/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[203, 1, 232, 6, 253, 39, 19],⟨areaIndex (0,5,7),true,(112069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[204, 2, 233, 7, 138, 39, 243],⟨areaIndex (0,7,8),true,(9389/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[204, 15, 27, 8, 237, 229, 35],⟨areaIndex (2,7,9),true,(25139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 16, 227, 8, 259, 258, 256],⟨areaIndex (0,1,7),true,(103433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 27, 226, 228, 231, 221, 6],⟨areaIndex (3,7,9),true,(135893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[201, 220, 223, 8, 44, 24],⟨areaIndex (0,5,8),true,(8261/40000)⟩⟩, .regular ⟨.polynomial 38,[250, 27, 7],⟨areaIndex (0,3,4),true,(99811/250000)⟩⟩,
   .regular ⟨.polynomial 39,[251, 6, 20],⟨areaIndex (0,3,5),true,(503307/1000000)⟩⟩, .regular ⟨.polynomial 40,[252, 6, 8],⟨areaIndex (0,3,8),true,(193493/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(193493/500000)⟩, ⟨areaIndex (0,3,5),true,(503307/1000000)⟩, ⟨areaIndex (0,3,4),true,(99811/250000)⟩,
   ⟨areaIndex (0,5,8),true,(8261/40000)⟩, ⟨areaIndex (3,7,9),true,(135893/1000000)⟩, ⟨areaIndex (0,1,7),true,(103433/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25139/200000)⟩, ⟨areaIndex (0,7,8),true,(9389/62500)⟩, ⟨areaIndex (0,5,7),true,(112069/500000)⟩,
   ⟨areaIndex (3,7,8),true,(71881/500000)⟩, ⟨areaIndex (3,4,7),true,(85211/500000)⟩, ⟨areaIndex (3,8,9),true,(17997/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 0,[251, 3, 224],⟨areaIndex (0,4,5),true,(15701/40000)⟩⟩, .regular ⟨.polynomial 1,[9, 34, 222],⟨areaIndex (0,5,9),true,(475281/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 243, 12],⟨areaIndex (1,3,4),true,(196591/500000)⟩⟩, .regular ⟨.polynomial 42,[244, 19, 21],⟨areaIndex (1,4,9),true,(497033/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[237, 10, 225],⟨areaIndex (2,5,9),true,(62339/200000)⟩⟩, .regular ⟨.polynomial 51,[17, 232, 229],⟨areaIndex (3,4,5),true,(71383/250000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 1, 242, 241, 26],⟨areaIndex (2,4,9),true,(159959/1000000)⟩⟩, .regular ⟨.polynomial 45,[265, 235, 9, 243, 173],⟨areaIndex (0,3,9),true,(246287/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[254, 236, 5, 244, 174],⟨areaIndex (1,3,9),true,(91167/500000)⟩⟩, .regular ⟨.polynomial 47,[11, 233, 260, 3, 224],⟨areaIndex (3,4,8),true,(99677/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[245, 238, 3, 4, 33],⟨areaIndex (2,3,4),true,(80057/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 235, 10, 238, 216],⟨areaIndex (0,5,8),true,(206741/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(206741/1000000)⟩, ⟨areaIndex (2,3,4),true,(80057/500000)⟩, ⟨areaIndex (3,4,8),true,(99677/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(91167/500000)⟩, ⟨areaIndex (0,3,9),true,(246287/1000000)⟩, ⟨areaIndex (2,4,9),true,(159959/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(71383/250000)⟩, ⟨areaIndex (2,5,9),true,(62339/200000)⟩, ⟨areaIndex (1,4,9),true,(497033/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(196591/500000)⟩, ⟨areaIndex (0,5,9),true,(475281/1000000)⟩, ⟨areaIndex (0,4,5),true,(15701/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[39, 265, 36, 276, 253, 13, 230],⟨areaIndex (1,5,7),true,(253431/1000000)⟩⟩, .regular ⟨.polynomial 49,[266, 9, 17, 276, 5, 254, 225],⟨areaIndex (0,7,9),true,(158469/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[247, 45, 245, 41, 40, 255, 227],⟨areaIndex (5,7,8),true,(6061/50000)⟩⟩, .regular ⟨.polynomial 19,[279, 239, 258, 266, 277, 5, 232],⟨areaIndex (1,4,8),true,(30181/250000)⟩⟩,
   .regular ⟨.polynomial 21,[279, 237, 257, 14, 21, 239, 226],⟨areaIndex (0,4,7),true,(136027/1000000)⟩⟩, .regular ⟨.polynomial 23,[270, 0, 27],⟨areaIndex (0,3,4),true,(399449/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[269, 6, 242],⟨areaIndex (0,4,5),true,(392741/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 259, 243],⟨areaIndex (1,4,5),true,(529489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[253, 251, 5],⟨areaIndex (2,5,8),true,(15361/50000)⟩⟩, .regular ⟨.polynomial 50,[11, 248, 245],⟨areaIndex (3,4,5),true,(285677/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[246, 244, 7],⟨areaIndex (4,5,7),true,(15361/50000)⟩⟩, .regular ⟨.polynomial 52,[18],⟨areaIndex (4,5,9),false,(137661/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(137661/200000)⟩, ⟨areaIndex (4,5,7),true,(15361/50000)⟩, ⟨areaIndex (3,4,5),true,(285677/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(15361/50000)⟩, ⟨areaIndex (1,4,5),true,(529489/1000000)⟩, ⟨areaIndex (0,4,5),true,(392741/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(399449/1000000)⟩, ⟨areaIndex (0,4,7),true,(136027/1000000)⟩, ⟨areaIndex (1,4,8),true,(30181/250000)⟩,
   ⟨areaIndex (5,7,8),true,(6061/50000)⟩, ⟨areaIndex (0,7,9),true,(158469/1000000)⟩, ⟨areaIndex (1,5,7),true,(253431/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 229] ⟨areaIndex (3,5,7),true,(931/5000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (0,2,5),true,(392741/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(714323/1000000)⟩⟩, .regular ⟨.polynomial 37,[16],⟨areaIndex (2,4,5),false,(419943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[188, 259, 35, 45, 278, 21, 224],⟨areaIndex (4,7,9),true,(43709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[247, 39, 12, 282, 287, 286],⟨areaIndex (0,2,7),true,(98873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[248, 40, 13, 283, 289, 21, 26],⟨areaIndex (1,7,9),true,(185901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[248, 6, 39, 284, 295, 274],⟨areaIndex (1,3,7),true,(129767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[249, 7, 40, 285, 290, 269],⟨areaIndex (2,3,7),true,(86917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[248, 257, 21, 284, 7, 5],⟨areaIndex (2,5,8),false,(16819/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[249, 258, 22, 285, 16, 12],⟨areaIndex (3,4,8),true,(6233/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[250, 259, 23, 286, 27, 263, 261],⟨areaIndex (3,8,9),true,(144049/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(144049/1000000)⟩, ⟨areaIndex (3,4,8),true,(6233/62500)⟩, ⟨areaIndex (2,5,8),false,(16819/31250)⟩,
   ⟨areaIndex (2,3,7),true,(86917/500000)⟩, ⟨areaIndex (1,3,7),true,(129767/1000000)⟩, ⟨areaIndex (1,7,9),true,(185901/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(98873/500000)⟩, ⟨areaIndex (4,7,9),true,(43709/200000)⟩, ⟨areaIndex (2,4,5),false,(419943/500000)⟩,
   ⟨areaIndex (2,3,5),false,(714323/1000000)⟩, ⟨areaIndex (0,2,5),true,(392741/1000000)⟩, ⟨areaIndex (3,5,7),true,(931/5000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[250, 257, 22, 44, 18, 14, 264],⟨areaIndex (3,4,7),true,(85349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[251, 258, 23, 45, 37, 264, 1],⟨areaIndex (3,7,8),true,(28809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[250, 1, 279, 6, 300, 39, 19],⟨areaIndex (0,5,7),true,(56087/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[251, 2, 280, 7, 185, 39, 290],⟨areaIndex (0,7,8),true,(75261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[251, 15, 27, 8, 284, 276, 35],⟨areaIndex (2,7,9),true,(15713/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 16, 274, 8, 306, 305, 303],⟨areaIndex (0,1,7),true,(51719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 27, 273, 275, 278, 268, 6],⟨areaIndex (3,7,9),true,(67967/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[248, 267, 270, 8, 44, 24],⟨areaIndex (0,5,8),true,(206791/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[297, 27, 7],⟨areaIndex (0,3,4),true,(15989/40000)⟩⟩, .regular ⟨.polynomial 39,[298, 6, 20],⟨areaIndex (0,3,5),true,(125887/250000)⟩⟩,
   .regular ⟨.polynomial 40,[299, 6, 8],⟨areaIndex (0,3,8),true,(387567/1000000)⟩⟩, .regular ⟨.polynomial 0,[298, 3, 271],⟨areaIndex (0,4,5),true,(392791/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(392791/1000000)⟩, ⟨areaIndex (0,3,8),true,(387567/1000000)⟩, ⟨areaIndex (0,3,5),true,(125887/250000)⟩,
   ⟨areaIndex (0,3,4),true,(15989/40000)⟩, ⟨areaIndex (0,5,8),true,(206791/1000000)⟩, ⟨areaIndex (3,7,9),true,(67967/500000)⟩,
   ⟨areaIndex (0,1,7),true,(51719/500000)⟩, ⟨areaIndex (2,7,9),true,(15713/125000)⟩, ⟨areaIndex (0,7,8),true,(75261/500000)⟩,
   ⟨areaIndex (0,5,7),true,(56087/250000)⟩, ⟨areaIndex (3,7,8),true,(28809/200000)⟩, ⟨areaIndex (3,4,7),true,(85349/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 1,[9, 34, 269],⟨areaIndex (0,5,9),true,(475817/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 290, 12],⟨areaIndex (1,3,4),true,(78693/200000)⟩⟩,
   .regular ⟨.polynomial 42,[291, 19, 21],⟨areaIndex (1,4,9),true,(248723/500000)⟩⟩, .regular ⟨.polynomial 43,[284, 10, 272],⟨areaIndex (2,5,9),true,(38963/125000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 279, 276],⟨areaIndex (3,4,5),true,(8929/31250)⟩⟩, .regular ⟨.polynomial 2,[42, 1, 289, 288, 26],⟨areaIndex (2,4,9),true,(160221/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[312, 282, 9, 290, 220],⟨areaIndex (0,3,9),true,(123217/500000)⟩⟩, .regular ⟨.polynomial 46,[301, 283, 5, 291, 221],⟨areaIndex (1,3,9),true,(9121/50000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 280, 307, 3, 271],⟨areaIndex (3,4,8),true,(3991/40000)⟩⟩, .regular ⟨.polynomial 53,[292, 285, 3, 4, 33],⟨areaIndex (2,3,4),true,(4007/25000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 282, 10, 285, 263],⟨areaIndex (0,5,8),true,(103429/500000)⟩⟩, .regular ⟨.polynomial 12,[39, 312, 36, 323, 300, 13, 277],⟨areaIndex (1,5,7),true,(253491/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(253491/1000000)⟩, ⟨areaIndex (0,5,8),true,(103429/500000)⟩, ⟨areaIndex (2,3,4),true,(4007/25000)⟩,
   ⟨areaIndex (3,4,8),true,(3991/40000)⟩, ⟨areaIndex (1,3,9),true,(9121/50000)⟩, ⟨areaIndex (0,3,9),true,(123217/500000)⟩,
   ⟨areaIndex (2,4,9),true,(160221/1000000)⟩, ⟨areaIndex (3,4,5),true,(8929/31250)⟩, ⟨areaIndex (2,5,9),true,(38963/125000)⟩,
   ⟨areaIndex (1,4,9),true,(248723/500000)⟩, ⟨areaIndex (1,3,4),true,(78693/200000)⟩, ⟨areaIndex (0,5,9),true,(475817/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[313, 9, 17, 323, 5, 301, 272],⟨areaIndex (0,7,9),true,(15857/100000)⟩⟩, .regular ⟨.polynomial 18,[294, 45, 292, 41, 40, 302, 274],⟨areaIndex (5,7,8),true,(121237/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[326, 286, 305, 313, 324, 5, 279],⟨areaIndex (1,4,8),true,(3773/31250)⟩⟩, .regular ⟨.polynomial 21,[326, 284, 304, 14, 21, 286, 273],⟨areaIndex (0,4,7),true,(136091/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[317, 0, 27],⟨areaIndex (0,3,4),true,(399789/1000000)⟩⟩, .regular ⟨.polynomial 25,[316, 6, 289],⟨areaIndex (0,4,5),true,(196429/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 306, 290],⟨areaIndex (1,4,5),true,(529501/1000000)⟩⟩, .regular ⟨.polynomial 30,[300, 298, 5],⟨areaIndex (2,5,8),true,(307237/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 295, 292],⟨areaIndex (3,4,5),true,(11431/40000)⟩⟩, .regular ⟨.polynomial 32,[293, 291, 7],⟨areaIndex (4,5,7),true,(307237/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[18],⟨areaIndex (4,5,9),false,(86037/125000)⟩⟩, .support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 276] ⟨areaIndex (3,5,7),true,(18621/100000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(18621/100000)⟩, ⟨areaIndex (4,5,9),false,(86037/125000)⟩, ⟨areaIndex (4,5,7),true,(307237/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(11431/40000)⟩, ⟨areaIndex (2,5,8),true,(307237/1000000)⟩, ⟨areaIndex (1,4,5),true,(529501/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(196429/500000)⟩, ⟨areaIndex (0,3,4),true,(399789/1000000)⟩, ⟨areaIndex (0,4,7),true,(136091/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(3773/31250)⟩, ⟨areaIndex (5,7,8),true,(121237/1000000)⟩, ⟨areaIndex (0,7,9),true,(15857/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[6],⟨areaIndex (0,2,5),true,(196429/500000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(28569/40000)⟩⟩,
   .regular ⟨.polynomial 37,[16],⟨areaIndex (2,4,5),false,(20993/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[235, 306, 35, 45, 325, 21, 271],⟨areaIndex (4,7,9),true,(109301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[294, 39, 12, 329, 334, 333],⟨areaIndex (0,2,7),true,(197791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[295, 40, 13, 330, 336, 21, 26],⟨areaIndex (1,7,9),true,(92997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[295, 6, 39, 331, 342, 321],⟨areaIndex (1,3,7),true,(129769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[296, 7, 40, 332, 337, 316],⟨areaIndex (2,3,7),true,(173839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[295, 304, 21, 331, 7, 5],⟨areaIndex (2,5,8),false,(269037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[296, 305, 22, 332, 16, 12],⟨areaIndex (3,4,8),true,(99791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[297, 306, 23, 333, 27, 310, 308],⟨areaIndex (3,8,9),true,(144071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[297, 304, 22, 44, 18, 14, 311],⟨areaIndex (3,4,7),true,(85393/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(85393/500000)⟩, ⟨areaIndex (3,8,9),true,(144071/1000000)⟩, ⟨areaIndex (3,4,8),true,(99791/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(269037/500000)⟩, ⟨areaIndex (2,3,7),true,(173839/1000000)⟩, ⟨areaIndex (1,3,7),true,(129769/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(92997/500000)⟩, ⟨areaIndex (0,2,7),true,(197791/1000000)⟩, ⟨areaIndex (4,7,9),true,(109301/500000)⟩,
   ⟨areaIndex (2,4,5),false,(20993/25000)⟩, ⟨areaIndex (2,3,5),false,(28569/40000)⟩, ⟨areaIndex (0,2,5),true,(196429/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[298, 305, 23, 45, 37, 311, 1],⟨areaIndex (3,7,8),true,(144137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[297, 1, 326, 6, 347, 39, 19],⟨areaIndex (0,5,7),true,(224413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[298, 2, 327, 7, 232, 39, 337],⟨areaIndex (0,7,8),true,(7531/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[298, 15, 27, 8, 331, 323, 35],⟨areaIndex (2,7,9),true,(62853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 16, 321, 8, 353, 352, 350],⟨areaIndex (0,1,7),true,(103439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 27, 320, 322, 325, 315, 6],⟨areaIndex (3,7,9),true,(135949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[295, 314, 317, 8, 44, 24],⟨areaIndex (0,5,8),true,(103437/500000)⟩⟩, .regular ⟨.polynomial 38,[344, 27, 7],⟨areaIndex (0,3,4),true,(399877/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[345, 6, 20],⟨areaIndex (0,3,5),true,(503623/1000000)⟩⟩, .regular ⟨.polynomial 40,[346, 6, 8],⟨areaIndex (0,3,8),true,(387757/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[345, 3, 318],⟨areaIndex (0,4,5),true,(196437/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 34, 316],⟨areaIndex (0,5,9),true,(475983/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(475983/1000000)⟩, ⟨areaIndex (0,4,5),true,(196437/500000)⟩, ⟨areaIndex (0,3,8),true,(387757/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(503623/1000000)⟩, ⟨areaIndex (0,3,4),true,(399877/1000000)⟩, ⟨areaIndex (0,5,8),true,(103437/500000)⟩,
   ⟨areaIndex (3,7,9),true,(135949/1000000)⟩, ⟨areaIndex (0,1,7),true,(103439/1000000)⟩, ⟨areaIndex (2,7,9),true,(62853/500000)⟩,
   ⟨areaIndex (0,7,8),true,(7531/50000)⟩, ⟨areaIndex (0,5,7),true,(224413/1000000)⟩, ⟨areaIndex (3,7,8),true,(144137/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[17, 337, 12],⟨areaIndex (1,3,4),true,(78711/200000)⟩⟩, .regular ⟨.polynomial 42,[338, 19, 21],⟨areaIndex (1,4,9),true,(124399/250000)⟩⟩,
   .regular ⟨.polynomial 43,[331, 10, 319],⟨areaIndex (2,5,9),true,(155853/500000)⟩⟩, .regular ⟨.polynomial 51,[17, 326, 323],⟨areaIndex (3,4,5),true,(285791/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 1, 336, 335, 26],⟨areaIndex (2,4,9),true,(40079/250000)⟩⟩, .regular ⟨.polynomial 45,[359, 329, 9, 337, 267],⟨areaIndex (0,3,9),true,(3081/12500)⟩⟩,
   .regular ⟨.polynomial 46,[348, 330, 5, 338, 268],⟨areaIndex (1,3,9),true,(182447/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 327, 354, 3, 318],⟨areaIndex (3,4,8),true,(49903/500000)⟩⟩,
   .regular ⟨.polynomial 53,[339, 332, 3, 4, 33],⟨areaIndex (2,3,4),true,(10021/62500)⟩⟩, .regular ⟨.polynomial 8,[12, 329, 10, 332, 310],⟨areaIndex (0,5,8),true,(41379/200000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 359, 36, 370, 347, 13, 324],⟨areaIndex (1,5,7),true,(253509/1000000)⟩⟩, .regular ⟨.polynomial 49,[360, 9, 17, 370, 5, 348, 319],⟨areaIndex (0,7,9),true,(31721/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(31721/200000)⟩, ⟨areaIndex (1,5,7),true,(253509/1000000)⟩, ⟨areaIndex (0,5,8),true,(41379/200000)⟩,
   ⟨areaIndex (2,3,4),true,(10021/62500)⟩, ⟨areaIndex (3,4,8),true,(49903/500000)⟩, ⟨areaIndex (1,3,9),true,(182447/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(3081/12500)⟩, ⟨areaIndex (2,4,9),true,(40079/250000)⟩, ⟨areaIndex (3,4,5),true,(285791/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(155853/500000)⟩, ⟨areaIndex (1,4,9),true,(124399/250000)⟩, ⟨areaIndex (1,3,4),true,(78711/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 18,[341, 45, 339, 41, 40, 349, 321],⟨areaIndex (5,7,8),true,(60621/500000)⟩⟩, .regular ⟨.polynomial 19,[373, 333, 352, 360, 371, 5, 326],⟨areaIndex (1,4,8),true,(6037/50000)⟩⟩,
   .regular ⟨.polynomial 21,[373, 331, 351, 14, 21, 333, 320],⟨areaIndex (0,4,7),true,(136111/1000000)⟩⟩, .regular ⟨.polynomial 23,[364, 0, 27],⟨areaIndex (0,3,4),true,(399897/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[363, 6, 336],⟨areaIndex (0,4,5),true,(78579/200000)⟩⟩, .regular ⟨.polynomial 28,[3, 353, 337],⟨areaIndex (1,4,5),true,(105901/200000)⟩⟩,
   .regular ⟨.polynomial 30,[347, 345, 5],⟨areaIndex (2,5,8),true,(153621/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 342, 339],⟨areaIndex (3,4,5),true,(142903/500000)⟩⟩,
   .regular ⟨.polynomial 32,[340, 338, 7],⟨areaIndex (4,5,7),true,(153621/500000)⟩⟩, .regular ⟨.polynomial 52,[18],⟨areaIndex (4,5,9),false,(344147/500000)⟩⟩,
   .support 33 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 323] ⟨areaIndex (3,5,7),true,(93107/500000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (0,2,5),true,(78579/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(78579/200000)⟩, ⟨areaIndex (3,5,7),true,(93107/500000)⟩, ⟨areaIndex (4,5,9),false,(344147/500000)⟩,
   ⟨areaIndex (4,5,7),true,(153621/500000)⟩, ⟨areaIndex (3,4,5),true,(142903/500000)⟩, ⟨areaIndex (2,5,8),true,(153621/500000)⟩,
   ⟨areaIndex (1,4,5),true,(105901/200000)⟩, ⟨areaIndex (0,4,5),true,(78579/200000)⟩, ⟨areaIndex (0,3,4),true,(399897/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(136111/1000000)⟩, ⟨areaIndex (1,4,8),true,(6037/50000)⟩, ⟨areaIndex (5,7,8),true,(60621/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(357097/500000)⟩⟩, .regular ⟨.polynomial 37,[16],⟨areaIndex (2,4,5),false,(52479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[282, 353, 35, 45, 372, 21, 318],⟨areaIndex (4,7,9),true,(218623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[341, 39, 12, 376, 381, 380],⟨areaIndex (0,2,7),true,(39561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[342, 40, 13, 377, 383, 21, 26],⟨areaIndex (1,7,9),true,(186027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[342, 6, 39, 378, 389, 368],⟨areaIndex (1,3,7),true,(12977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[343, 7, 40, 379, 384, 363],⟨areaIndex (2,3,7),true,(173841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[342, 351, 21, 378, 7, 5],⟨areaIndex (2,5,8),false,(134507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[343, 352, 22, 379, 16, 12],⟨areaIndex (3,4,8),true,(24953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[344, 353, 23, 380, 27, 357, 355],⟨areaIndex (3,8,9),true,(144077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[344, 351, 22, 44, 18, 14, 358],⟨areaIndex (3,4,7),true,(85407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[343, 0, 372, 5, 393, 38, 18],⟨areaIndex (0,5,7),true,(112217/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(112217/500000)⟩, ⟨areaIndex (3,4,7),true,(85407/500000)⟩, ⟨areaIndex (3,8,9),true,(144077/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(24953/250000)⟩, ⟨areaIndex (2,5,8),false,(134507/250000)⟩, ⟨areaIndex (2,3,7),true,(173841/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12977/100000)⟩, ⟨areaIndex (1,7,9),true,(186027/1000000)⟩, ⟨areaIndex (0,2,7),true,(39561/200000)⟩,
   ⟨areaIndex (4,7,9),true,(218623/1000000)⟩, ⟨areaIndex (2,4,5),false,(52479/62500)⟩, ⟨areaIndex (2,3,5),false,(357097/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[344, 1, 373, 6, 278, 38, 383],⟨areaIndex (0,7,8),true,(37663/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[344, 14, 26, 7, 377, 369, 34],⟨areaIndex (2,7,9),true,(125707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 15, 367, 7, 399, 398, 396],⟨areaIndex (0,1,7),true,(1293/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 26, 366, 368, 371, 361, 5],⟨areaIndex (3,7,9),true,(135953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[341, 360, 363, 7, 43, 23],⟨areaIndex (0,5,8),true,(2069/10000)⟩⟩, .regular ⟨.polynomial 38,[390, 26, 6],⟨areaIndex (0,3,4),true,(15997/40000)⟩⟩,
   .regular ⟨.polynomial 39,[391, 6, 19],⟨areaIndex (0,3,5),true,(15739/31250)⟩⟩, .regular ⟨.polynomial 0,[390, 2, 363],⟨areaIndex (0,4,5),true,(3929/10000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 32, 361],⟨areaIndex (0,5,9),true,(476039/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 382, 10],⟨areaIndex (1,3,4),true,(24599/62500)⟩⟩,
   .regular ⟨.polynomial 42,[383, 17, 19],⟨areaIndex (1,4,9),true,(9953/20000)⟩⟩, .regular ⟨.polynomial 43,[376, 9, 364],⟨areaIndex (2,5,9),true,(311707/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(311707/1000000)⟩, ⟨areaIndex (1,4,9),true,(9953/20000)⟩, ⟨areaIndex (1,3,4),true,(24599/62500)⟩,
   ⟨areaIndex (0,5,9),true,(476039/1000000)⟩, ⟨areaIndex (0,4,5),true,(3929/10000)⟩, ⟨areaIndex (0,3,5),true,(15739/31250)⟩,
   ⟨areaIndex (0,3,4),true,(15997/40000)⟩, ⟨areaIndex (0,5,8),true,(2069/10000)⟩, ⟨areaIndex (3,7,9),true,(135953/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1293/12500)⟩, ⟨areaIndex (2,7,9),true,(125707/1000000)⟩, ⟨areaIndex (0,7,8),true,(37663/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 51,[15, 371, 368],⟨areaIndex (3,4,5),true,(71453/250000)⟩⟩, .regular ⟨.polynomial 2,[40, 1, 381, 380, 24],⟨areaIndex (2,4,9),true,(40087/250000)⟩⟩,
   .regular ⟨.polynomial 45,[404, 374, 8, 382, 312],⟨areaIndex (0,3,9),true,(123247/500000)⟩⟩, .regular ⟨.polynomial 46,[393, 375, 5, 383, 313],⟨areaIndex (1,3,9),true,(22807/125000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 372, 399, 3, 363],⟨areaIndex (3,4,8),true,(12477/125000)⟩⟩, .regular ⟨.polynomial 53,[384, 377, 3, 4, 31],⟨areaIndex (2,3,4),true,(80177/500000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 374, 10, 377, 355],⟨areaIndex (0,5,8),true,(206907/1000000)⟩⟩, .regular ⟨.polynomial 49,[404, 8, 15, 414, 4, 392, 363],⟨areaIndex (0,7,9),true,(158617/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[385, 42, 383, 38, 37, 393, 365],⟨areaIndex (5,7,8),true,(121243/1000000)⟩⟩, .regular ⟨.polynomial 21,[416, 374, 394, 12, 18, 376, 363],⟨areaIndex (0,4,7),true,(68059/500000)⟩⟩,
   .regular ⟨.polynomial 23,[407, 0, 23],⟨areaIndex (0,3,4),true,(99983/250000)⟩⟩, .regular ⟨.polynomial 25,[406, 4, 379],⟨areaIndex (0,4,5),true,(392907/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(392907/1000000)⟩, ⟨areaIndex (0,3,4),true,(99983/250000)⟩, ⟨areaIndex (0,4,7),true,(68059/500000)⟩,
   ⟨areaIndex (5,7,8),true,(121243/1000000)⟩, ⟨areaIndex (0,7,9),true,(158617/1000000)⟩, ⟨areaIndex (0,5,8),true,(206907/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(80177/500000)⟩, ⟨areaIndex (3,4,8),true,(12477/125000)⟩, ⟨areaIndex (1,3,9),true,(22807/125000)⟩,
   ⟨areaIndex (0,3,9),true,(123247/500000)⟩, ⟨areaIndex (2,4,9),true,(40087/250000)⟩, ⟨areaIndex (3,4,5),true,(71453/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[7, 383, 380],⟨areaIndex (3,4,5),true,(35727/125000)⟩⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (0,2,5),true,(392907/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(419823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[319, 390, 26, 35, 409, 13, 355],⟨areaIndex (4,7,9),true,(21863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[378, 29, 6, 413, 419, 12, 17],⟨areaIndex (1,7,9),true,(93019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[376, 385, 10, 412, 3, 2],⟨areaIndex (2,5,8),false,(269007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[377, 386, 11, 413, 7, 5],⟨areaIndex (3,4,8),true,(49909/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[378, 387, 12, 414, 16, 391, 389],⟨areaIndex (3,8,9),true,(144079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[378, 385, 12, 32, 9, 7, 392],⟨areaIndex (3,4,7),true,(21353/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[377, 0, 406, 39, 427, 26, 9],⟨areaIndex (0,5,7),true,(5611/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 13, 397, 399, 402, 392, 2],⟨areaIndex (3,7,9),true,(27191/200000)⟩⟩, .regular ⟨.polynomial 38,[420, 13, 2],⟨areaIndex (0,3,4),true,(199971/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(199971/500000)⟩, ⟨areaIndex (3,7,9),true,(27191/200000)⟩, ⟨areaIndex (0,5,7),true,(5611/25000)⟩,
   ⟨areaIndex (3,4,7),true,(21353/125000)⟩, ⟨areaIndex (3,8,9),true,(144079/1000000)⟩, ⟨areaIndex (3,4,8),true,(49909/500000)⟩,
   ⟨areaIndex (2,5,8),false,(269007/500000)⟩, ⟨areaIndex (1,7,9),true,(93019/500000)⟩, ⟨areaIndex (4,7,9),true,(21863/100000)⟩,
   ⟨areaIndex (2,4,5),false,(419823/500000)⟩, ⟨areaIndex (0,2,5),true,(392907/1000000)⟩, ⟨areaIndex (3,4,5),true,(35727/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 1,[2, 16, 389],⟨areaIndex (0,5,9),true,(476057/1000000)⟩⟩, .regular ⟨.polynomial 42,[410, 8, 9],⟨areaIndex (1,4,9),true,(124417/250000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 397, 394],⟨areaIndex (3,4,5),true,(142909/500000)⟩⟩, .regular ⟨.polynomial 45,[429, 399, 3, 407, 337],⟨areaIndex (0,3,9),true,(493/2000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 396, 423, 1, 387],⟨areaIndex (3,4,8),true,(4991/50000)⟩⟩, .regular ⟨.polynomial 49,[426, 3, 6, 436, 1, 414, 385],⟨areaIndex (0,7,9),true,(79311/500000)⟩⟩,
   .regular ⟨.polynomial 21,[437, 395, 415, 5, 39, 397, 384],⟨areaIndex (0,4,7),true,(3403/25000)⟩⟩, .regular ⟨.polynomial 23,[428, 0, 10],⟨areaIndex (0,3,4),true,(49993/125000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 403, 400],⟨areaIndex (3,4,5),true,(14291/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[391, 398, 3, 11, 1, 0, 405],⟨areaIndex (3,4,7),true,(170827/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[431, 3, 0],⟨areaIndex (0,3,4),true,(399947/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 403, 430, 2, 394],⟨areaIndex (3,4,8),true,(99821/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(99821/1000000)⟩, ⟨areaIndex (0,3,4),true,(399947/1000000)⟩, ⟨areaIndex (3,4,7),true,(170827/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(14291/50000)⟩, ⟨areaIndex (0,3,4),true,(49993/125000)⟩, ⟨areaIndex (0,4,7),true,(3403/25000)⟩,
   ⟨areaIndex (0,7,9),true,(79311/500000)⟩, ⟨areaIndex (3,4,8),true,(4991/50000)⟩, ⟨areaIndex (0,3,9),true,(493/2000)⟩,
   ⟨areaIndex (3,4,5),true,(142909/500000)⟩, ⟨areaIndex (1,4,9),true,(124417/250000)⟩, ⟨areaIndex (0,5,9),true,(476057/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[0, 407, 404],⟨areaIndex (3,4,5),true,(285821/1000000)⟩⟩, .regular ⟨.polynomial 36,[0],⟨areaIndex (2,3,5),false,(714179/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(714179/1000000)⟩, ⟨areaIndex (3,4,5),true,(285821/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(714179/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(285821/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhllStage0
