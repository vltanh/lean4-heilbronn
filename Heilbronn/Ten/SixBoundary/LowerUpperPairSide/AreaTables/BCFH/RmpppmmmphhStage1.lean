module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31541/250000),(541183/1000000)), ((106427/1000000),(477799/1000000)), ((328949/500000),(841357/1000000)), ((208153/500000),(712369/1000000)), ((328949/500000),(841357/1000000)), ((1533549/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((64061/200000),(346301/500000)), ((219193/1000000),(287759/500000)), ((437631/1000000),(630167/1000000)), ((690109/1000000),(889683/1000000)), ((169727/200000),(1)), ((7891/62500),(199449/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(1056189251509/2000000000000)⟩, ⟨areaIndex (2,5,8),false,(73325739147/125000000000)⟩, ⟨areaIndex (2,4,8),false,(201863/500000)⟩,
   ⟨areaIndex (2,4,5),false,(841357/1000000)⟩, ⟨areaIndex (2,3,5),false,(405384070181/500000000000)⟩, ⟨areaIndex (1,5,9),false,(468013258723/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(969388295563/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(331996156937/500000000000)⟩, ⟨areaIndex (1,2,4),false,(73493/100000)⟩,
   ⟨areaIndex (0,5,9),false,(218459/250000)⟩, ⟨areaIndex (0,4,9),false,(109221934173/125000000000)⟩, ⟨areaIndex (0,4,5),false,(183802008863/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(721896444671/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(841357/1000000)⟩, ⟨areaIndex (0,2,3),false,(342605769701/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(311487749807/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(98865950899/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(110127647331/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(197400626227/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(943810748491/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(158643/1000000)⟩, ⟨areaIndex (1,5,8),true,(289565390091/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(1058561800579/2000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1198642002337/2000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(19319087269/40000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(157394230299/500000000000)⟩, ⟨areaIndex (0,2,8),true,(334816575021/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(148416196667/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(328949/500000)⟩,
   ⟨areaIndex (0,2,3),true,(79261960379/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (1056189251509/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (73325739147/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (201863/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (841357/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (405384070181/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (468013258723/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (969388295563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (331996156937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (73493/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218459/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109221934173/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (183802008863/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (721896444671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (841357/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (342605769701/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (311487749807/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (98865950899/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (110127647331/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (197400626227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (943810748491/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (158643/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (289565390091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (1058561800579/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1198642002337/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (19319087269/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (157394230299/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (334816575021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (148416196667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (328949/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (79261960379/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 0 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (4,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (0,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,8) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 7 0 2 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 7 0 1 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 7 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 8 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 2 3 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 0 3 4 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 37, 23],⟨areaIndex (1,3,4),true,(296127/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 39, 57, 0, 7],⟨areaIndex (0,1,4),true,(90371/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 39, 41, 40, 9],⟨areaIndex (1,5,7),true,(79037/500000)⟩⟩, .regular ⟨.polynomial 3,[37, 29, 34, 33, 7],⟨areaIndex (2,4,9),true,(134197/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 29, 36, 32, 5],⟨areaIndex (2,3,7),true,(106111/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 30, 34, 33, 6],⟨areaIndex (2,4,7),true,(12477/100000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 25, 52, 36, 17],⟨areaIndex (2,4,8),true,(2672/15625)⟩⟩, .regular ⟨.polynomial 7,[53, 25, 52, 26, 18],⟨areaIndex (4,8,9),true,(55559/500000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 27, 54, 35, 10],⟨areaIndex (0,5,8),true,(28279/200000)⟩⟩, .regular ⟨.polynomial 9,[37, 45, 34, 47, 36, 46, 17],⟨areaIndex (5,7,8),true,(2281/20000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 38, 33, 62, 58, 40, 14],⟨areaIndex (0,4,7),true,(135873/1000000)⟩⟩, .regular ⟨.polynomial 11,[57, 2, 30],⟨areaIndex (0,4,5),true,(65479/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(65479/200000)⟩, ⟨areaIndex (0,4,7),true,(135873/1000000)⟩, ⟨areaIndex (5,7,8),true,(2281/20000)⟩,
   ⟨areaIndex (0,5,8),true,(28279/200000)⟩, ⟨areaIndex (4,8,9),true,(55559/500000)⟩, ⟨areaIndex (2,4,8),true,(2672/15625)⟩,
   ⟨areaIndex (2,4,7),true,(12477/100000)⟩, ⟨areaIndex (2,3,7),true,(106111/1000000)⟩, ⟨areaIndex (2,4,9),true,(134197/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(79037/500000)⟩, ⟨areaIndex (0,1,4),true,(90371/500000)⟩, ⟨areaIndex (1,3,4),true,(296127/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 49, 6],⟨areaIndex (1,2,4),true,(31077/100000)⟩⟩, .regular ⟨.polynomial 13,[16, 6, 32],⟨areaIndex (2,5,8),false,(577349/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 39, 4],⟨areaIndex (2,5,8),true,(6001/20000)⟩⟩, .regular ⟨.polynomial 15,[34, 32, 5],⟨areaIndex (4,5,7),true,(6001/20000)⟩⟩,
   .regular ⟨.polynomial 16,[46],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 17] ⟨areaIndex (3,5,7),true,(145157/1000000)⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (0,2,5),true,(65479/200000)⟩⟩, .regular ⟨.polynomial 19,[43],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[36, 60, 69, 76, 12, 56, 41],⟨areaIndex (5,7,8),true,(4049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[36, 17, 70, 73, 10, 52, 46],⟨areaIndex (4,5,7),true,(17141/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[37, 18, 71, 74, 69, 16, 45],⟨areaIndex (4,7,8),true,(103587/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(103587/1000000)⟩, ⟨areaIndex (4,5,7),true,(17141/50000)⟩, ⟨areaIndex (5,7,8),true,(4049/31250)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(65479/200000)⟩,
   ⟨areaIndex (3,5,7),true,(145157/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(6001/20000)⟩,
   ⟨areaIndex (2,5,8),true,(6001/20000)⟩, ⟨areaIndex (2,5,8),false,(577349/1000000)⟩, ⟨areaIndex (1,2,4),true,(31077/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[37, 18, 13, 75, 71, 55, 45],⟨areaIndex (3,7,9),true,(120583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[37, 50, 69, 76, 70, 21, 17],⟨areaIndex (4,7,9),true,(40499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[37, 45, 17, 72, 80, 60, 59],⟨areaIndex (2,3,8),true,(109153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[37, 1, 70, 16, 85, 14, 68],⟨areaIndex (1,2,7),true,(58089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[34, 10, 25, 67, 69, 59, 54],⟨areaIndex (2,7,9),true,(27711/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 11, 57, 24, 87, 86, 85],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[33, 49, 15, 23, 11, 18],⟨areaIndex (0,5,8),true,(76473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[17, 9, 56, 59, 64, 4],⟨areaIndex (2,3,7),true,(111179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[18, 10, 57, 60, 62, 25],⟨areaIndex (2,4,7),true,(17417/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[19, 11, 58, 61, 67, 57, 55],⟨areaIndex (3,4,7),true,(34423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[20, 12, 59, 62, 14, 54],⟨areaIndex (3,5,7),false,(473741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[35, 54, 55, 57, 92, 33, 91],⟨areaIndex (0,1,8),true,(141207/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(141207/1000000)⟩, ⟨areaIndex (3,5,7),false,(473741/1000000)⟩, ⟨areaIndex (3,4,7),true,(34423/250000)⟩,
   ⟨areaIndex (2,4,7),true,(17417/125000)⟩, ⟨areaIndex (2,3,7),true,(111179/1000000)⟩, ⟨areaIndex (0,5,8),true,(76473/500000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (2,7,9),true,(27711/250000)⟩, ⟨areaIndex (1,2,7),true,(58089/500000)⟩,
   ⟨areaIndex (2,3,8),true,(109153/500000)⟩, ⟨areaIndex (4,7,9),true,(40499/250000)⟩, ⟨areaIndex (3,7,9),true,(120583/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[36, 55, 56, 58, 90, 89, 17],⟨areaIndex (0,2,8),true,(75779/200000)⟩⟩, .regular ⟨.polynomial 21,[62, 13],⟨areaIndex (2,4,5),true,(703437/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 86, 77],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 23,[87, 82, 14],⟨areaIndex (0,3,9),true,(306583/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[86, 9, 59],⟨areaIndex (0,4,5),true,(169473/500000)⟩⟩, .regular ⟨.polynomial 25,[69, 66, 19],⟨areaIndex (2,5,8),true,(19723/62500)⟩⟩,
   .regular ⟨.polynomial 26,[70, 13, 58],⟨areaIndex (2,5,9),true,(74211/250000)⟩⟩, .regular ⟨.polynomial 27,[96, 71, 24, 10, 46],⟨areaIndex (0,2,7),true,(6347/50000)⟩⟩,
   .regular ⟨.polynomial 3,[78, 1, 75, 6, 24],⟨areaIndex (2,4,9),true,(156049/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 70, 38, 73, 31],⟨areaIndex (2,4,7),true,(17607/125000)⟩⟩,
   .regular ⟨.polynomial 6,[99, 65, 92, 8, 57],⟨areaIndex (2,4,8),true,(172201/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 66, 6, 5, 50],⟨areaIndex (0,5,8),true,(163317/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(163317/1000000)⟩, ⟨areaIndex (2,4,8),true,(172201/1000000)⟩, ⟨areaIndex (2,4,7),true,(17607/125000)⟩,
   ⟨areaIndex (2,4,9),true,(156049/1000000)⟩, ⟨areaIndex (0,2,7),true,(6347/50000)⟩, ⟨areaIndex (2,5,9),true,(74211/250000)⟩,
   ⟨areaIndex (2,5,8),true,(19723/62500)⟩, ⟨areaIndex (0,4,5),true,(169473/500000)⟩, ⟨areaIndex (0,3,9),true,(306583/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (2,4,5),true,(703437/1000000)⟩, ⟨areaIndex (0,2,8),true,(75779/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[10, 18, 7, 20, 29, 85, 61],⟨areaIndex (1,5,7),true,(36161/200000)⟩⟩, .regular ⟨.polynomial 10,[98, 77, 15, 30, 97, 11, 29],⟨areaIndex (0,4,7),true,(96931/500000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 98, 9, 89, 106, 16, 15],⟨areaIndex (0,1,4),true,(197471/1000000)⟩⟩, .regular ⟨.polynomial 31,[85, 67, 72, 79, 82, 28, 34],⟨areaIndex (3,5,7),true,(18067/100000)⟩⟩,
   .regular ⟨.polynomial 32,[73, 10, 7, 72, 83, 71, 31],⟨areaIndex (5,8,9),true,(171599/1000000)⟩⟩, .regular ⟨.polynomial 33,[87, 69, 77, 24, 15, 28, 33],⟨areaIndex (4,7,9),true,(181001/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 102, 22],⟨areaIndex (0,2,3),true,(331119/1000000)⟩⟩, .regular ⟨.polynomial 11,[101, 7, 74],⟨areaIndex (0,4,5),true,(349317/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 93, 10],⟨areaIndex (1,2,4),true,(175017/500000)⟩⟩, .regular ⟨.polynomial 13,[60, 10, 76],⟨areaIndex (2,5,8),false,(144039/250000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(296563/1000000)⟩⟩, .regular ⟨.polynomial 35,[16],⟨areaIndex (4,5,9),false,(175789/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(175789/250000)⟩, ⟨areaIndex (2,4,9),false,(296563/1000000)⟩, ⟨areaIndex (2,5,8),false,(144039/250000)⟩,
   ⟨areaIndex (1,2,4),true,(175017/500000)⟩, ⟨areaIndex (0,4,5),true,(349317/1000000)⟩, ⟨areaIndex (0,2,3),true,(331119/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(181001/1000000)⟩, ⟨areaIndex (5,8,9),true,(171599/1000000)⟩, ⟨areaIndex (3,5,7),true,(18067/100000)⟩,
   ⟨areaIndex (0,1,4),true,(197471/1000000)⟩, ⟨areaIndex (0,4,7),true,(96931/500000)⟩, ⟨areaIndex (1,5,7),true,(36161/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(349317/1000000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (2,3,4),false,(296563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[76, 30, 110, 18, 6, 24, 86],⟨areaIndex (4,5,7),true,(69603/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[77, 31, 111, 19, 109, 16, 85],⟨areaIndex (4,7,8),true,(103749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[78, 32, 112, 20, 16, 22, 84],⟨areaIndex (5,7,8),true,(134617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[78, 19, 15, 21, 25, 96, 86],⟨areaIndex (3,7,9),true,(128757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[77, 85, 18, 112, 36, 103, 17],⟨areaIndex (1,7,8),true,(107141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[78, 86, 19, 113, 12, 101, 100],⟨areaIndex (2,3,8),true,(110043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 14, 111, 18, 126, 11, 109],⟨areaIndex (1,2,7),true,(120357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[77, 23, 106, 0, 33, 32, 115],⟨areaIndex (0,7,8),true,(138417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[76, 18, 21, 109, 111, 101, 27],⟨areaIndex (2,7,9),true,(28139/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[51, 19, 99, 39, 129, 32, 127],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (2,7,9),true,(28139/250000)⟩, ⟨areaIndex (0,7,8),true,(138417/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120357/1000000)⟩, ⟨areaIndex (2,3,8),true,(110043/500000)⟩, ⟨areaIndex (1,7,8),true,(107141/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128757/1000000)⟩, ⟨areaIndex (5,7,8),true,(134617/1000000)⟩, ⟨areaIndex (4,7,8),true,(103749/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(69603/200000)⟩, ⟨areaIndex (2,3,4),false,(296563/1000000)⟩, ⟨areaIndex (0,2,5),true,(349317/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[75, 91, 30, 25, 11, 16],⟨areaIndex (0,5,8),true,(16963/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 8, 98, 101, 106, 5],⟨areaIndex (2,3,7),true,(111697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 9, 99, 102, 36, 27],⟨areaIndex (2,4,7),true,(7067/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[17, 10, 100, 103, 109, 99, 97],⟨areaIndex (3,4,7),true,(3459/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[18, 11, 101, 104, 56, 96],⟨areaIndex (3,5,7),false,(473229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[77, 96, 97, 99, 38, 26, 133],⟨areaIndex (0,1,8),true,(74189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[78, 97, 98, 100, 23, 131, 17],⟨areaIndex (0,2,8),true,(391871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[79, 98, 99, 101, 13, 25, 95],⟨areaIndex (7,8,9),true,(57397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 27, 72, 99, 90, 89],⟨areaIndex (0,8,9),false,(758247/1000000)⟩⟩, .regular ⟨.polynomial 21,[106, 17],⟨areaIndex (2,4,5),true,(703599/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 130, 121],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 23,[131, 126, 17],⟨areaIndex (0,3,9),true,(314757/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(314757/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(703599/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(758247/1000000)⟩, ⟨areaIndex (7,8,9),true,(57397/500000)⟩, ⟨areaIndex (0,2,8),true,(391871/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(74189/500000)⟩, ⟨areaIndex (3,5,7),false,(473229/1000000)⟩, ⟨areaIndex (3,4,7),true,(3459/25000)⟩,
   ⟨areaIndex (2,4,7),true,(7067/50000)⟩, ⟨areaIndex (2,3,7),true,(111697/1000000)⟩, ⟨areaIndex (0,5,8),true,(16963/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[130, 11, 103],⟨areaIndex (0,4,5),true,(35563/100000)⟩⟩, .regular ⟨.polynomial 36,[16, 18, 110],⟨areaIndex (1,2,8),true,(160249/500000)⟩⟩,
   .regular ⟨.polynomial 0,[125, 123, 10],⟨areaIndex (1,3,4),true,(8109/25000)⟩⟩, .regular ⟨.polynomial 25,[115, 112, 22],⟨areaIndex (2,5,8),true,(320617/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[116, 17, 104],⟨areaIndex (2,5,9),true,(74639/250000)⟩⟩, .regular ⟨.polynomial 27,[142, 117, 28, 14, 92],⟨areaIndex (0,2,7),true,(131403/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[124, 1, 121, 8, 70],⟨areaIndex (2,4,9),true,(156447/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 116, 44, 119, 33],⟨areaIndex (2,4,7),true,(70683/500000)⟩⟩,
   .regular ⟨.polynomial 6,[145, 111, 138, 10, 103],⟨areaIndex (2,4,8),true,(86111/500000)⟩⟩, .regular ⟨.polynomial 28,[32, 112, 8, 5, 96],⟨areaIndex (0,5,8),true,(43533/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 22, 9, 25, 33, 131, 107],⟨areaIndex (1,5,7),true,(189909/1000000)⟩⟩, .regular ⟨.polynomial 37,[116, 26, 4, 134, 126, 132, 33],⟨areaIndex (1,7,9),true,(115967/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(115967/1000000)⟩, ⟨areaIndex (1,5,7),true,(189909/1000000)⟩, ⟨areaIndex (0,5,8),true,(43533/250000)⟩,
   ⟨areaIndex (2,4,8),true,(86111/500000)⟩, ⟨areaIndex (2,4,7),true,(70683/500000)⟩, ⟨areaIndex (2,4,9),true,(156447/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(131403/1000000)⟩, ⟨areaIndex (2,5,9),true,(74639/250000)⟩, ⟨areaIndex (2,5,8),true,(320617/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(8109/25000)⟩, ⟨areaIndex (1,2,8),true,(160249/500000)⟩, ⟨areaIndex (0,4,5),true,(35563/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[145, 124, 20, 35, 144, 14, 76],⟨areaIndex (0,4,7),true,(198393/1000000)⟩⟩, .regular ⟨.polynomial 30,[135, 145, 12, 136, 153, 21, 20],⟨areaIndex (0,1,4),true,(40219/200000)⟩⟩,
   .regular ⟨.polynomial 31,[132, 114, 119, 126, 129, 35, 39],⟨areaIndex (3,5,7),true,(11753/62500)⟩⟩, .regular ⟨.polynomial 32,[120, 11, 8, 119, 130, 118, 37],⟨areaIndex (5,8,9),true,(178767/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[134, 116, 124, 29, 18, 34, 80],⟨areaIndex (4,7,9),true,(189667/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 149, 27],⟨areaIndex (0,2,3),true,(3361/10000)⟩⟩,
   .regular ⟨.polynomial 11,[148, 8, 121],⟨areaIndex (0,4,5),true,(90033/250000)⟩⟩, .regular ⟨.polynomial 13,[106, 10, 122],⟨areaIndex (2,5,8),false,(115227/200000)⟩⟩,
   .regular ⟨.polynomial 16,[22],⟨areaIndex (2,4,9),false,(296401/1000000)⟩⟩, .regular ⟨.polynomial 35,[16],⟨areaIndex (4,5,9),false,(175361/250000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(90033/250000)⟩⟩, .regular ⟨.polynomial 20,[25],⟨areaIndex (2,3,4),false,(296401/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(296401/1000000)⟩, ⟨areaIndex (0,2,5),true,(90033/250000)⟩, ⟨areaIndex (4,5,9),false,(175361/250000)⟩,
   ⟨areaIndex (2,4,9),false,(296401/1000000)⟩, ⟨areaIndex (2,5,8),false,(115227/200000)⟩, ⟨areaIndex (0,4,5),true,(90033/250000)⟩,
   ⟨areaIndex (0,2,3),true,(3361/10000)⟩, ⟨areaIndex (4,7,9),true,(189667/1000000)⟩, ⟨areaIndex (5,8,9),true,(178767/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11753/62500)⟩, ⟨areaIndex (0,1,4),true,(40219/200000)⟩, ⟨areaIndex (0,4,7),true,(198393/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[122, 34, 156, 18, 5, 26, 132],⟨areaIndex (4,5,7),true,(349853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[123, 35, 157, 19, 155, 16, 131],⟨areaIndex (4,7,8),true,(12969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[124, 36, 158, 20, 16, 22, 130],⟨areaIndex (5,7,8),true,(68559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[124, 19, 14, 21, 27, 142, 132],⟨areaIndex (3,7,9),true,(130259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[123, 131, 18, 158, 40, 149, 17],⟨areaIndex (1,7,8),true,(27171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[124, 132, 19, 159, 11, 147, 146],⟨areaIndex (2,3,8),true,(55179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 34, 157, 44, 172, 28, 155],⟨areaIndex (1,2,7),true,(60451/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[123, 23, 152, 0, 37, 36, 161],⟨areaIndex (0,7,8),true,(4421/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[122, 17, 21, 155, 157, 147, 27],⟨areaIndex (2,7,9),true,(1409/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[122, 133, 21, 22, 30, 141, 138],⟨areaIndex (3,4,7),true,(139031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[98, 19, 146, 44, 176, 35, 174],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[122, 138, 31, 26, 12, 16],⟨areaIndex (0,5,8),true,(177043/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(177043/1000000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (3,4,7),true,(139031/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1409/12500)⟩, ⟨areaIndex (0,7,8),true,(4421/31250)⟩, ⟨areaIndex (1,2,7),true,(60451/500000)⟩,
   ⟨areaIndex (2,3,8),true,(55179/250000)⟩, ⟨areaIndex (1,7,8),true,(27171/250000)⟩, ⟨areaIndex (3,7,9),true,(130259/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(68559/500000)⟩, ⟨areaIndex (4,7,8),true,(12969/125000)⟩, ⟨areaIndex (4,5,7),true,(349853/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[16, 9, 145, 148, 153, 6],⟨areaIndex (2,3,7),true,(111803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[17, 10, 146, 149, 39, 28],⟨areaIndex (2,4,7),true,(1131/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[18, 11, 147, 150, 102, 142],⟨areaIndex (3,5,7),false,(23661/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[123, 142, 143, 145, 40, 25, 179],⟨areaIndex (0,1,8),true,(149561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[124, 143, 144, 146, 22, 177, 17],⟨areaIndex (0,2,8),true,(198501/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[125, 144, 145, 147, 13, 24, 141],⟨areaIndex (7,8,9),true,(23317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 26, 118, 145, 136, 135],⟨areaIndex (0,8,9),false,(151593/200000)⟩⟩, .regular ⟨.polynomial 21,[152, 17],⟨areaIndex (2,4,5),true,(351801/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 176, 167],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 23,[177, 172, 17],⟨areaIndex (0,3,9),true,(316259/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[176, 10, 149],⟨areaIndex (0,4,5),true,(363043/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 18, 156],⟨areaIndex (1,2,8),true,(161293/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(161293/500000)⟩, ⟨areaIndex (0,4,5),true,(363043/1000000)⟩, ⟨areaIndex (0,3,9),true,(316259/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(351801/500000)⟩, ⟨areaIndex (0,8,9),false,(151593/200000)⟩,
   ⟨areaIndex (7,8,9),true,(23317/200000)⟩, ⟨areaIndex (0,2,8),true,(198501/500000)⟩, ⟨areaIndex (0,1,8),true,(149561/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(23661/50000)⟩, ⟨areaIndex (2,4,7),true,(1131/8000)⟩, ⟨areaIndex (2,3,7),true,(111803/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[171, 169, 14],⟨areaIndex (1,3,4),true,(325031/1000000)⟩⟩, .regular ⟨.polynomial 25,[161, 158, 22],⟨areaIndex (2,5,8),true,(161559/500000)⟩⟩,
   .regular ⟨.polynomial 26,[162, 17, 150],⟨areaIndex (2,5,9),true,(1867/6250)⟩⟩, .regular ⟨.polynomial 27,[188, 163, 28, 13, 138],⟨areaIndex (0,2,7),true,(66617/500000)⟩⟩,
   .regular ⟨.polynomial 3,[170, 1, 167, 8, 116],⟨areaIndex (2,4,9),true,(156483/1000000)⟩⟩, .regular ⟨.polynomial 28,[30, 156, 6, 3, 140],⟨areaIndex (0,5,8),true,(179231/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 19, 7, 23, 31, 175, 151],⟨areaIndex (1,5,7),true,(96367/500000)⟩⟩, .regular ⟨.polynomial 37,[160, 24, 2, 178, 170, 176, 31],⟨areaIndex (1,7,9),true,(116213/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[189, 168, 22, 33, 188, 12, 120],⟨areaIndex (0,4,7),true,(50201/250000)⟩⟩, .regular ⟨.polynomial 38,[190, 6, 162, 34, 11, 13, 121],⟨areaIndex (0,4,9),true,(485501/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[180, 190, 11, 181, 198, 24, 19],⟨areaIndex (0,1,4),true,(202687/1000000)⟩⟩, .regular ⟨.polynomial 31,[177, 159, 164, 171, 174, 34, 38],⟨areaIndex (3,5,7),true,(188727/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(188727/1000000)⟩, ⟨areaIndex (0,1,4),true,(202687/1000000)⟩, ⟨areaIndex (0,4,9),true,(485501/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(50201/250000)⟩, ⟨areaIndex (1,7,9),true,(116213/1000000)⟩, ⟨areaIndex (1,5,7),true,(96367/500000)⟩,
   ⟨areaIndex (0,5,8),true,(179231/1000000)⟩, ⟨areaIndex (2,4,9),true,(156483/1000000)⟩, ⟨areaIndex (0,2,7),true,(66617/500000)⟩,
   ⟨areaIndex (2,5,9),true,(1867/6250)⟩, ⟨areaIndex (2,5,8),true,(161559/500000)⟩, ⟨areaIndex (1,3,4),true,(325031/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[165, 10, 7, 164, 175, 163, 36],⟨areaIndex (5,8,9),true,(179661/1000000)⟩⟩, .regular ⟨.polynomial 33,[179, 161, 169, 28, 17, 33, 125],⟨areaIndex (4,7,9),true,(191197/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 194, 25],⟨areaIndex (0,2,3),true,(338037/1000000)⟩⟩, .regular ⟨.polynomial 11,[193, 9, 166],⟨areaIndex (0,4,5),true,(365231/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(148199/500000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (4,5,9),false,(4383/6250)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (0,2,5),true,(365231/1000000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (2,3,4),false,(148199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[166, 31, 200, 16, 4, 24, 176],⟨areaIndex (4,5,7),true,(175349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[167, 32, 201, 17, 15, 19, 173],⟨areaIndex (5,7,8),true,(69151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[167, 32, 13, 18, 24, 185, 175],⟨areaIndex (3,7,9),true,(65257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[166, 174, 17, 201, 36, 192, 16],⟨areaIndex (1,7,8),true,(27273/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(27273/250000)⟩, ⟨areaIndex (3,7,9),true,(65257/500000)⟩, ⟨areaIndex (5,7,8),true,(69151/500000)⟩,
   ⟨areaIndex (4,5,7),true,(175349/500000)⟩, ⟨areaIndex (2,3,4),false,(148199/500000)⟩, ⟨areaIndex (0,2,5),true,(365231/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(4383/6250)⟩, ⟨areaIndex (2,4,9),false,(148199/500000)⟩, ⟨areaIndex (0,4,5),true,(365231/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(338037/1000000)⟩, ⟨areaIndex (4,7,9),true,(191197/1000000)⟩, ⟨areaIndex (5,8,9),true,(179661/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[167, 175, 18, 202, 9, 190, 189],⟨areaIndex (2,3,8),true,(220961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[168, 176, 19, 203, 15, 175],⟨areaIndex (4,8,9),true,(111437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[31, 32, 201, 42, 216, 26, 199],⟨areaIndex (1,2,7),true,(121169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[167, 37, 196, 0, 35, 34, 205],⟨areaIndex (0,7,8),true,(142349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[166, 16, 21, 199, 201, 191, 25],⟨areaIndex (2,7,9),true,(3523/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[166, 177, 21, 22, 28, 185, 182],⟨areaIndex (3,4,7),true,(69573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[142, 18, 190, 41, 220, 33, 218],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[166, 10, 191, 41, 216, 12],⟨areaIndex (0,2,7),true,(134091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[167, 183, 30, 71, 13, 16],⟨areaIndex (0,5,8),true,(36127/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[61, 11, 190, 193, 198, 8],⟨areaIndex (2,3,7),true,(55921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[166, 185, 186, 188, 37, 23, 222],⟨areaIndex (0,1,8),true,(18739/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[167, 186, 187, 189, 20, 220, 16],⟨areaIndex (0,2,8),true,(79831/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(79831/200000)⟩, ⟨areaIndex (0,1,8),true,(18739/125000)⟩, ⟨areaIndex (2,3,7),true,(55921/500000)⟩,
   ⟨areaIndex (0,5,8),true,(36127/200000)⟩, ⟨areaIndex (0,2,7),true,(134091/1000000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩,
   ⟨areaIndex (3,4,7),true,(69573/500000)⟩, ⟨areaIndex (2,7,9),true,(3523/31250)⟩, ⟨areaIndex (0,7,8),true,(142349/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121169/1000000)⟩, ⟨areaIndex (4,8,9),true,(111437/1000000)⟩, ⟨areaIndex (2,3,8),true,(220961/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[168, 187, 188, 190, 13, 22, 184],⟨areaIndex (7,8,9),true,(116899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[19, 24, 11, 188, 179, 178],⟨areaIndex (0,8,9),false,(378969/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 218, 209],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 39,[7, 219, 5],⟨areaIndex (0,2,3),true,(338933/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[220, 215, 17],⟨areaIndex (0,3,9),true,(158257/500000)⟩⟩, .regular ⟨.polynomial 24,[219, 8, 192],⟨areaIndex (0,4,5),true,(73327/200000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 18, 199],⟨areaIndex (1,2,8),true,(323261/1000000)⟩⟩, .regular ⟨.polynomial 0,[214, 212, 13],⟨areaIndex (1,3,4),true,(162573/500000)⟩⟩,
   .regular ⟨.polynomial 25,[204, 201, 22],⟨areaIndex (2,5,8),true,(162151/500000)⟩⟩, .regular ⟨.polynomial 26,[205, 16, 193],⟨areaIndex (2,5,9),true,(18671/62500)⟩⟩,
   .regular ⟨.polynomial 3,[212, 0, 209, 50, 158],⟨areaIndex (2,4,9),true,(156487/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 198, 5, 2, 182],⟨areaIndex (0,5,8),true,(18169/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(18169/100000)⟩, ⟨areaIndex (2,4,9),true,(156487/1000000)⟩, ⟨areaIndex (2,5,9),true,(18671/62500)⟩,
   ⟨areaIndex (2,5,8),true,(162151/500000)⟩, ⟨areaIndex (1,3,4),true,(162573/500000)⟩, ⟨areaIndex (1,2,8),true,(323261/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73327/200000)⟩, ⟨areaIndex (0,3,9),true,(158257/500000)⟩, ⟨areaIndex (0,2,3),true,(338933/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (0,8,9),false,(378969/500000)⟩, ⟨areaIndex (7,8,9),true,(116899/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[52, 17, 6, 21, 29, 217, 193],⟨areaIndex (1,5,7),true,(193973/1000000)⟩⟩, .regular ⟨.polynomial 37,[202, 22, 2, 220, 212, 218, 29],⟨areaIndex (1,7,9),true,(116299/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[231, 210, 20, 31, 230, 54, 162],⟨areaIndex (0,4,7),true,(40369/200000)⟩⟩, .regular ⟨.polynomial 38,[232, 5, 204, 32, 10, 55, 163],⟨areaIndex (0,4,9),true,(243207/500000)⟩⟩,
   .regular ⟨.polynomial 30,[222, 232, 10, 223, 240, 22, 61],⟨areaIndex (0,1,4),true,(25427/125000)⟩⟩, .regular ⟨.polynomial 31,[219, 201, 206, 213, 216, 32, 36],⟨areaIndex (3,5,7),true,(94497/500000)⟩⟩,
   .regular ⟨.polynomial 32,[207, 9, 7, 206, 217, 205, 34],⟨areaIndex (5,8,9),true,(45009/250000)⟩⟩, .regular ⟨.polynomial 33,[221, 203, 211, 26, 59, 32, 167],⟨areaIndex (4,7,9),true,(47863/250000)⟩⟩,
   .regular ⟨.polynomial 11,[234, 8, 207],⟨areaIndex (0,4,5),true,(36769/100000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (4,5,9),false,(43829/62500)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (0,2,5),true,(36769/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[205, 25, 239, 27, 2, 63, 215],⟨areaIndex (4,5,7),true,(70221/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(70221/200000)⟩, ⟨areaIndex (0,2,5),true,(36769/100000)⟩, ⟨areaIndex (4,5,9),false,(43829/62500)⟩,
   ⟨areaIndex (0,4,5),true,(36769/100000)⟩, ⟨areaIndex (4,7,9),true,(47863/250000)⟩, ⟨areaIndex (5,8,9),true,(45009/250000)⟩,
   ⟨areaIndex (3,5,7),true,(94497/500000)⟩, ⟨areaIndex (0,1,4),true,(25427/125000)⟩, ⟨areaIndex (0,4,9),true,(243207/500000)⟩,
   ⟨areaIndex (0,4,7),true,(40369/200000)⟩, ⟨areaIndex (1,7,9),true,(116299/1000000)⟩, ⟨areaIndex (1,5,7),true,(193973/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[206, 26, 240, 28, 12, 15, 212],⟨areaIndex (5,7,8),true,(138869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[206, 71, 10, 29, 20, 224, 214],⟨areaIndex (3,7,9),true,(130557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[205, 213, 14, 240, 31, 231, 13],⟨areaIndex (1,7,8),true,(21851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[206, 214, 15, 241, 23, 229, 228],⟨areaIndex (2,3,8),true,(110537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[207, 215, 16, 242, 12, 214],⟨areaIndex (4,8,9),true,(1743/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 28, 240, 37, 255, 22, 238],⟨areaIndex (1,2,7),true,(121253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[206, 76, 235, 0, 31, 30, 244],⟨areaIndex (0,7,8),true,(142689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[205, 13, 18, 238, 240, 230, 21],⟨areaIndex (2,7,9),true,(112737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[205, 216, 18, 19, 24, 224, 221],⟨areaIndex (3,4,7),true,(5567/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[181, 15, 229, 35, 259, 30, 257],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[205, 10, 230, 80, 255, 11],⟨areaIndex (0,2,7),true,(16813/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[206, 222, 26, 110, 12, 14],⟨areaIndex (0,5,8),true,(182369/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(182369/1000000)⟩, ⟨areaIndex (0,2,7),true,(16813/125000)⟩, ⟨areaIndex (0,1,7),true,(120543/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5567/40000)⟩, ⟨areaIndex (2,7,9),true,(112737/1000000)⟩, ⟨areaIndex (0,7,8),true,(142689/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121253/1000000)⟩, ⟨areaIndex (4,8,9),true,(1743/15625)⟩, ⟨areaIndex (2,3,8),true,(110537/500000)⟩,
   ⟨areaIndex (1,7,8),true,(21851/200000)⟩, ⟨areaIndex (3,7,9),true,(130557/1000000)⟩, ⟨areaIndex (5,7,8),true,(138869/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[100, 11, 229, 232, 237, 8],⟨areaIndex (2,3,7),true,(111861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[205, 224, 225, 227, 34, 20, 261],⟨areaIndex (0,1,8),true,(150049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[206, 225, 226, 228, 34, 259, 15],⟨areaIndex (0,2,8),true,(50021/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[207, 226, 227, 229, 13, 19, 223],⟨areaIndex (7,8,9),true,(116951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[18, 21, 11, 227, 218, 217],⟨areaIndex (0,8,9),false,(151587/200000)⟩⟩, .regular ⟨.polynomial 22,[7, 257, 248],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 258, 5],⟨areaIndex (0,2,3),true,(67873/200000)⟩⟩, .regular ⟨.polynomial 23,[259, 254, 17],⟨areaIndex (0,3,9),true,(316557/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[258, 8, 231],⟨areaIndex (0,4,5),true,(368369/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 18, 238],⟨areaIndex (1,2,8),true,(80877/250000)⟩⟩,
   .regular ⟨.polynomial 0,[253, 251, 13],⟨areaIndex (1,3,4),true,(13007/40000)⟩⟩, .regular ⟨.polynomial 25,[243, 240, 22],⟨areaIndex (2,5,8),true,(324869/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(324869/1000000)⟩, ⟨areaIndex (1,3,4),true,(13007/40000)⟩, ⟨areaIndex (1,2,8),true,(80877/250000)⟩,
   ⟨areaIndex (0,4,5),true,(368369/1000000)⟩, ⟨areaIndex (0,3,9),true,(316557/1000000)⟩, ⟨areaIndex (0,2,3),true,(67873/200000)⟩,
   ⟨areaIndex (0,1,3),true,(306543/1000000)⟩, ⟨areaIndex (0,8,9),false,(151587/200000)⟩, ⟨areaIndex (7,8,9),true,(116951/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(50021/125000)⟩, ⟨areaIndex (0,1,8),true,(150049/1000000)⟩, ⟨areaIndex (2,3,7),true,(111861/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[25, 235, 3, 0, 219],⟨areaIndex (0,5,8),true,(182879/1000000)⟩⟩, .regular ⟨.polynomial 29,[89, 15, 4, 19, 26, 254, 230],⟨areaIndex (1,5,7),true,(194537/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[239, 20, 39, 257, 249, 255, 66],⟨areaIndex (1,7,9),true,(58163/500000)⟩⟩, .regular ⟨.polynomial 10,[268, 247, 18, 28, 267, 91, 199],⟨areaIndex (0,4,7),true,(40467/200000)⟩⟩,
   .regular ⟨.polynomial 30,[258, 268, 7, 259, 276, 19, 97],⟨areaIndex (0,1,4),true,(101881/500000)⟩⟩, .regular ⟨.polynomial 31,[255, 237, 242, 249, 252, 29, 72],⟨areaIndex (3,5,7),true,(94561/500000)⟩⟩,
   .regular ⟨.polynomial 33,[256, 238, 246, 22, 94, 28, 202],⟨areaIndex (4,7,9),true,(95747/500000)⟩⟩, .regular ⟨.polynomial 11,[269, 6, 242],⟨areaIndex (0,4,5),true,(368879/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(368879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[239, 20, 273, 22, 1, 97, 249],⟨areaIndex (4,5,7),true,(351301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[240, 21, 274, 23, 9, 10, 246],⟨areaIndex (5,7,8),true,(139143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[240, 105, 7, 24, 15, 258, 248],⟨areaIndex (3,7,9),true,(32641/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(32641/250000)⟩, ⟨areaIndex (5,7,8),true,(139143/1000000)⟩, ⟨areaIndex (4,5,7),true,(351301/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(368879/1000000)⟩, ⟨areaIndex (0,4,5),true,(368879/1000000)⟩, ⟨areaIndex (4,7,9),true,(95747/500000)⟩,
   ⟨areaIndex (3,5,7),true,(94561/500000)⟩, ⟨areaIndex (0,1,4),true,(101881/500000)⟩, ⟨areaIndex (0,4,7),true,(40467/200000)⟩,
   ⟨areaIndex (1,7,9),true,(58163/500000)⟩, ⟨areaIndex (1,5,7),true,(194537/1000000)⟩, ⟨areaIndex (0,5,8),true,(182879/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[239, 247, 11, 274, 26, 265, 10],⟨areaIndex (1,7,8),true,(109327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[240, 248, 12, 275, 18, 263, 262],⟨areaIndex (2,3,8),true,(221129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[21, 22, 273, 31, 288, 16, 271],⟨areaIndex (1,2,7),true,(121283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[239, 109, 268, 0, 25, 24, 277],⟨areaIndex (0,7,8),true,(35711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[237, 248, 13, 14, 17, 256, 253],⟨areaIndex (3,4,7),true,(139183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[213, 11, 261, 28, 291, 23, 289],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[237, 8, 262, 112, 287, 9],⟨areaIndex (0,2,7),true,(8419/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[238, 254, 19, 142, 10, 11],⟨areaIndex (0,5,8),true,(183207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[132, 9, 261, 264, 269, 6],⟨areaIndex (2,3,7),true,(111869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[237, 256, 257, 259, 27, 16, 293],⟨areaIndex (0,1,8),true,(150111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[238, 257, 258, 260, 27, 291, 13],⟨areaIndex (0,2,8),true,(400657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[239, 258, 259, 261, 11, 16, 255],⟨areaIndex (7,8,9),true,(731/6250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(731/6250)⟩, ⟨areaIndex (0,2,8),true,(400657/1000000)⟩, ⟨areaIndex (0,1,8),true,(150111/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(111869/1000000)⟩, ⟨areaIndex (0,5,8),true,(183207/1000000)⟩, ⟨areaIndex (0,2,7),true,(8419/62500)⟩,
   ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (3,4,7),true,(139183/1000000)⟩, ⟨areaIndex (0,7,8),true,(35711/250000)⟩,
   ⟨areaIndex (1,2,7),true,(121283/1000000)⟩, ⟨areaIndex (2,3,8),true,(221129/1000000)⟩, ⟨areaIndex (1,7,8),true,(109327/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[6, 288, 279],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩, .regular ⟨.polynomial 39,[6, 289, 4],⟨areaIndex (0,2,3),true,(339573/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[290, 285, 14],⟨areaIndex (0,3,9),true,(79141/250000)⟩⟩, .regular ⟨.polynomial 24,[289, 7, 262],⟨areaIndex (0,4,5),true,(369207/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 15, 269],⟨areaIndex (1,2,8),true,(32361/100000)⟩⟩, .regular ⟨.polynomial 0,[284, 282, 12],⟨areaIndex (1,3,4),true,(325183/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[274, 271, 19],⟨areaIndex (2,5,8),true,(325143/1000000)⟩⟩, .regular ⟨.polynomial 28,[22, 266, 3, 0, 250],⟨areaIndex (0,5,8),true,(91727/500000)⟩⟩,
   .regular ⟨.polynomial 29,[120, 14, 4, 17, 23, 285, 261],⟨areaIndex (1,5,7),true,(194803/1000000)⟩⟩, .regular ⟨.polynomial 37,[270, 18, 70, 288, 280, 286, 97],⟨areaIndex (1,7,9),true,(23267/200000)⟩⟩,
   .regular ⟨.polynomial 10,[299, 278, 17, 25, 298, 122, 230],⟨areaIndex (0,4,7),true,(25321/125000)⟩⟩, .regular ⟨.polynomial 30,[289, 299, 7, 290, 307, 18, 128],⟨areaIndex (0,1,4),true,(203929/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(203929/1000000)⟩, ⟨areaIndex (0,4,7),true,(25321/125000)⟩, ⟨areaIndex (1,7,9),true,(23267/200000)⟩,
   ⟨areaIndex (1,5,7),true,(194803/1000000)⟩, ⟨areaIndex (0,5,8),true,(91727/500000)⟩, ⟨areaIndex (2,5,8),true,(325143/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(325183/1000000)⟩, ⟨areaIndex (1,2,8),true,(32361/100000)⟩, ⟨areaIndex (0,4,5),true,(369207/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(79141/250000)⟩, ⟨areaIndex (0,2,3),true,(339573/1000000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[286, 268, 276, 52, 124, 24, 232],⟨areaIndex (4,7,9),true,(191501/1000000)⟩⟩, .regular ⟨.polynomial 11,[299, 5, 272],⟨areaIndex (0,4,5),true,(184727/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(184727/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[269, 18, 303, 20, 1, 127, 279],⟨areaIndex (4,5,7),true,(87849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[270, 19, 304, 21, 8, 9, 276],⟨areaIndex (5,7,8),true,(5571/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[270, 135, 6, 22, 14, 288, 278],⟨areaIndex (3,7,9),true,(26113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[269, 277, 10, 304, 24, 295, 9],⟨areaIndex (1,7,8),true,(109361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[270, 278, 11, 305, 17, 293, 292],⟨areaIndex (2,3,8),true,(44231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[51, 20, 303, 28, 318, 15, 301],⟨areaIndex (1,2,7),true,(7581/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[269, 139, 298, 0, 23, 22, 307],⟨areaIndex (0,7,8),true,(142917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[267, 278, 12, 13, 16, 286, 283],⟨areaIndex (3,4,7),true,(69593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[266, 7, 291, 141, 316, 8],⟨areaIndex (0,2,7),true,(134801/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(134801/1000000)⟩, ⟨areaIndex (3,4,7),true,(69593/500000)⟩, ⟨areaIndex (0,7,8),true,(142917/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(7581/62500)⟩, ⟨areaIndex (2,3,8),true,(44231/200000)⟩, ⟨areaIndex (1,7,8),true,(109361/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26113/200000)⟩, ⟨areaIndex (5,7,8),true,(5571/40000)⟩, ⟨areaIndex (4,5,7),true,(87849/250000)⟩,
   ⟨areaIndex (0,2,5),true,(184727/500000)⟩, ⟨areaIndex (0,4,5),true,(184727/500000)⟩, ⟨areaIndex (4,7,9),true,(191501/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[267, 283, 17, 171, 9, 10],⟨areaIndex (0,5,8),true,(183613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[161, 8, 290, 293, 298, 5],⟨areaIndex (2,3,7),true,(55937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[266, 285, 286, 288, 25, 14, 322],⟨areaIndex (0,1,8),true,(150141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[267, 286, 287, 289, 25, 320, 12],⟨areaIndex (0,2,8),true,(400893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[268, 287, 288, 290, 10, 15, 284],⟨areaIndex (7,8,9),true,(116961/1000000)⟩⟩, .regular ⟨.polynomial 23,[317, 312, 11],⟨areaIndex (0,3,9),true,(63313/200000)⟩⟩,
   .regular ⟨.polynomial 24,[316, 5, 289],⟨areaIndex (0,4,5),true,(369613/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 12, 296],⟨areaIndex (1,2,8),true,(323657/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[300, 297, 15],⟨areaIndex (2,5,8),true,(13011/40000)⟩⟩, .regular ⟨.polynomial 28,[18, 292, 2, 0, 276],⟨areaIndex (0,5,8),true,(183733/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[146, 40, 3, 13, 19, 311, 287],⟨areaIndex (1,5,7),true,(194931/1000000)⟩⟩, .regular ⟨.polynomial 10,[324, 303, 12, 20, 323, 147, 255],⟨areaIndex (0,4,7),true,(202681/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(202681/1000000)⟩, ⟨areaIndex (1,5,7),true,(194931/1000000)⟩, ⟨areaIndex (0,5,8),true,(183733/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13011/40000)⟩, ⟨areaIndex (1,2,8),true,(323657/1000000)⟩, ⟨areaIndex (0,4,5),true,(369613/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(63313/200000)⟩, ⟨areaIndex (7,8,9),true,(116961/1000000)⟩, ⟨areaIndex (0,2,8),true,(400893/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(150141/1000000)⟩, ⟨areaIndex (2,3,7),true,(55937/500000)⟩, ⟨areaIndex (0,5,8),true,(183613/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[310, 292, 300, 76, 148, 18, 256],⟨areaIndex (4,7,9),true,(95751/500000)⟩⟩, .regular ⟨.polynomial 11,[323, 3, 296],⟨areaIndex (0,4,5),true,(369733/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(369733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[293, 13, 327, 15, 5, 6, 299],⟨areaIndex (5,7,8),true,(139339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[293, 158, 4, 16, 10, 311, 301],⟨areaIndex (3,7,9),true,(65283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[292, 300, 7, 327, 47, 318, 6],⟨areaIndex (1,7,8),true,(109377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[73, 13, 325, 20, 340, 10, 323],⟨areaIndex (1,2,7),true,(60651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[291, 161, 320, 0, 16, 15, 329],⟨areaIndex (0,7,8),true,(142953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[287, 303, 11, 191, 5, 6],⟨areaIndex (0,5,8),true,(18381/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[285, 304, 305, 307, 4, 8, 301],⟨areaIndex (7,8,9),true,(58481/500000)⟩⟩,
   .regular ⟨.polynomial 23,[334, 329, 5],⟨areaIndex (0,3,9),true,(158283/500000)⟩⟩, .regular ⟨.polynomial 24,[333, 2, 306],⟨areaIndex (0,4,5),true,(36981/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(36981/100000)⟩, ⟨areaIndex (0,3,9),true,(158283/500000)⟩, ⟨areaIndex (7,8,9),true,(58481/500000)⟩,
   ⟨areaIndex (0,5,8),true,(18381/100000)⟩, ⟨areaIndex (0,7,8),true,(142953/1000000)⟩, ⟨areaIndex (1,2,7),true,(60651/500000)⟩,
   ⟨areaIndex (1,7,8),true,(109377/1000000)⟩, ⟨areaIndex (3,7,9),true,(65283/500000)⟩, ⟨areaIndex (5,7,8),true,(139339/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(369733/1000000)⟩, ⟨areaIndex (0,4,5),true,(369733/1000000)⟩, ⟨areaIndex (4,7,9),true,(95751/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[5, 6, 313],⟨areaIndex (1,2,8),true,(323679/1000000)⟩⟩, .regular ⟨.polynomial 25,[317, 314, 9],⟨areaIndex (2,5,8),true,(325339/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 309, 2, 0, 293],⟨areaIndex (0,5,8),true,(45967/250000)⟩⟩, .regular ⟨.polynomial 29,[163, 57, 3, 8, 12, 328, 304],⟨areaIndex (1,5,7),true,(194993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[303, 311, 1, 338, 58, 329, 0],⟨areaIndex (1,7,8),true,(21877/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[84, 7, 336, 9, 351, 4, 334],⟨areaIndex (1,2,7),true,(15163/125000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 1, 319],⟨areaIndex (1,2,8),true,(323689/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(323689/1000000)⟩, ⟨areaIndex (1,2,7),true,(15163/125000)⟩, ⟨areaIndex (1,7,8),true,(21877/200000)⟩,
   ⟨areaIndex (1,5,7),true,(194993/1000000)⟩, ⟨areaIndex (0,5,8),true,(45967/250000)⟩, ⟨areaIndex (2,5,8),true,(325339/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(323679/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(158283/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(323689/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(351801/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage1
