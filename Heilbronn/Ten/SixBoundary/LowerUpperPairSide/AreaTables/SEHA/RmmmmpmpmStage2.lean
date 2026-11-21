module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31919/250000),(609137/1000000)), ((106611/1000000),(297631/1000000)), ((54323/100000),(166691/200000)), ((82149/100000),(907/1000)), ((152791/500000),(724227/1000000)), ((82149/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((530027/1000000),(417593/500000)), ((152283/500000),(566739/1000000)), ((2101/8000),(30463/50000)), ((316703/1000000),(348807/500000)), ((833369/1000000),(1)), ((399/3125),(213/1000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(68098593487/100000000000)⟩, ⟨areaIndex (3,8,9),false,(114930217/200000000)⟩, ⟨areaIndex (3,5,9),false,(794816683/1000000000)⟩,
   ⟨areaIndex (3,4,5),false,(17851/100000)⟩, ⟨areaIndex (2,5,9),false,(57247799/100000000)⟩, ⟨areaIndex (2,4,9),false,(15855907/31250000)⟩,
   ⟨areaIndex (2,3,9),false,(889924991/2500000000)⟩, ⟨areaIndex (2,3,5),false,(94947961/100000000)⟩, ⟨areaIndex (1,4,9),false,(678112799/781250000)⟩,
   ⟨areaIndex (1,4,7),false,(333987599207/500000000000)⟩, ⟨areaIndex (1,3,9),false,(17405897887/25000000000)⟩, ⟨areaIndex (1,2,9),false,(38704443/250000000)⟩,
   ⟨areaIndex (1,2,3),false,(164811877/250000000)⟩, ⟨areaIndex (0,5,9),false,(218081/250000)⟩, ⟨areaIndex (0,4,9),false,(109040347209/125000000000)⟩,
   ⟨areaIndex (0,3,9),false,(19483/25000)⟩, ⟨areaIndex (0,3,7),false,(276671003759/500000000000)⟩, ⟨areaIndex (0,3,5),false,(218081/250000)⟩,
   ⟨areaIndex (0,2,9),false,(39394349749/100000000000)⟩, ⟨areaIndex (0,2,3),false,(171478481333/200000000000)⟩, ⟨areaIndex (0,1,3),false,(697790262553/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(66198381451/500000000000)⟩, ⟨areaIndex (3,5,9),true,(60849/100000)⟩,
   ⟨areaIndex (3,4,9),true,(16780511277/100000000000)⟩, ⟨areaIndex (3,4,7),true,(99674394663/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(82149/100000)⟩, ⟨areaIndex (1,5,9),true,(4781049357/10000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(27006368679/100000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(82149/100000)⟩, ⟨areaIndex (1,3,4),true,(78861607/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(212353/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(175142573099/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(53181574309/500000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(33003705349/250000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (68098593487/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (114930217/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (794816683/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (17851/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (57247799/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (15855907/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (889924991/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94947961/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (678112799/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (333987599207/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (17405897887/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (38704443/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (164811877/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218081/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109040347209/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (19483/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (276671003759/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218081/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (39394349749/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (171478481333/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (697790262553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (66198381451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (60849/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (16780511277/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (99674394663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (82149/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (4781049357/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (27006368679/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (82149/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (78861607/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (212353/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (175142573099/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (53181574309/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (33003705349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 4 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 5 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 3 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 2 3 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,3,5)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,7,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,5,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((2726/3125),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 3 0 7 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 8 0 1 2 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,4,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,2,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,5,9) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,5,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (4,7,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((2726/3125),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,2,4) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,3,4,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,3,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hbox hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   clause61_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 21],⟨areaIndex (1,7,8),false,(53627/200000)⟩⟩, .regular ⟨.polynomial 1,[42, 40, 32],⟨areaIndex (2,3,4),true,(142837/500000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 43, 38],⟨areaIndex (3,5,7),false,(14437/25000)⟩⟩, .regular ⟨.polynomial 3,[31, 29, 26],⟨areaIndex (4,5,9),true,(79599/250000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 66, 70, 69, 24],⟨areaIndex (0,2,5),true,(30199/250000)⟩⟩, .regular ⟨.polynomial 5,[74, 64, 73, 69, 24],⟨areaIndex (0,1,9),true,(1717/15625)⟩⟩,
   .regular ⟨.polynomial 6,[66, 59, 65, 60, 22],⟨areaIndex (0,8,9),true,(13227/100000)⟩⟩, .regular ⟨.polynomial 7,[76, 47, 72, 58, 19],⟨areaIndex (0,2,9),true,(55511/500000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 44, 3, 49, 15],⟨areaIndex (0,2,7),true,(2697/12500)⟩⟩, .regular ⟨.polynomial 9,[72, 50, 70, 7, 28],⟨areaIndex (3,4,7),true,(111957/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 50, 69, 51, 29],⟨areaIndex (3,7,9),true,(105539/1000000)⟩⟩, .regular ⟨.polynomial 11,[78, 36, 68, 56, 19],⟨areaIndex (0,4,8),true,(14599/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(14599/125000)⟩, ⟨areaIndex (3,7,9),true,(105539/1000000)⟩, ⟨areaIndex (3,4,7),true,(111957/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2697/12500)⟩, ⟨areaIndex (0,2,9),true,(55511/500000)⟩, ⟨areaIndex (0,8,9),true,(13227/100000)⟩,
   ⟨areaIndex (0,1,9),true,(1717/15625)⟩, ⟨areaIndex (0,2,5),true,(30199/250000)⟩, ⟨areaIndex (4,5,9),true,(79599/250000)⟩,
   ⟨areaIndex (3,5,7),false,(14437/25000)⟩, ⟨areaIndex (2,3,4),true,(142837/500000)⟩, ⟨areaIndex (1,7,8),false,(53627/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 34, 47, 41, 16],⟨areaIndex (3,5,8),true,(116151/500000)⟩⟩, .regular ⟨.polynomial 13,[72, 34, 6, 2, 14],⟨areaIndex (0,7,9),true,(136607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 37, 57, 40, 14],⟨areaIndex (1,7,9),true,(16007/100000)⟩⟩, .regular ⟨.polynomial 15,[45, 38, 44, 41, 15],⟨areaIndex (3,7,9),true,(3313/31250)⟩⟩,
   .regular ⟨.polynomial 16,[58, 70, 52, 76, 57, 71, 13],⟨areaIndex (0,2,8),true,(38441/200000)⟩⟩, .regular ⟨.polynomial 17,[40, 67, 43, 66, 13, 65, 27],⟨areaIndex (4,5,7),true,(48599/250000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 63, 42, 85, 72, 64, 27],⟨areaIndex (0,5,8),true,(11853/125000)⟩⟩, .regular ⟨.polynomial 19,[73, 63, 40, 86, 5, 64, 28],⟨areaIndex (0,8,9),true,(67011/500000)⟩⟩,
   .regular ⟨.polynomial 20,[81, 42, 74, 49, 80, 43, 33],⟨areaIndex (3,7,8),true,(104531/1000000)⟩⟩, .regular ⟨.polynomial 21,[73, 44, 62, 64, 69, 55, 23],⟨areaIndex (1,2,7),true,(7577/62500)⟩⟩,
   .regular ⟨.polynomial 22,[89, 43, 66, 76, 16, 49, 36],⟨areaIndex (1,7,8),true,(49889/500000)⟩⟩, .regular ⟨.polynomial 23,[88, 44, 63, 77, 15, 2, 38],⟨areaIndex (2,7,8),true,(108807/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(108807/1000000)⟩, ⟨areaIndex (1,7,8),true,(49889/500000)⟩, ⟨areaIndex (1,2,7),true,(7577/62500)⟩,
   ⟨areaIndex (3,7,8),true,(104531/1000000)⟩, ⟨areaIndex (0,8,9),true,(67011/500000)⟩, ⟨areaIndex (0,5,8),true,(11853/125000)⟩,
   ⟨areaIndex (4,5,7),true,(48599/250000)⟩, ⟨areaIndex (0,2,8),true,(38441/200000)⟩, ⟨areaIndex (3,7,9),true,(3313/31250)⟩,
   ⟨areaIndex (1,7,9),true,(16007/100000)⟩, ⟨areaIndex (0,7,9),true,(136607/1000000)⟩, ⟨areaIndex (3,5,8),true,(116151/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[44, 90, 73],⟨areaIndex (0,3,5),true,(216699/1000000)⟩⟩, .regular ⟨.polynomial 25,[44, 8, 85],⟨areaIndex (2,3,8),false,(143047/250000)⟩⟩,
   .regular ⟨.polynomial 26,[86, 80, 5],⟨areaIndex (0,3,7),true,(290531/1000000)⟩⟩, .regular ⟨.polynomial 27,[42, 13, 11],⟨areaIndex (0,3,7),false,(536697/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 82, 55],⟨areaIndex (0,4,7),true,(37849/125000)⟩⟩, .regular ⟨.polynomial 29,[10, 83, 53],⟨areaIndex (0,5,7),true,(35103/125000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 10, 52],⟨areaIndex (0,5,9),true,(160923/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 79, 72],⟨areaIndex (1,2,3),true,(9601/31250)⟩⟩,
   .regular ⟨.polynomial 32,[40, 17, 58],⟨areaIndex (1,4,7),false,(122983/200000)⟩⟩, .regular ⟨.polynomial 33,[74, 72, 23],⟨areaIndex (2,3,4),true,(297957/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[75, 10, 13],⟨areaIndex (2,3,8),true,(153169/500000)⟩⟩, .regular ⟨.polynomial 35,[70, 11, 59],⟨areaIndex (2,5,7),true,(294807/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(294807/1000000)⟩, ⟨areaIndex (2,3,8),true,(153169/500000)⟩, ⟨areaIndex (2,3,4),true,(297957/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(122983/200000)⟩, ⟨areaIndex (1,2,3),true,(9601/31250)⟩, ⟨areaIndex (0,5,9),true,(160923/500000)⟩,
   ⟨areaIndex (0,5,7),true,(35103/125000)⟩, ⟨areaIndex (0,4,7),true,(37849/125000)⟩, ⟨areaIndex (0,3,7),false,(536697/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(290531/1000000)⟩, ⟨areaIndex (2,3,8),false,(143047/250000)⟩, ⟨areaIndex (0,3,5),true,(216699/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[15, 20, 57],⟨areaIndex (3,8,9),true,(303547/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 63, 60],⟨areaIndex (4,5,9),true,(95099/250000)⟩⟩,
   .regular ⟨.polynomial 38,[70],⟨areaIndex (3,5,9),false,(19483/25000)⟩⟩, .support 39 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [8, 43] ⟨areaIndex (0,2,5),true,(70869/500000)⟩,
   .regular ⟨.polynomial 40,[8],⟨areaIndex (1,2,5),true,(9601/31250)⟩⟩, .regular ⟨.polynomial 41,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[61, 83, 15, 33, 105, 8],⟨areaIndex (3,4,7),true,(119961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[62, 84, 16, 34, 18, 85],⟨areaIndex (3,5,7),true,(30187/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[63, 85, 17, 35, 103, 84],⟨areaIndex (3,7,9),true,(10679/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[17, 24, 99, 105, 104, 31],⟨areaIndex (0,8,9),true,(143929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[61, 1, 32, 19, 61],⟨areaIndex (0,7,9),false,(381999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[62, 2, 33, 20, 105, 79, 9],⟨areaIndex (4,5,7),true,(200141/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(200141/1000000)⟩, ⟨areaIndex (0,7,9),false,(381999/1000000)⟩, ⟨areaIndex (0,8,9),true,(143929/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(10679/100000)⟩, ⟨areaIndex (3,5,7),true,(30187/100000)⟩, ⟨areaIndex (3,4,7),true,(119961/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(9601/31250)⟩, ⟨areaIndex (0,2,5),true,(70869/500000)⟩,
   ⟨areaIndex (3,5,9),false,(19483/25000)⟩, ⟨areaIndex (4,5,9),true,(95099/250000)⟩, ⟨areaIndex (3,8,9),true,(303547/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[63, 11, 2, 108, 63],⟨areaIndex (3,8,9),false,(542391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[16, 76, 26, 94, 115, 107, 19],⟨areaIndex (0,5,8),true,(60703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[17, 77, 27, 95, 101, 87, 83],⟨areaIndex (2,8,9),true,(6159/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[9, 7, 15, 92, 70, 26],⟨areaIndex (0,3,7),false,(468577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[10, 8, 16, 93, 10],⟨areaIndex (3,5,7),false,(519193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 40, 88, 18, 122, 121, 119],⟨areaIndex (0,1,8),true,(112071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[58, 76, 3, 89, 20, 86, 84],⟨areaIndex (3,4,8),true,(138447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[16, 78, 10, 11, 23, 14, 106],⟨areaIndex (1,2,7),true,(147921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[7, 77, 11, 35, 115, 10],⟨areaIndex (0,7,9),true,(147333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[57, 80, 83, 9, 103, 65],⟨areaIndex (1,4,7),false,(148507/250000)⟩⟩,
   .regular ⟨.polynomial 42,[112, 34],⟨areaIndex (0,2,3),true,(708657/1000000)⟩⟩, .regular ⟨.polynomial 0,[36, 80],⟨areaIndex (1,4,9),true,(174907/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(174907/250000)⟩, ⟨areaIndex (0,2,3),true,(708657/1000000)⟩, ⟨areaIndex (1,4,7),false,(148507/250000)⟩,
   ⟨areaIndex (0,7,9),true,(147333/1000000)⟩, ⟨areaIndex (1,2,7),true,(147921/1000000)⟩, ⟨areaIndex (3,4,8),true,(138447/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(112071/1000000)⟩, ⟨areaIndex (3,5,7),false,(519193/1000000)⟩, ⟨areaIndex (0,3,7),false,(468577/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(6159/50000)⟩, ⟨areaIndex (0,5,8),true,(60703/500000)⟩, ⟨areaIndex (3,8,9),false,(542391/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[6, 120, 107],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 115, 85],⟨areaIndex (0,5,7),true,(153703/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 110, 103],⟨areaIndex (1,2,3),true,(333921/1000000)⟩⟩, .regular ⟨.polynomial 46,[110, 108, 8],⟨areaIndex (1,3,4),true,(324447/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[105, 103, 21],⟨areaIndex (2,3,4),true,(305961/1000000)⟩⟩, .regular ⟨.polynomial 3,[17, 91, 88],⟨areaIndex (4,5,9),true,(386141/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[135, 125, 5, 58, 85],⟨areaIndex (0,1,9),true,(113873/1000000)⟩⟩, .regular ⟨.polynomial 6,[127, 10, 126, 121, 15],⟨areaIndex (0,8,9),true,(83491/500000)⟩⟩,
   .regular ⟨.polynomial 7,[137, 108, 9, 119, 80],⟨areaIndex (0,2,9),true,(113089/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 33, 29, 110, 27],⟨areaIndex (0,2,7),true,(244871/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 105, 29, 35, 28],⟨areaIndex (1,2,8),true,(69003/500000)⟩⟩, .regular ⟨.polynomial 9,[134, 112, 44, 6, 90],⟨areaIndex (3,4,7),true,(122673/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(122673/1000000)⟩, ⟨areaIndex (1,2,8),true,(69003/500000)⟩, ⟨areaIndex (0,2,7),true,(244871/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(113089/1000000)⟩, ⟨areaIndex (0,8,9),true,(83491/500000)⟩, ⟨areaIndex (0,1,9),true,(113873/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(386141/1000000)⟩, ⟨areaIndex (2,3,4),true,(305961/1000000)⟩, ⟨areaIndex (1,3,4),true,(324447/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(333921/1000000)⟩, ⟨areaIndex (0,5,7),true,(153703/500000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[43, 93, 126, 98, 25],⟨areaIndex (4,7,8),true,(96357/1000000)⟩⟩, .regular ⟨.polynomial 16,[115, 127, 37, 133, 114, 23, 20],⟨areaIndex (0,2,8),true,(110851/500000)⟩⟩,
   .regular ⟨.polynomial 17,[97, 10, 100, 123, 8, 122, 84],⟨areaIndex (4,5,7),true,(204647/1000000)⟩⟩, .regular ⟨.polynomial 49,[129, 115, 96, 16, 7, 116, 49],⟨areaIndex (0,7,9),true,(39359/250000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 98, 130, 105, 136, 99, 89],⟨areaIndex (3,7,8),true,(105761/1000000)⟩⟩, .regular ⟨.polynomial 50,[146, 101, 36, 131, 143, 53, 76],⟨areaIndex (0,2,5),true,(35311/200000)⟩⟩,
   .regular ⟨.polynomial 22,[145, 99, 18, 132, 11, 5, 92],⟨areaIndex (1,7,8),true,(101241/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 100, 119, 133, 10, 2, 94],⟨areaIndex (2,7,8),true,(27753/250000)⟩⟩,
   .regular ⟨.polynomial 25,[99, 6, 140],⟨areaIndex (2,3,8),false,(542691/1000000)⟩⟩, .regular ⟨.polynomial 26,[141, 135, 4],⟨areaIndex (0,3,7),true,(291761/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 127, 120],⟨areaIndex (1,2,4),true,(162003/500000)⟩⟩, .regular ⟨.polynomial 33,[124, 122, 11],⟨areaIndex (2,3,4),true,(308673/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(308673/1000000)⟩, ⟨areaIndex (1,2,4),true,(162003/500000)⟩, ⟨areaIndex (0,3,7),true,(291761/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(542691/1000000)⟩, ⟨areaIndex (2,7,8),true,(27753/250000)⟩, ⟨areaIndex (1,7,8),true,(101241/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(35311/200000)⟩, ⟨areaIndex (3,7,8),true,(105761/1000000)⟩, ⟨areaIndex (0,7,9),true,(39359/250000)⟩,
   ⟨areaIndex (4,5,7),true,(204647/1000000)⟩, ⟨areaIndex (0,2,8),true,(110851/500000)⟩, ⟨areaIndex (4,7,8),true,(96357/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[125, 4, 7],⟨areaIndex (2,3,8),true,(309773/1000000)⟩⟩, .regular ⟨.polynomial 35,[120, 5, 109],⟨areaIndex (2,5,7),true,(74253/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 41, 107],⟨areaIndex (3,8,9),true,(305551/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 113, 110],⟨areaIndex (4,5,9),true,(390647/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25],⟨areaIndex (1,2,5),true,(333921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[108, 130, 7, 19, 11, 47],⟨areaIndex (2,5,7),false,(480827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[109, 131, 8, 20, 153, 6],⟨areaIndex (3,4,7),true,(24807/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[110, 132, 9, 21, 66, 133],⟨areaIndex (3,5,7),true,(37881/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[111, 133, 10, 22, 151, 132],⟨areaIndex (3,7,9),true,(106923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[41, 16, 147, 153, 152, 17],⟨areaIndex (0,8,9),true,(168987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[42, 17, 148, 154, 163, 31, 38],⟨areaIndex (1,2,8),true,(37929/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[110, 2, 19, 13, 110],⟨areaIndex (0,7,9),false,(95159/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(95159/250000)⟩, ⟨areaIndex (1,2,8),true,(37929/250000)⟩, ⟨areaIndex (0,8,9),true,(168987/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(106923/1000000)⟩, ⟨areaIndex (3,5,7),true,(37881/125000)⟩, ⟨areaIndex (3,4,7),true,(24807/200000)⟩,
   ⟨areaIndex (2,5,7),false,(480827/1000000)⟩, ⟨areaIndex (1,2,5),true,(333921/1000000)⟩, ⟨areaIndex (4,5,9),true,(390647/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(305551/1000000)⟩, ⟨areaIndex (2,5,7),true,(74253/250000)⟩, ⟨areaIndex (2,3,8),true,(309773/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[111, 9, 2, 156, 159, 153],⟨areaIndex (0,4,8),true,(30199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[112, 10, 3, 157, 112],⟨areaIndex (3,8,9),false,(517333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[40, 25, 19, 143, 164, 156, 36],⟨areaIndex (0,5,8),true,(126567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[41, 26, 20, 144, 150, 136, 132],⟨areaIndex (2,8,9),true,(1247/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[58, 8, 14, 141, 119, 75],⟨areaIndex (0,3,7),false,(466493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[59, 9, 15, 142, 59],⟨areaIndex (3,5,7),false,(129247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[60, 89, 137, 17, 171, 41, 168],⟨areaIndex (0,1,8),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 127, 23, 138, 19, 135, 12],⟨areaIndex (3,4,8),true,(140717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[6, 125, 11, 27, 163, 10],⟨areaIndex (0,7,9),true,(31937/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[105, 128, 131, 30, 22, 16, 156],⟨areaIndex (1,2,7),true,(157449/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[160, 26],⟨areaIndex (0,2,3),true,(355431/500000)⟩⟩, .regular ⟨.polynomial 0,[28, 128],⟨areaIndex (1,4,9),true,(701091/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(701091/1000000)⟩, ⟨areaIndex (0,2,3),true,(355431/500000)⟩, ⟨areaIndex (1,2,7),true,(157449/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(31937/200000)⟩, ⟨areaIndex (3,4,8),true,(140717/1000000)⟩, ⟨areaIndex (0,1,8),true,(114027/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(129247/250000)⟩, ⟨areaIndex (0,3,7),false,(466493/1000000)⟩, ⟨areaIndex (2,8,9),true,(1247/10000)⟩,
   ⟨areaIndex (0,5,8),true,(126567/1000000)⟩, ⟨areaIndex (3,8,9),false,(517333/1000000)⟩, ⟨areaIndex (0,4,8),true,(30199/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[5, 168, 155],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 163, 36],⟨areaIndex (0,4,7),true,(310153/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 164, 134],⟨areaIndex (0,5,7),true,(312567/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 17, 133],⟨areaIndex (0,5,9),true,(194277/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 160, 153],⟨areaIndex (1,2,3),true,(343449/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 158, 151],⟨areaIndex (1,2,4),true,(84429/250000)⟩⟩,
   .regular ⟨.polynomial 46,[161, 159, 10],⟨areaIndex (1,3,4),true,(326717/1000000)⟩⟩, .regular ⟨.polynomial 1,[156, 154, 24],⟨areaIndex (2,3,4),true,(62007/200000)⟩⟩,
   .regular ⟨.polynomial 55,[151, 16, 138],⟨areaIndex (2,5,9),true,(3107/10000)⟩⟩, .regular ⟨.polynomial 5,[186, 176, 8, 48, 136],⟨areaIndex (0,1,9),true,(2297/20000)⟩⟩,
   .regular ⟨.polynomial 6,[178, 13, 177, 172, 17],⟨areaIndex (0,8,9),true,(17019/100000)⟩⟩, .regular ⟨.polynomial 7,[188, 159, 12, 170, 131],⟨areaIndex (0,2,9),true,(567/5000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(567/5000)⟩, ⟨areaIndex (0,8,9),true,(17019/100000)⟩, ⟨areaIndex (0,1,9),true,(2297/20000)⟩,
   ⟨areaIndex (2,5,9),true,(3107/10000)⟩, ⟨areaIndex (2,3,4),true,(62007/200000)⟩, ⟨areaIndex (1,3,4),true,(326717/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(84429/250000)⟩, ⟨areaIndex (1,2,3),true,(343449/1000000)⟩, ⟨areaIndex (0,5,9),true,(194277/500000)⟩,
   ⟨areaIndex (0,5,7),true,(312567/1000000)⟩, ⟨areaIndex (0,4,7),true,(310153/1000000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[13, 34, 42, 161, 78],⟨areaIndex (0,2,7),true,(125443/500000)⟩⟩, .regular ⟨.polynomial 9,[184, 162, 39, 5, 140],⟨areaIndex (3,4,7),true,(62249/500000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 151, 171, 5, 80],⟨areaIndex (1,5,9),true,(505429/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 144, 177, 149, 27],⟨areaIndex (4,7,8),true,(98501/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 147, 1, 150, 124],⟨areaIndex (1,7,9),true,(16477/100000)⟩⟩, .regular ⟨.polynomial 16,[167, 179, 39, 185, 166, 26, 23],⟨areaIndex (0,2,8),true,(223973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[149, 11, 152, 175, 38, 174, 136],⟨areaIndex (4,5,7),true,(205553/1000000)⟩⟩, .regular ⟨.polynomial 49,[181, 167, 148, 20, 8, 168, 46],⟨areaIndex (0,7,9),true,(166921/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 150, 182, 157, 188, 151, 141],⟨areaIndex (3,7,8),true,(26473/250000)⟩⟩, .regular ⟨.polynomial 50,[198, 153, 40, 183, 195, 49, 128],⟨areaIndex (0,2,5),true,(11661/62500)⟩⟩,
   .regular ⟨.polynomial 22,[197, 151, 22, 184, 12, 6, 144],⟨areaIndex (1,7,8),true,(101787/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 152, 171, 185, 11, 2, 146],⟨areaIndex (2,7,8),true,(111337/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(111337/1000000)⟩, ⟨areaIndex (1,7,8),true,(101787/1000000)⟩, ⟨areaIndex (0,2,5),true,(11661/62500)⟩,
   ⟨areaIndex (3,7,8),true,(26473/250000)⟩, ⟨areaIndex (0,7,9),true,(166921/1000000)⟩, ⟨areaIndex (4,5,7),true,(205553/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(223973/1000000)⟩, ⟨areaIndex (1,7,9),true,(16477/100000)⟩, ⟨areaIndex (4,7,8),true,(98501/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(505429/1000000)⟩, ⟨areaIndex (3,4,7),true,(62249/500000)⟩, ⟨areaIndex (0,2,7),true,(125443/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[151, 6, 192],⟨areaIndex (2,3,8),false,(27021/50000)⟩⟩, .regular ⟨.polynomial 57,[148, 21, 162],⟨areaIndex (0,3,5),true,(54431/250000)⟩⟩,
   .regular ⟨.polynomial 26,[194, 188, 5],⟨areaIndex (0,3,7),true,(72973/250000)⟩⟩, .regular ⟨.polynomial 58,[149, 7, 161],⟨areaIndex (0,4,7),false,(306201/500000)⟩⟩,
   .regular ⟨.polynomial 33,[177, 175, 14],⟨areaIndex (2,3,4),true,(155249/500000)⟩⟩, .regular ⟨.polynomial 34,[178, 5, 8],⟨areaIndex (2,3,8),true,(310229/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[173, 6, 162],⟨areaIndex (2,5,7),true,(297337/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 46, 160],⟨areaIndex (3,8,9),true,(61163/200000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 166, 163],⟨areaIndex (4,5,9),true,(391553/1000000)⟩⟩, .regular ⟨.polynomial 59,[17, 167, 162],⟨areaIndex (4,8,9),true,(284501/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(343449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[162, 184, 8, 22, 13, 101],⟨areaIndex (2,5,7),false,(239801/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(239801/500000)⟩, ⟨areaIndex (1,2,5),true,(343449/1000000)⟩, ⟨areaIndex (4,8,9),true,(284501/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(391553/1000000)⟩, ⟨areaIndex (3,8,9),true,(61163/200000)⟩, ⟨areaIndex (2,5,7),true,(297337/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(310229/1000000)⟩, ⟨areaIndex (2,3,4),true,(155249/500000)⟩, ⟨areaIndex (0,4,7),false,(306201/500000)⟩,
   ⟨areaIndex (0,3,7),true,(72973/250000)⟩, ⟨areaIndex (0,3,5),true,(54431/250000)⟩, ⟨areaIndex (2,3,8),false,(27021/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[163, 185, 9, 23, 207, 7],⟨areaIndex (3,4,7),true,(124703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[164, 186, 10, 24, 11, 187],⟨areaIndex (3,5,7),true,(60657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[165, 187, 11, 25, 205, 186],⟨areaIndex (3,7,9),true,(53469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[46, 18, 201, 207, 206, 19],⟨areaIndex (0,8,9),true,(171633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[47, 19, 202, 208, 217, 35, 42],⟨areaIndex (1,2,8),true,(77889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[164, 2, 21, 14, 164],⟨areaIndex (0,7,9),false,(38049/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[165, 10, 2, 210, 213, 207],⟨areaIndex (0,4,8),true,(12139/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[15, 27, 205, 0, 33, 43, 26],⟨areaIndex (1,8,9),true,(53443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[94, 28, 21, 197, 218, 210, 41],⟨areaIndex (0,5,8),true,(1019/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[95, 29, 22, 198, 204, 190, 186],⟨areaIndex (2,8,9),true,(124871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,5, false⟩,[162, 12, 2, 199, 203, 157, 183],⟨areaIndex (3,5,8),true,(14599/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[113, 9, 16, 196, 174, 21],⟨areaIndex (0,3,7),false,(466081/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(466081/1000000)⟩, ⟨areaIndex (3,5,8),true,(14599/62500)⟩, ⟨areaIndex (2,8,9),true,(124871/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1019/8000)⟩, ⟨areaIndex (1,8,9),true,(53443/250000)⟩, ⟨areaIndex (0,4,8),true,(12139/100000)⟩,
   ⟨areaIndex (0,7,9),false,(38049/100000)⟩, ⟨areaIndex (1,2,8),true,(77889/500000)⟩, ⟨areaIndex (0,8,9),true,(171633/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(53469/500000)⟩, ⟨areaIndex (3,5,7),true,(60657/200000)⟩, ⟨areaIndex (3,4,7),true,(124703/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[114, 10, 17, 197, 114],⟨areaIndex (3,5,7),false,(516663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[115, 2, 192, 19, 226, 48, 223],⟨areaIndex (0,1,8),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 182, 26, 193, 21, 190, 13],⟨areaIndex (3,4,8),true,(70661/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[159, 182, 185, 32, 45, 16, 210],⟨areaIndex (1,2,7),true,(160623/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[214, 28],⟨areaIndex (0,2,3),true,(711187/1000000)⟩⟩, .regular ⟨.polynomial 0,[30, 182],⟨areaIndex (1,4,9),true,(701637/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 222, 209],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 217, 39],⟨areaIndex (0,4,7),true,(312891/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 218, 188],⟨areaIndex (0,5,7),true,(2507/8000)⟩⟩, .regular ⟨.polynomial 53,[12, 17, 187],⟨areaIndex (0,5,9),true,(49001/125000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 214, 207],⟨areaIndex (1,2,3),true,(346623/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 212, 205],⟨areaIndex (1,2,4),true,(170889/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(170889/500000)⟩, ⟨areaIndex (1,2,3),true,(346623/1000000)⟩, ⟨areaIndex (0,5,9),true,(49001/125000)⟩,
   ⟨areaIndex (0,5,7),true,(2507/8000)⟩, ⟨areaIndex (0,4,7),true,(312891/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(701637/1000000)⟩, ⟨areaIndex (0,2,3),true,(711187/1000000)⟩, ⟨areaIndex (1,2,7),true,(160623/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(70661/500000)⟩, ⟨areaIndex (0,1,8),true,(114227/1000000)⟩, ⟨areaIndex (3,5,7),false,(516663/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[215, 213, 9],⟨areaIndex (1,3,4),true,(163661/500000)⟩⟩, .regular ⟨.polynomial 1,[210, 208, 24],⟨areaIndex (2,3,4),true,(310703/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[205, 16, 192],⟨areaIndex (2,5,9),true,(310871/1000000)⟩⟩, .regular ⟨.polynomial 5,[240, 230, 8, 51, 190],⟨areaIndex (0,1,9),true,(22997/200000)⟩⟩,
   .regular ⟨.polynomial 6,[232, 44, 231, 226, 16],⟨areaIndex (0,8,9),true,(21473/125000)⟩⟩, .regular ⟨.polynomial 7,[242, 213, 12, 224, 185],⟨areaIndex (0,2,9),true,(56723/500000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 35, 44, 215, 132],⟨areaIndex (0,2,7),true,(10091/40000)⟩⟩, .regular ⟨.polynomial 9,[238, 216, 40, 5, 194],⟨areaIndex (3,4,7),true,(124773/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 205, 225, 5, 134],⟨areaIndex (1,5,9),true,(63997/125000)⟩⟩, .regular ⟨.polynomial 48,[13, 198, 231, 203, 27],⟨areaIndex (4,7,8),true,(12401/125000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 201, 1, 204, 178],⟨areaIndex (1,7,9),true,(165739/1000000)⟩⟩, .regular ⟨.polynomial 16,[221, 233, 40, 239, 220, 26, 22],⟨areaIndex (0,2,8),true,(224317/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(224317/1000000)⟩, ⟨areaIndex (1,7,9),true,(165739/1000000)⟩, ⟨areaIndex (4,7,8),true,(12401/125000)⟩,
   ⟨areaIndex (1,5,9),true,(63997/125000)⟩, ⟨areaIndex (3,4,7),true,(124773/1000000)⟩, ⟨areaIndex (0,2,7),true,(10091/40000)⟩,
   ⟨areaIndex (0,2,9),true,(56723/500000)⟩, ⟨areaIndex (0,8,9),true,(21473/125000)⟩, ⟨areaIndex (0,1,9),true,(22997/200000)⟩,
   ⟨areaIndex (2,5,9),true,(310871/1000000)⟩, ⟨areaIndex (2,3,4),true,(310703/1000000)⟩, ⟨areaIndex (1,3,4),true,(163661/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[203, 11, 206, 229, 39, 228, 190],⟨areaIndex (4,5,7),true,(102877/500000)⟩⟩, .regular ⟨.polynomial 49,[235, 221, 202, 20, 8, 222, 48],⟨areaIndex (0,7,9),true,(167953/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 204, 236, 211, 242, 205, 195],⟨areaIndex (3,7,8),true,(52953/500000)⟩⟩, .regular ⟨.polynomial 50,[252, 207, 40, 237, 249, 51, 182],⟨areaIndex (0,2,5),true,(94997/500000)⟩⟩,
   .regular ⟨.polynomial 22,[251, 205, 22, 238, 12, 6, 198],⟨areaIndex (1,7,8),true,(50977/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 206, 225, 239, 11, 2, 200],⟨areaIndex (2,7,8),true,(13923/125000)⟩⟩,
   .regular ⟨.polynomial 25,[205, 6, 246],⟨areaIndex (2,3,8),false,(135019/250000)⟩⟩, .regular ⟨.polynomial 57,[202, 21, 216],⟨areaIndex (0,3,5),true,(110589/500000)⟩⟩,
   .regular ⟨.polynomial 26,[248, 242, 5],⟨areaIndex (0,3,7),true,(145953/500000)⟩⟩, .regular ⟨.polynomial 58,[203, 7, 215],⟨areaIndex (0,4,7),false,(61137/100000)⟩⟩,
   .regular ⟨.polynomial 33,[231, 229, 14],⟨areaIndex (2,3,4),true,(310773/1000000)⟩⟩, .regular ⟨.polynomial 34,[232, 5, 8],⟨areaIndex (2,3,8),true,(31029/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(31029/100000)⟩, ⟨areaIndex (2,3,4),true,(310773/1000000)⟩, ⟨areaIndex (0,4,7),false,(61137/100000)⟩,
   ⟨areaIndex (0,3,7),true,(145953/500000)⟩, ⟨areaIndex (0,3,5),true,(110589/500000)⟩, ⟨areaIndex (2,3,8),false,(135019/250000)⟩,
   ⟨areaIndex (2,7,8),true,(13923/125000)⟩, ⟨areaIndex (1,7,8),true,(50977/500000)⟩, ⟨areaIndex (0,2,5),true,(94997/500000)⟩,
   ⟨areaIndex (3,7,8),true,(52953/500000)⟩, ⟨areaIndex (0,7,9),true,(167953/1000000)⟩, ⟨areaIndex (4,5,7),true,(102877/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[227, 6, 216],⟨areaIndex (2,5,7),true,(37173/125000)⟩⟩, .regular ⟨.polynomial 36,[10, 46, 214],⟨areaIndex (3,8,9),true,(76461/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 220, 217],⟨areaIndex (4,5,9),true,(195877/500000)⟩⟩, .regular ⟨.polynomial 59,[17, 221, 216],⟨areaIndex (4,8,9),true,(35651/125000)⟩⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(346623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[216, 238, 8, 22, 13, 155],⟨areaIndex (2,5,7),false,(29951/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[217, 239, 9, 23, 261, 7],⟨areaIndex (3,4,7),true,(62401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[218, 240, 10, 24, 11, 241],⟨areaIndex (3,5,7),true,(303673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[219, 241, 11, 25, 259, 240],⟨areaIndex (3,7,9),true,(106939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[45, 18, 255, 261, 260, 19],⟨areaIndex (0,8,9),true,(17199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[46, 19, 256, 262, 271, 35, 42],⟨areaIndex (1,2,8),true,(1571/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[218, 2, 21, 14, 218],⟨areaIndex (0,7,9),false,(15219/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(15219/40000)⟩, ⟨areaIndex (1,2,8),true,(1571/10000)⟩, ⟨areaIndex (0,8,9),true,(17199/100000)⟩,
   ⟨areaIndex (3,7,9),true,(106939/1000000)⟩, ⟨areaIndex (3,5,7),true,(303673/1000000)⟩, ⟨areaIndex (3,4,7),true,(62401/500000)⟩,
   ⟨areaIndex (2,5,7),false,(29951/62500)⟩, ⟨areaIndex (1,2,5),true,(346623/1000000)⟩, ⟨areaIndex (4,8,9),true,(35651/125000)⟩,
   ⟨areaIndex (4,5,9),true,(195877/500000)⟩, ⟨areaIndex (3,8,9),true,(76461/250000)⟩, ⟨areaIndex (2,5,7),true,(37173/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[219, 10, 2, 264, 267, 261],⟨areaIndex (0,4,8),true,(12147/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[15, 27, 259, 0, 33, 43, 26],⟨areaIndex (1,8,9),true,(214309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[148, 28, 21, 251, 272, 264, 41],⟨areaIndex (0,5,8),true,(127501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[149, 29, 22, 252, 258, 244, 240],⟨areaIndex (2,8,9),true,(124923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,5, false⟩,[216, 12, 2, 253, 257, 211, 237],⟨areaIndex (3,5,8),true,(234399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[167, 9, 16, 250, 228, 21],⟨areaIndex (0,3,7),false,(232841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[168, 10, 17, 251, 168],⟨areaIndex (3,5,7),false,(64577/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[169, 2, 246, 19, 280, 48, 277],⟨areaIndex (0,1,8),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 236, 26, 247, 21, 244, 13],⟨areaIndex (3,4,8),true,(70717/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[213, 236, 239, 32, 45, 16, 264],⟨areaIndex (1,2,7),true,(161611/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[268, 28],⟨areaIndex (0,2,3),true,(355617/500000)⟩⟩, .regular ⟨.polynomial 0,[30, 236],⟨areaIndex (1,4,9),true,(175451/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(175451/250000)⟩, ⟨areaIndex (0,2,3),true,(355617/500000)⟩, ⟨areaIndex (1,2,7),true,(161611/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(70717/500000)⟩, ⟨areaIndex (0,1,8),true,(14281/125000)⟩, ⟨areaIndex (3,5,7),false,(64577/125000)⟩,
   ⟨areaIndex (0,3,7),false,(232841/500000)⟩, ⟨areaIndex (3,5,8),true,(234399/1000000)⟩, ⟨areaIndex (2,8,9),true,(124923/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(127501/1000000)⟩, ⟨areaIndex (1,8,9),true,(214309/1000000)⟩, ⟨areaIndex (0,4,8),true,(12147/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[4, 276, 263],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 52,[12, 271, 39],⟨areaIndex (0,4,7),true,(156839/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 272, 242],⟨areaIndex (0,5,7),true,(313501/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 17, 241],⟨areaIndex (0,5,9),true,(392491/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 268, 261],⟨areaIndex (1,2,3),true,(347611/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 266, 259],⟨areaIndex (1,2,4),true,(3431/10000)⟩⟩,
   .regular ⟨.polynomial 46,[269, 267, 9],⟨areaIndex (1,3,4),true,(163717/500000)⟩⟩, .regular ⟨.polynomial 1,[264, 262, 24],⟨areaIndex (2,3,4),true,(155401/500000)⟩⟩,
   .regular ⟨.polynomial 55,[259, 16, 246],⟨areaIndex (2,5,9),true,(310923/1000000)⟩⟩, .regular ⟨.polynomial 5,[294, 284, 8, 51, 244],⟨areaIndex (0,1,9),true,(28751/250000)⟩⟩,
   .regular ⟨.polynomial 6,[286, 44, 285, 280, 16],⟨areaIndex (0,8,9),true,(86069/500000)⟩⟩, .regular ⟨.polynomial 7,[296, 267, 12, 278, 239],⟨areaIndex (0,2,9),true,(113453/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(113453/1000000)⟩, ⟨areaIndex (0,8,9),true,(86069/500000)⟩, ⟨areaIndex (0,1,9),true,(28751/250000)⟩,
   ⟨areaIndex (2,5,9),true,(310923/1000000)⟩, ⟨areaIndex (2,3,4),true,(155401/500000)⟩, ⟨areaIndex (1,3,4),true,(163717/500000)⟩,
   ⟨areaIndex (1,2,4),true,(3431/10000)⟩, ⟨areaIndex (1,2,3),true,(347611/1000000)⟩, ⟨areaIndex (0,5,9),true,(392491/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(313501/1000000)⟩, ⟨areaIndex (0,4,7),true,(156839/500000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[13, 35, 44, 269, 186],⟨areaIndex (0,2,7),true,(126339/500000)⟩⟩, .regular ⟨.polynomial 9,[292, 270, 40, 5, 248],⟨areaIndex (3,4,7),true,(31203/250000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 259, 279, 5, 188],⟨areaIndex (1,5,9),true,(64269/125000)⟩⟩, .regular ⟨.polynomial 48,[13, 252, 285, 257, 27],⟨areaIndex (4,7,8),true,(24851/250000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 255, 1, 258, 232],⟨areaIndex (1,7,9),true,(166059/1000000)⟩⟩, .regular ⟨.polynomial 16,[275, 287, 40, 293, 274, 26, 22],⟨areaIndex (0,2,8),true,(224369/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[257, 11, 260, 283, 39, 282, 244],⟨areaIndex (4,5,7),true,(51449/250000)⟩⟩, .regular ⟨.polynomial 49,[289, 275, 256, 20, 8, 276, 48],⟨areaIndex (0,7,9),true,(168129/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 258, 290, 265, 296, 259, 249],⟨areaIndex (3,7,8),true,(105907/1000000)⟩⟩, .regular ⟨.polynomial 50,[306, 261, 40, 291, 303, 51, 236],⟨areaIndex (0,2,5),true,(191111/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[305, 259, 22, 292, 12, 6, 252],⟨areaIndex (1,7,8),true,(51/500)⟩⟩, .regular ⟨.polynomial 23,[24, 260, 279, 293, 11, 2, 254],⟨areaIndex (2,7,8),true,(11139/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(11139/100000)⟩, ⟨areaIndex (1,7,8),true,(51/500)⟩, ⟨areaIndex (0,2,5),true,(191111/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(105907/1000000)⟩, ⟨areaIndex (0,7,9),true,(168129/1000000)⟩, ⟨areaIndex (4,5,7),true,(51449/250000)⟩,
   ⟨areaIndex (0,2,8),true,(224369/1000000)⟩, ⟨areaIndex (1,7,9),true,(166059/1000000)⟩, ⟨areaIndex (4,7,8),true,(24851/250000)⟩,
   ⟨areaIndex (1,5,9),true,(64269/125000)⟩, ⟨areaIndex (3,4,7),true,(31203/250000)⟩, ⟨areaIndex (0,2,7),true,(126339/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[259, 6, 300],⟨areaIndex (2,3,8),false,(67503/125000)⟩⟩, .regular ⟨.polynomial 57,[256, 21, 270],⟨areaIndex (0,3,5),true,(221661/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[302, 296, 5],⟨areaIndex (0,3,7),true,(291907/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 258, 42],⟨areaIndex (0,7,9),false,(190237/500000)⟩⟩,
   .regular ⟨.polynomial 58,[258, 8, 270],⟨areaIndex (0,4,7),false,(305597/500000)⟩⟩, .regular ⟨.polynomial 33,[286, 284, 15],⟨areaIndex (2,3,4),true,(77703/250000)⟩⟩,
   .regular ⟨.polynomial 34,[287, 6, 9],⟨areaIndex (2,3,8),true,(310297/1000000)⟩⟩, .regular ⟨.polynomial 35,[282, 7, 271],⟨areaIndex (2,5,7),true,(29739/100000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 47, 269],⟨areaIndex (3,8,9),true,(152923/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 275, 272],⟨areaIndex (4,5,9),true,(97949/250000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 276, 271],⟨areaIndex (4,8,9),true,(71351/250000)⟩⟩, .regular ⟨.polynomial 40,[30],⟨areaIndex (1,2,5),true,(347611/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(347611/1000000)⟩, ⟨areaIndex (4,8,9),true,(71351/250000)⟩, ⟨areaIndex (4,5,9),true,(97949/250000)⟩,
   ⟨areaIndex (3,8,9),true,(152923/500000)⟩, ⟨areaIndex (2,5,7),true,(29739/100000)⟩, ⟨areaIndex (2,3,8),true,(310297/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(77703/250000)⟩, ⟨areaIndex (0,4,7),false,(305597/500000)⟩, ⟨areaIndex (0,7,9),false,(190237/500000)⟩,
   ⟨areaIndex (0,3,7),true,(291907/1000000)⟩, ⟨areaIndex (0,3,5),true,(221661/1000000)⟩, ⟨areaIndex (2,3,8),false,(67503/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[271, 293, 9, 23, 14, 210],⟨areaIndex (2,5,7),false,(239547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[272, 294, 10, 24, 316, 7],⟨areaIndex (3,4,7),true,(7801/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[273, 295, 11, 25, 12, 296],⟨areaIndex (3,5,7),true,(151863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[45, 18, 309, 315, 314, 19],⟨areaIndex (0,8,9),true,(172173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[46, 19, 310, 316, 325, 35, 42],⟨areaIndex (1,2,8),true,(157549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[272, 8, 1, 317, 320, 314],⟨areaIndex (0,4,8),true,(15189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[273, 9, 2, 318, 273],⟨areaIndex (0,8,9),false,(190237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[14, 27, 313, 1, 33, 43, 26],⟨areaIndex (1,8,9),true,(107221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[202, 28, 21, 305, 326, 318, 41],⟨areaIndex (0,5,8),true,(127521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[203, 29, 22, 306, 312, 298, 294],⟨areaIndex (2,8,9),true,(124937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,5, false⟩,[270, 11, 2, 307, 311, 265, 291],⟨areaIndex (3,5,8),true,(1877/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[221, 8, 15, 304, 282, 21],⟨areaIndex (0,3,7),false,(465627/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(465627/1000000)⟩, ⟨areaIndex (3,5,8),true,(1877/8000)⟩, ⟨areaIndex (2,8,9),true,(124937/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(127521/1000000)⟩, ⟨areaIndex (1,8,9),true,(107221/500000)⟩, ⟨areaIndex (0,8,9),false,(190237/500000)⟩,
   ⟨areaIndex (0,4,8),true,(15189/125000)⟩, ⟨areaIndex (1,2,8),true,(157549/1000000)⟩, ⟨areaIndex (0,8,9),true,(172173/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(151863/500000)⟩, ⟨areaIndex (3,4,7),true,(7801/62500)⟩, ⟨areaIndex (2,5,7),false,(239547/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[222, 9, 16, 305, 222],⟨areaIndex (3,5,7),false,(51661/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[223, 2, 300, 18, 334, 48, 331],⟨areaIndex (0,1,8),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 290, 26, 301, 20, 298, 12],⟨areaIndex (3,4,8),true,(8841/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[267, 290, 293, 32, 45, 15, 318],⟨areaIndex (1,2,7),true,(80963/500000)⟩⟩,
   .regular ⟨.polynomial 42,[322, 28],⟨areaIndex (0,2,3),true,(17781/25000)⟩⟩, .regular ⟨.polynomial 0,[30, 290],⟨areaIndex (1,4,9),true,(14037/20000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 330, 317],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩, .regular ⟨.polynomial 52,[13, 325, 39],⟨areaIndex (0,4,7),true,(78479/250000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 326, 296],⟨areaIndex (0,5,7),true,(313521/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 17, 295],⟨areaIndex (0,5,9),true,(196347/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 322, 315],⟨areaIndex (1,2,3),true,(173963/500000)⟩⟩, .regular ⟨.polynomial 54,[18, 320, 313],⟨areaIndex (1,2,4),true,(343549/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(343549/1000000)⟩, ⟨areaIndex (1,2,3),true,(173963/500000)⟩, ⟨areaIndex (0,5,9),true,(196347/500000)⟩,
   ⟨areaIndex (0,5,7),true,(313521/1000000)⟩, ⟨areaIndex (0,4,7),true,(78479/250000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩,
   ⟨areaIndex (1,4,9),true,(14037/20000)⟩, ⟨areaIndex (0,2,3),true,(17781/25000)⟩, ⟨areaIndex (1,2,7),true,(80963/500000)⟩,
   ⟨areaIndex (3,4,8),true,(8841/62500)⟩, ⟨areaIndex (0,1,8),true,(457/4000)⟩, ⟨areaIndex (3,5,7),false,(51661/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[323, 321, 9],⟨areaIndex (1,3,4),true,(10233/31250)⟩⟩, .regular ⟨.polynomial 1,[318, 316, 23],⟨areaIndex (2,3,4),true,(9713/31250)⟩⟩,
   .regular ⟨.polynomial 55,[313, 16, 300],⟨areaIndex (2,5,9),true,(310937/1000000)⟩⟩, .regular ⟨.polynomial 5,[348, 338, 8, 51, 298],⟨areaIndex (0,1,9),true,(115007/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[340, 44, 339, 334, 16],⟨areaIndex (0,8,9),true,(172193/1000000)⟩⟩, .regular ⟨.polynomial 7,[350, 321, 12, 332, 293],⟨areaIndex (0,2,9),true,(56727/500000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 34, 44, 323, 240],⟨areaIndex (0,2,7),true,(252799/1000000)⟩⟩, .regular ⟨.polynomial 9,[346, 324, 40, 5, 302],⟨areaIndex (3,4,7),true,(124817/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[32, 313, 333, 5, 242],⟨areaIndex (1,5,9),true,(128707/250000)⟩⟩, .regular ⟨.polynomial 48,[13, 306, 339, 311, 41],⟨areaIndex (4,7,8),true,(99463/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 309, 1, 312, 286],⟨areaIndex (1,7,9),true,(166157/1000000)⟩⟩, .regular ⟨.polynomial 16,[329, 341, 39, 347, 328, 26, 22],⟨areaIndex (0,2,8),true,(28047/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(28047/125000)⟩, ⟨areaIndex (1,7,9),true,(166157/1000000)⟩, ⟨areaIndex (4,7,8),true,(99463/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(128707/250000)⟩, ⟨areaIndex (3,4,7),true,(124817/1000000)⟩, ⟨areaIndex (0,2,7),true,(252799/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(56727/500000)⟩, ⟨areaIndex (0,8,9),true,(172193/1000000)⟩, ⟨areaIndex (0,1,9),true,(115007/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(310937/1000000)⟩, ⟨areaIndex (2,3,4),true,(9713/31250)⟩, ⟨areaIndex (1,3,4),true,(10233/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[311, 11, 314, 337, 38, 336, 298],⟨areaIndex (4,5,7),true,(41161/200000)⟩⟩, .regular ⟨.polynomial 49,[343, 329, 310, 20, 8, 330, 48],⟨areaIndex (0,7,9),true,(33631/200000)⟩⟩,
   .regular ⟨.polynomial 50,[359, 314, 38, 344, 356, 50, 289],⟨areaIndex (0,2,5),true,(5983/31250)⟩⟩, .regular ⟨.polynomial 22,[358, 312, 21, 345, 11, 5, 305],⟨areaIndex (1,7,8),true,(102013/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 313, 332, 346, 10, 55, 307],⟨areaIndex (2,7,8),true,(111391/1000000)⟩⟩, .regular ⟨.polynomial 25,[312, 5, 353],⟨areaIndex (2,3,8),false,(540017/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[309, 20, 323],⟨areaIndex (0,3,5),true,(27733/125000)⟩⟩, .regular ⟨.polynomial 58,[309, 5, 321],⟨areaIndex (0,4,7),false,(19099/31250)⟩⟩,
   .regular ⟨.polynomial 33,[337, 335, 12],⟨areaIndex (2,3,4),true,(310817/1000000)⟩⟩, .regular ⟨.polynomial 34,[338, 4, 60],⟨areaIndex (2,3,8),true,(155149/500000)⟩⟩,
   .regular ⟨.polynomial 35,[333, 5, 322],⟨areaIndex (2,5,7),true,(297391/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 325, 322],⟨areaIndex (4,5,9),true,(78361/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(78361/200000)⟩, ⟨areaIndex (2,5,7),true,(297391/1000000)⟩, ⟨areaIndex (2,3,8),true,(155149/500000)⟩,
   ⟨areaIndex (2,3,4),true,(310817/1000000)⟩, ⟨areaIndex (0,4,7),false,(19099/31250)⟩, ⟨areaIndex (0,3,5),true,(27733/125000)⟩,
   ⟨areaIndex (2,3,8),false,(540017/1000000)⟩, ⟨areaIndex (2,7,8),true,(111391/1000000)⟩, ⟨areaIndex (1,7,8),true,(102013/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(5983/31250)⟩, ⟨areaIndex (0,7,9),true,(33631/200000)⟩, ⟨areaIndex (4,5,7),true,(41161/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 59,[14, 326, 321],⟨areaIndex (4,8,9),true,(285463/1000000)⟩⟩, .regular ⟨.polynomial 40,[26],⟨areaIndex (1,2,5),true,(173963/500000)⟩⟩,
   .regular ⟨.polynomial 60,[5],⟨areaIndex (2,4,5),false,(689183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[322, 344, 60, 20, 12, 261],⟨areaIndex (2,5,7),false,(29941/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[323, 345, 61, 21, 9, 346],⟨areaIndex (3,5,7),true,(75937/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[41, 68, 359, 365, 364, 15],⟨areaIndex (0,8,9),true,(86099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[42, 69, 360, 366, 375, 31, 38],⟨areaIndex (1,2,8),true,(157683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,9, true⟩,[322, 106, 17, 64, 325, 313],⟨areaIndex (2,7,9),false,(14887/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[323, 59, 2, 368, 371, 365],⟨areaIndex (0,4,8),true,(121517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[13, 23, 363, 0, 29, 39, 22],⟨areaIndex (1,8,9),true,(8579/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[252, 24, 18, 355, 376, 368, 37],⟨areaIndex (0,5,8),true,(31881/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,5, false⟩,[319, 10, 1, 356, 360, 314, 340],⟨areaIndex (3,5,8),true,(234693/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(234693/1000000)⟩, ⟨areaIndex (0,5,8),true,(31881/250000)⟩, ⟨areaIndex (1,8,9),true,(8579/40000)⟩,
   ⟨areaIndex (0,4,8),true,(121517/1000000)⟩, ⟨areaIndex (2,7,9),false,(14887/62500)⟩, ⟨areaIndex (1,2,8),true,(157683/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(86099/500000)⟩, ⟨areaIndex (3,5,7),true,(75937/250000)⟩, ⟨areaIndex (2,5,7),false,(29941/62500)⟩,
   ⟨areaIndex (2,4,5),false,(689183/1000000)⟩, ⟨areaIndex (1,2,5),true,(173963/500000)⟩, ⟨areaIndex (4,8,9),true,(285463/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[270, 7, 13, 353, 43, 21],⟨areaIndex (0,2,7),true,(50567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[271, 8, 14, 354, 332, 18],⟨areaIndex (0,3,7),false,(93121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[272, 9, 15, 355, 272],⟨areaIndex (3,5,7),false,(516609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[273, 10, 16, 356, 12, 318],⟨areaIndex (4,5,7),false,(112769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[274, 4, 351, 18, 274],⟨areaIndex (3,5,8),false,(251851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 341, 24, 352, 20, 349, 33],⟨areaIndex (3,4,8),true,(141461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[318, 341, 344, 29, 42, 16, 369],⟨areaIndex (1,2,7),true,(162031/1000000)⟩⟩, .regular ⟨.polynomial 42,[373, 26],⟨areaIndex (0,2,3),true,(711241/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[28, 341],⟨areaIndex (1,4,9),true,(701863/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 375, 35],⟨areaIndex (0,4,7),true,(15699/50000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 16, 344],⟨areaIndex (0,5,9),true,(196361/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 371, 364],⟨areaIndex (1,2,3),true,(348031/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(348031/1000000)⟩, ⟨areaIndex (0,5,9),true,(196361/500000)⟩, ⟨areaIndex (0,4,7),true,(15699/50000)⟩,
   ⟨areaIndex (1,4,9),true,(701863/1000000)⟩, ⟨areaIndex (0,2,3),true,(711241/1000000)⟩, ⟨areaIndex (1,2,7),true,(162031/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(141461/1000000)⟩, ⟨areaIndex (3,5,8),false,(251851/500000)⟩, ⟨areaIndex (4,5,7),false,(112769/250000)⟩,
   ⟨areaIndex (3,5,7),false,(516609/1000000)⟩, ⟨areaIndex (0,3,7),false,(93121/200000)⟩, ⟨areaIndex (0,2,7),true,(50567/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[17, 369, 362],⟨areaIndex (1,2,4),true,(343683/1000000)⟩⟩, .regular ⟨.polynomial 46,[372, 370, 7],⟨areaIndex (1,3,4),true,(327461/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[386, 36, 385, 380, 12],⟨areaIndex (0,8,9),true,(86103/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 348, 381, 353, 83],⟨areaIndex (4,7,8),true,(49739/500000)⟩⟩,
   .regular ⟨.polynomial 16,[370, 382, 29, 388, 369, 17, 13],⟨areaIndex (0,2,8),true,(224377/1000000)⟩⟩, .regular ⟨.polynomial 17,[352, 3, 355, 378, 29, 377, 339],⟨areaIndex (4,5,7),true,(205807/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[384, 370, 351, 10, 3, 371, 36],⟨areaIndex (0,7,9),true,(1051/6250)⟩⟩, .regular ⟨.polynomial 50,[400, 355, 29, 385, 397, 38, 330],⟨areaIndex (0,2,5),true,(38313/200000)⟩⟩,
   .regular ⟨.polynomial 22,[399, 353, 11, 386, 52, 4, 346],⟨areaIndex (1,7,8),true,(1594/15625)⟩⟩, .regular ⟨.polynomial 25,[352, 4, 393],⟨areaIndex (2,3,8),false,(33751/62500)⟩⟩,
   .regular ⟨.polynomial 57,[349, 11, 363],⟨areaIndex (0,3,5),true,(55473/250000)⟩⟩, .regular ⟨.polynomial 37,[5, 361, 358],⟨areaIndex (4,5,9),true,(391807/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(391807/1000000)⟩, ⟨areaIndex (0,3,5),true,(55473/250000)⟩, ⟨areaIndex (2,3,8),false,(33751/62500)⟩,
   ⟨areaIndex (1,7,8),true,(1594/15625)⟩, ⟨areaIndex (0,2,5),true,(38313/200000)⟩, ⟨areaIndex (0,7,9),true,(1051/6250)⟩,
   ⟨areaIndex (4,5,7),true,(205807/1000000)⟩, ⟨areaIndex (0,2,8),true,(224377/1000000)⟩, ⟨areaIndex (4,7,8),true,(49739/500000)⟩,
   ⟨areaIndex (0,8,9),true,(86103/500000)⟩, ⟨areaIndex (1,3,4),true,(327461/1000000)⟩, ⟨areaIndex (1,2,4),true,(343683/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 61,[0],⟨areaIndex (3,4,9),false,(480513/1000000)⟩⟩, .regular ⟨.polynomial 40,[13],⟨areaIndex (1,2,5),true,(348031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[357, 379, 95, 25, 3, 380],⟨areaIndex (3,5,7),true,(303751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[358, 380, 96, 26, 28, 374, 22],⟨areaIndex (5,7,8),false,(116041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[26, 103, 394, 400, 399, 9],⟨areaIndex (0,8,9),true,(172207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[356, 92, 0, 401, 404, 398],⟨areaIndex (0,4,8),true,(121519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[300, 3, 43, 383, 22, 10],⟨areaIndex (0,2,7),true,(126423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[301, 4, 44, 384, 362, 8],⟨areaIndex (0,3,7),false,(232801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[344, 367, 370, 14, 19, 6, 395],⟨areaIndex (1,2,7),true,(162063/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 366],⟨areaIndex (1,4,9),true,(350933/500000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 4, 384],⟨areaIndex (0,2,4),true,(27431/62500)⟩⟩, .regular ⟨.polynomial 52,[5, 401, 19],⟨areaIndex (0,4,7),true,(313997/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(313997/1000000)⟩, ⟨areaIndex (0,2,4),true,(27431/62500)⟩, ⟨areaIndex (1,4,9),true,(350933/500000)⟩,
   ⟨areaIndex (1,2,7),true,(162063/1000000)⟩, ⟨areaIndex (0,3,7),false,(232801/500000)⟩, ⟨areaIndex (0,2,7),true,(126423/500000)⟩,
   ⟨areaIndex (0,4,8),true,(121519/1000000)⟩, ⟨areaIndex (0,8,9),true,(172207/1000000)⟩, ⟨areaIndex (5,7,8),false,(116041/500000)⟩,
   ⟨areaIndex (3,5,7),true,(303751/1000000)⟩, ⟨areaIndex (1,2,5),true,(348031/1000000)⟩, ⟨areaIndex (3,4,9),false,(480513/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 53,[37, 7, 370],⟨areaIndex (0,5,9),true,(392731/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 397, 390],⟨areaIndex (1,2,3),true,(348063/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[410, 19, 409, 404, 6],⟨areaIndex (0,8,9),true,(172209/1000000)⟩⟩, .regular ⟨.polynomial 48,[3, 372, 405, 377, 107],⟨areaIndex (4,7,8),true,(99483/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[406, 392, 373, 32, 1, 393, 18],⟨areaIndex (0,7,9),true,(168161/1000000)⟩⟩, .regular ⟨.polynomial 50,[422, 377, 15, 407, 419, 60, 352],⟨areaIndex (0,2,5),true,(95801/500000)⟩⟩,
   .regular ⟨.polynomial 22,[421, 375, 8, 408, 74, 2, 368],⟨areaIndex (1,7,8),true,(102017/1000000)⟩⟩, .regular ⟨.polynomial 63,[414, 369, 18],⟨areaIndex (0,3,4),false,(164709/250000)⟩⟩,
   .regular ⟨.polynomial 57,[371, 7, 385],⟨areaIndex (0,3,5),true,(221901/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 411, 5],⟨areaIndex (0,4,7),true,(157001/500000)⟩⟩,
   .regular ⟨.polynomial 58,[372, 5, 384],⟨areaIndex (0,4,7),false,(305581/500000)⟩⟩, .regular ⟨.polynomial 30,[48, 8, 381],⟨areaIndex (0,5,9),true,(392733/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(392733/1000000)⟩, ⟨areaIndex (0,4,7),false,(305581/500000)⟩, ⟨areaIndex (0,4,7),true,(157001/500000)⟩,
   ⟨areaIndex (0,3,5),true,(221901/1000000)⟩, ⟨areaIndex (0,3,4),false,(164709/250000)⟩, ⟨areaIndex (1,7,8),true,(102017/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(95801/500000)⟩, ⟨areaIndex (0,7,9),true,(168161/1000000)⟩, ⟨areaIndex (4,7,8),true,(99483/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(172209/1000000)⟩, ⟨areaIndex (1,2,3),true,(348063/1000000)⟩, ⟨areaIndex (0,5,9),true,(392731/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[10],⟨areaIndex (1,2,5),true,(348063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[380, 402, 118, 18, 4, 403],⟨areaIndex (3,5,7),true,(37969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[377, 113, 11, 422, 425, 419],⟨areaIndex (0,4,8),true,(1519/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[378, 114, 12, 423, 377, 393],⟨areaIndex (4,8,9),false,(33649/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[378, 390, 11, 6, 17, 369],⟨areaIndex (2,4,7),false,(308693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[307, 13, 10, 410, 416, 402, 398],⟨areaIndex (2,8,9),true,(124943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[324, 4, 67, 407, 46, 12],⟨areaIndex (0,2,7),true,(5057/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[325, 5, 68, 408, 386, 10],⟨areaIndex (0,3,7),false,(465601/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 389],⟨areaIndex (1,4,9),true,(701867/1000000)⟩⟩, .regular ⟨.polynomial 64,[1, 423, 132],⟨areaIndex (0,3,8),false,(133347/500000)⟩⟩,
   .regular ⟨.polynomial 64,[2, 430, 424],⟨areaIndex (3,7,8),false,(279601/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 425, 19],⟨areaIndex (0,4,7),true,(314003/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(314003/1000000)⟩, ⟨areaIndex (3,7,8),false,(279601/1000000)⟩, ⟨areaIndex (0,3,8),false,(133347/500000)⟩,
   ⟨areaIndex (1,4,9),true,(701867/1000000)⟩, ⟨areaIndex (0,3,7),false,(465601/1000000)⟩, ⟨areaIndex (0,2,7),true,(5057/20000)⟩,
   ⟨areaIndex (2,8,9),true,(124943/1000000)⟩, ⟨areaIndex (2,4,7),false,(308693/1000000)⟩, ⟨areaIndex (4,8,9),false,(33649/62500)⟩,
   ⟨areaIndex (0,4,8),true,(1519/12500)⟩, ⟨areaIndex (3,5,7),true,(37969/125000)⟩, ⟨areaIndex (1,2,5),true,(348063/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 55,[407, 6, 394],⟨areaIndex (2,5,9),true,(310943/1000000)⟩⟩, .regular ⟨.polynomial 56,[12, 402, 422, 0, 331],⟨areaIndex (1,5,9),true,(515137/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 395, 428, 400, 130],⟨areaIndex (4,7,8),true,(24871/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 398, 1, 401, 375],⟨areaIndex (1,7,9),true,(83101/500000)⟩⟩,
   .regular ⟨.polynomial 50,[445, 400, 15, 430, 442, 83, 375],⟨areaIndex (0,2,5),true,(191613/1000000)⟩⟩, .regular ⟨.polynomial 57,[392, 17, 406],⟨areaIndex (0,3,5),true,(221903/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 404, 399],⟨areaIndex (4,8,9),true,(71371/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[398, 420, 136, 12, 2, 337],⟨areaIndex (2,5,7),false,(479039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[399, 421, 137, 13, 2, 422],⟨areaIndex (3,5,7),true,(303753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[22, 6, 435, 18, 101, 12, 5],⟨areaIndex (1,8,9),true,(26811/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, true⟩,[390, 3, 0, 427, 393, 387],⟨areaIndex (2,8,9),false,(337063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,5, false⟩,[391, 4, 1, 428, 432, 386, 412],⟨areaIndex (3,5,8),true,(234717/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(234717/1000000)⟩, ⟨areaIndex (2,8,9),false,(337063/1000000)⟩, ⟨areaIndex (1,8,9),true,(26811/125000)⟩,
   ⟨areaIndex (3,5,7),true,(303753/1000000)⟩, ⟨areaIndex (2,5,7),false,(479039/1000000)⟩, ⟨areaIndex (4,8,9),true,(71371/250000)⟩,
   ⟨areaIndex (0,3,5),true,(221903/1000000)⟩, ⟨areaIndex (0,2,5),true,(191613/1000000)⟩, ⟨areaIndex (1,7,9),true,(83101/500000)⟩,
   ⟨areaIndex (4,7,8),true,(24871/250000)⟩, ⟨areaIndex (1,5,9),true,(515137/1000000)⟩, ⟨areaIndex (2,5,9),true,(310943/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[4, 408, 91, 419, 19, 68],⟨areaIndex (4,7,8),false,(335863/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(335863/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(33003705349/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(711241/1000000)⟩, ⟨areaIndex (0,2,3),false,(171478481333/200000000000)⟩, ⟨areaIndex (0,2,8),true,(224377/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(175142573099/1000000000000)⟩, ⟨areaIndex (0,3,4),false,(164709/250000)⟩, ⟨areaIndex (0,3,5),true,(221903/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(218081/250000)⟩, ⟨areaIndex (0,3,7),true,(291907/1000000)⟩, ⟨areaIndex (0,3,7),false,(465601/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),false,(133347/500000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(19483/25000)⟩, ⟨areaIndex (0,4,7),false,(305581/500000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(109040347209/125000000000)⟩, ⟨areaIndex (0,5,8),true,(31881/250000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(168161/1000000)⟩, ⟨areaIndex (0,7,9),false,(190237/500000)⟩, ⟨areaIndex (0,8,9),true,(172209/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(190237/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(148507/250000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(701867/1000000)⟩, ⟨areaIndex (2,3,5),true,(82149/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(155149/500000)⟩,
   ⟨areaIndex (2,3,8),false,(33751/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(297391/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(14887/62500)⟩, ⟨areaIndex (2,8,9),true,(124943/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(337063/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(17851/100000)⟩,
   ⟨areaIndex (3,4,9),true,(16780511277/100000000000)⟩, ⟨areaIndex (3,4,9),false,(480513/1000000)⟩, ⟨areaIndex (3,5,7),true,(303753/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(516609/1000000)⟩, ⟨areaIndex (3,5,8),true,(234717/1000000)⟩, ⟨areaIndex (3,5,8),false,(251851/500000)⟩,
   ⟨areaIndex (3,5,9),true,(60849/100000)⟩, ⟨areaIndex (3,5,9),false,(19483/25000)⟩, ⟨areaIndex (3,7,8),true,(105907/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(279601/1000000)⟩, ⟨areaIndex (3,8,9),true,(152923/500000)⟩, ⟨areaIndex (4,7,8),true,(24871/250000)⟩,
   ⟨areaIndex (4,7,8),false,(335863/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(71371/250000)⟩,
   ⟨areaIndex (4,8,9),false,(33649/62500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(116041/500000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpmStage2
