module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((937383/4000000),(697543/2000000)), ((26521/250000),(16637/62500)), ((1388479/2000000),(881577/1000000)), ((10314/15625),(907/1000)), ((26521/250000),(16637/62500)), ((160893/200000),(498283/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((477323/1000000),(363973/500000)), ((5323/25000),(32933/62500)), ((268983/500000),(352143/500000)), ((568251/1000000),(425517/500000)), ((837201/1000000),(1)), ((1499/12500),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(607627596303/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(2023805126451/4000000000000)⟩, ⟨areaIndex (2,4,8),false,(510586827787/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(934385744943/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(1678435077/2000000000)⟩, ⟨areaIndex (1,4,8),false,(299101/500000)⟩,
   ⟨areaIndex (1,3,4),false,(223479/250000)⟩, ⟨areaIndex (1,2,8),false,(329985454881/500000000000)⟩, ⟨areaIndex (1,2,5),false,(386414978519/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(775493/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(3048881/4000000)⟩,
   ⟨areaIndex (0,4,9),false,(199028367311/250000000000)⟩, ⟨areaIndex (0,4,8),false,(1007635129149/2000000000000)⟩, ⟨areaIndex (0,3,4),false,(720488960479/1000000000000)⟩,
   ⟨areaIndex (0,2,8),false,(2834818433019/4000000000000)⟩, ⟨areaIndex (0,2,5),false,(2687823365337/4000000000000)⟩, ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(639451/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(329273068771/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(47877195447/62500000000)⟩, ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (1,2,3),true,(882976383/3125000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(105369002503/400000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(911387/2000000)⟩,
   ⟨areaIndex (0,3,4),true,(62829067391/125000000000)⟩, ⟨areaIndex (0,2,8),true,(1359994188437/4000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(1956430496127/4000000000000)⟩, ⟨areaIndex (0,1,9),true,(662941108007/4000000000000)⟩, ⟨areaIndex (0,1,8),true,(322984100571/2000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(424621012733/4000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(26521/250000)⟩,
   ⟨areaIndex (0,1,3),true,(279511039521/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(160497779877/1600000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (607627596303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (2023805126451/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (510586827787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934385744943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1678435077/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (299101/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (223479/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (329985454881/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (386414978519/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (775493/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (3048881/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (199028367311/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (1007635129149/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (720488960479/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2834818433019/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (2687823365337/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1681785812689/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (639451/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (329273068771/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (47877195447/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (45863/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (171219/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (882976383/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (105369002503/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (911387/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (62829067391/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1359994188437/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1956430496127/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (662941108007/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (322984100571/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (424621012733/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (279511039521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (160497779877/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,2,4,6,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,6,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 3 4 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 3 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 1 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 6 7 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,4,6,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,7) 6

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 5 0 2 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .six 2 7 1 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 43, 54, 48, 5],⟨areaIndex (1,2,6),true,(109921/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 44, 50, 49, 6],⟨areaIndex (1,3,6),true,(6427/50000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 34, 66, 40, 4],⟨areaIndex (0,2,7),true,(18877/125000)⟩⟩, .regular ⟨.polynomial 3,[58, 35, 57, 41, 5],⟨areaIndex (1,2,7),true,(8049/62500)⟩⟩,
   .regular ⟨.polynomial 4,[45, 36, 44, 42, 6],⟨areaIndex (2,3,7),true,(78197/500000)⟩⟩, .regular ⟨.polynomial 5,[77, 35, 68, 55, 11],⟨areaIndex (0,3,7),true,(13953/100000)⟩⟩,
   .regular ⟨.polynomial 6,[78, 35, 67, 58, 20],⟨areaIndex (1,3,8),true,(65399/500000)⟩⟩, .regular ⟨.polynomial 7,[78, 38, 67, 59, 21],⟨areaIndex (1,4,5),true,(27103/250000)⟩⟩,
   .regular ⟨.polynomial 8,[74, 39, 68, 49, 22],⟨areaIndex (2,4,5),true,(76357/500000)⟩⟩, .regular ⟨.polynomial 9,[75, 38, 72, 46, 13],⟨areaIndex (0,4,8),true,(221303/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 31, 57, 32, 15],⟨areaIndex (4,5,9),true,(124747/1000000)⟩⟩, .regular ⟨.polynomial 11,[78, 30, 68, 56, 22],⟨areaIndex (1,7,9),true,(52449/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(52449/500000)⟩, ⟨areaIndex (4,5,9),true,(124747/1000000)⟩, ⟨areaIndex (0,4,8),true,(221303/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(76357/500000)⟩, ⟨areaIndex (1,4,5),true,(27103/250000)⟩, ⟨areaIndex (1,3,8),true,(65399/500000)⟩,
   ⟨areaIndex (0,3,7),true,(13953/100000)⟩, ⟨areaIndex (2,3,7),true,(78197/500000)⟩, ⟨areaIndex (1,2,7),true,(8049/62500)⟩,
   ⟨areaIndex (0,2,7),true,(18877/125000)⟩, ⟨areaIndex (1,3,6),true,(6427/50000)⟩, ⟨areaIndex (1,2,6),true,(109921/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 5, 44, 84, 76, 62, 22],⟨areaIndex (0,7,8),true,(111479/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 6, 35, 69, 50, 64, 19],⟨areaIndex (2,5,8),true,(72707/250000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 7, 46, 66, 51, 64, 24],⟨areaIndex (4,7,8),true,(153249/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 8, 47, 66, 1, 65, 25],⟨areaIndex (5,7,8),true,(159153/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 55, 35, 57, 5, 11, 19],⟨areaIndex (4,7,9),true,(9921/100000)⟩⟩, .regular ⟨.polynomial 17,[48, 13, 9, 12, 68, 55, 23],⟨areaIndex (2,5,7),true,(112061/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 46, 55, 69, 72, 49, 21],⟨areaIndex (1,4,8),true,(9347/31250)⟩⟩, .regular ⟨.polynomial 19,[60, 39, 50, 53, 10, 45, 22],⟨areaIndex (4,6,7),true,(9353/100000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 7, 52],⟨areaIndex (0,2,8),true,(71099/200000)⟩⟩, .regular ⟨.polynomial 21,[17, 63, 53],⟨areaIndex (1,2,8),true,(9837/31250)⟩⟩,
   .regular ⟨.polynomial 22,[70, 66, 2],⟨areaIndex (1,4,7),true,(27953/100000)⟩⟩, .regular ⟨.polynomial 23,[64, 62, 24],⟨areaIndex (3,4,9),true,(35131/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(35131/125000)⟩, ⟨areaIndex (1,4,7),true,(27953/100000)⟩, ⟨areaIndex (1,2,8),true,(9837/31250)⟩,
   ⟨areaIndex (0,2,8),true,(71099/200000)⟩, ⟨areaIndex (4,6,7),true,(9353/100000)⟩, ⟨areaIndex (1,4,8),true,(9347/31250)⟩,
   ⟨areaIndex (2,5,7),true,(112061/1000000)⟩, ⟨areaIndex (4,7,9),true,(9921/100000)⟩, ⟨areaIndex (5,7,8),true,(159153/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(153249/1000000)⟩, ⟨areaIndex (2,5,8),true,(72707/250000)⟩, ⟨areaIndex (0,7,8),true,(111479/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[62, 56, 9],⟨areaIndex (2,4,8),true,(339249/1000000)⟩⟩, .regular ⟨.polynomial 25,[54, 50, 10],⟨areaIndex (3,4,7),true,(339249/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[44, 22, 21, 24, 87, 18, 58],⟨areaIndex (4,5,7),true,(25727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[44, 64, 86, 93, 87, 66, 0],⟨areaIndex (4,6,7),true,(58979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[43, 58, 19, 90, 98, 79, 6],⟨areaIndex (1,7,8),true,(4751/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[42, 13, 87, 89, 103, 85, 83],⟨areaIndex (1,2,7),true,(2661/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[41, 26, 81, 0, 99, 10, 92],⟨areaIndex (0,7,8),true,(14361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[40, 68, 78, 31, 84, 73, 63],⟨areaIndex (3,4,6),true,(48487/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[41, 69, 79, 32, 14, 8, 55],⟨areaIndex (4,6,8),true,(73717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[41, 66, 4, 3, 26, 25, 56],⟨areaIndex (4,5,7),true,(52959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[41, 2, 83, 33, 105, 97, 95],⟨areaIndex (0,5,6),true,(130733/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(130733/1000000)⟩, ⟨areaIndex (4,5,7),true,(52959/500000)⟩, ⟨areaIndex (4,6,8),true,(73717/500000)⟩,
   ⟨areaIndex (3,4,6),true,(48487/200000)⟩, ⟨areaIndex (0,7,8),true,(14361/100000)⟩, ⟨areaIndex (1,2,7),true,(2661/20000)⟩,
   ⟨areaIndex (1,7,8),true,(4751/40000)⟩, ⟨areaIndex (4,6,7),true,(58979/500000)⟩, ⟨areaIndex (4,5,7),true,(25727/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(339249/1000000)⟩, ⟨areaIndex (2,4,8),true,(339249/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 6,1,3, false⟩,[41, 2, 79, 84, 88, 29],⟨areaIndex (1,3,6),true,(8401/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[42, 3, 80, 85, 44, 39],⟨areaIndex (2,6,8),false,(8346/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[42, 12, 76, 33, 111, 110, 109],⟨areaIndex (0,1,7),true,(24249/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[43, 68, 14, 79, 112, 111, 110],⟨areaIndex (0,1,8),true,(43471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[44, 69, 15, 80, 50, 49],⟨areaIndex (1,2,8),false,(164153/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[43, 26, 73, 79, 107, 20],⟨areaIndex (0,2,7),true,(76919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[44, 27, 74, 80, 97, 20],⟨areaIndex (1,2,7),true,(135301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,4, false⟩,[45, 28, 75, 81, 52, 48],⟨areaIndex (1,4,7),false,(12039/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[44, 28, 76, 26, 83, 71, 68],⟨areaIndex (3,7,9),true,(127701/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 13, 77],⟨areaIndex (0,2,8),true,(24403/62500)⟩⟩,
   .regular ⟨.polynomial 28,[3, 16, 78],⟨areaIndex (1,2,8),true,(86769/250000)⟩⟩, .regular ⟨.polynomial 29,[95, 91, 18],⟨areaIndex (1,4,7),true,(151979/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(151979/500000)⟩, ⟨areaIndex (1,2,8),true,(86769/250000)⟩, ⟨areaIndex (0,2,8),true,(24403/62500)⟩,
   ⟨areaIndex (3,7,9),true,(127701/1000000)⟩, ⟨areaIndex (1,4,7),false,(12039/20000)⟩, ⟨areaIndex (1,2,7),true,(135301/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(76919/500000)⟩, ⟨areaIndex (1,2,8),false,(164153/250000)⟩, ⟨areaIndex (0,1,8),true,(43471/250000)⟩,
   ⟨areaIndex (0,1,7),true,(24249/200000)⟩, ⟨areaIndex (2,6,8),false,(8346/15625)⟩, ⟨areaIndex (1,3,6),true,(8401/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[103, 91, 1, 96, 53],⟨areaIndex (1,2,6),true,(24101/200000)⟩⟩, .regular ⟨.polynomial 30,[100, 97, 12, 41, 55],⟨areaIndex (1,5,6),true,(95997/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[116, 82, 4, 88, 52],⟨areaIndex (0,2,7),true,(32041/200000)⟩⟩, .regular ⟨.polynomial 3,[106, 83, 4, 89, 53],⟨areaIndex (1,2,7),true,(141183/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[124, 26, 115, 102, 58],⟨areaIndex (0,3,7),true,(158369/1000000)⟩⟩, .regular ⟨.polynomial 31,[119, 75, 113, 28, 66],⟨areaIndex (2,4,5),true,(76453/500000)⟩⟩,
   .regular ⟨.polynomial 14,[92, 47, 86, 106, 29, 104, 64],⟨areaIndex (4,7,8),true,(161323/1000000)⟩⟩, .regular ⟨.polynomial 32,[121, 83, 30, 117, 9, 86, 28],⟨areaIndex (0,4,8),true,(26063/100000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 24, 88],⟨areaIndex (0,2,8),true,(79363/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 114, 12],⟨areaIndex (0,3,9),true,(37907/100000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 28, 90],⟨areaIndex (1,2,8),true,(176479/500000)⟩⟩, .regular ⟨.polynomial 24,[97, 91, 4],⟨areaIndex (2,4,8),true,(347323/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(347323/1000000)⟩, ⟨areaIndex (1,2,8),true,(176479/500000)⟩, ⟨areaIndex (0,3,9),true,(37907/100000)⟩,
   ⟨areaIndex (0,2,8),true,(79363/200000)⟩, ⟨areaIndex (0,4,8),true,(26063/100000)⟩, ⟨areaIndex (4,7,8),true,(161323/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(76453/500000)⟩, ⟨areaIndex (0,3,7),true,(158369/1000000)⟩, ⟨areaIndex (1,2,7),true,(141183/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(32041/200000)⟩, ⟨areaIndex (1,5,6),true,(95997/1000000)⟩, ⟨areaIndex (1,2,6),true,(24101/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[89, 85, 5],⟨areaIndex (3,4,7),true,(347323/1000000)⟩⟩, .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 23] ⟨areaIndex (4,6,8),true,(165973/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[78, 98, 26, 127, 125, 103, 93],⟨areaIndex (3,4,6),true,(133311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[78, 95, 31, 12, 5, 102, 87],⟨areaIndex (3,7,9),true,(130539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[78, 93, 8, 125, 25, 114, 16],⟨areaIndex (1,7,8),true,(30969/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[75, 60, 115, 13, 25, 8, 126],⟨areaIndex (0,7,8),true,(7597/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[74, 102, 16, 17, 18, 104, 31],⟨areaIndex (4,6,7),true,(301/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 99, 2, 15, 59, 13, 89],⟨areaIndex (4,5,7),true,(26621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[73, 6, 111, 116, 27, 70],⟨areaIndex (2,6,8),false,(53183/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[73, 98, 9, 109, 142, 141, 140],⟨areaIndex (0,1,8),true,(21951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[74, 99, 10, 110, 80, 79],⟨areaIndex (1,2,8),false,(163957/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[73, 16, 103, 109, 137, 14],⟨areaIndex (0,2,7),true,(40341/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(40341/250000)⟩, ⟨areaIndex (1,2,8),false,(163957/250000)⟩, ⟨areaIndex (0,1,8),true,(21951/125000)⟩,
   ⟨areaIndex (2,6,8),false,(53183/100000)⟩, ⟨areaIndex (4,5,7),true,(26621/250000)⟩, ⟨areaIndex (4,6,7),true,(301/2500)⟩,
   ⟨areaIndex (0,7,8),true,(7597/50000)⟩, ⟨areaIndex (1,7,8),true,(30969/250000)⟩, ⟨areaIndex (3,7,9),true,(130539/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(133311/500000)⟩, ⟨areaIndex (4,6,8),true,(165973/1000000)⟩, ⟨areaIndex (3,4,7),true,(347323/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[74, 17, 104, 110, 127, 13],⟨areaIndex (1,2,7),true,(71127/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 7, 105],⟨areaIndex (0,2,8),true,(12697/31250)⟩⟩,
   .regular ⟨.polynomial 28,[1, 9, 106],⟨areaIndex (1,2,8),true,(35913/100000)⟩⟩, .regular ⟨.polynomial 29,[123, 119, 8],⟨areaIndex (1,4,7),true,(383/1250)⟩⟩,
   .regular ⟨.polynomial 0,[131, 119, 1, 124, 81],⟨areaIndex (1,2,6),true,(122379/1000000)⟩⟩, .regular ⟨.polynomial 2,[143, 109, 3, 115, 79],⟨areaIndex (0,2,7),true,(163093/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[133, 110, 3, 116, 80],⟨areaIndex (1,2,7),true,(143379/1000000)⟩⟩, .regular ⟨.polynomial 5,[151, 18, 142, 129, 85],⟨areaIndex (0,3,7),true,(160893/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[146, 102, 140, 20, 93],⟨areaIndex (2,4,5),true,(154397/1000000)⟩⟩, .regular ⟨.polynomial 14,[119, 74, 113, 133, 21, 131, 91],⟨areaIndex (4,7,8),true,(32481/200000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 114, 111, 3, 75, 120, 87],⟨areaIndex (2,3,7),true,(156707/1000000)⟩⟩, .regular ⟨.polynomial 32,[149, 111, 23, 145, 9, 114, 56],⟨areaIndex (0,4,8),true,(266313/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(266313/1000000)⟩, ⟨areaIndex (2,3,7),true,(156707/1000000)⟩, ⟨areaIndex (4,7,8),true,(32481/200000)⟩,
   ⟨areaIndex (2,4,5),true,(154397/1000000)⟩, ⟨areaIndex (0,3,7),true,(160893/1000000)⟩, ⟨areaIndex (1,2,7),true,(143379/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(163093/1000000)⟩, ⟨areaIndex (1,2,6),true,(122379/1000000)⟩, ⟨areaIndex (1,4,7),true,(383/1250)⟩,
   ⟨areaIndex (1,2,8),true,(35913/100000)⟩, ⟨areaIndex (0,2,8),true,(12697/31250)⟩, ⟨areaIndex (1,2,7),true,(71127/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[6, 18, 116],⟨areaIndex (0,2,8),true,(408033/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 142, 21],⟨areaIndex (0,3,9),true,(24027/62500)⟩⟩,
   .regular ⟨.polynomial 21,[7, 21, 118],⟨areaIndex (1,2,8),true,(72051/200000)⟩⟩, .regular ⟨.polynomial 24,[125, 119, 5],⟨areaIndex (2,4,8),true,(69681/200000)⟩⟩,
   .regular ⟨.polynomial 25,[117, 113, 6],⟨areaIndex (3,4,7),true,(69681/200000)⟩⟩, .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 20] ⟨areaIndex (4,6,8),true,(83639/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[105, 122, 24, 12, 4, 129, 114],⟨areaIndex (3,7,9),true,(131243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[105, 120, 7, 152, 52, 141, 15],⟨areaIndex (1,7,8),true,(124191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[102, 9, 142, 13, 22, 7, 153],⟨areaIndex (0,7,8),true,(153869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[101, 129, 43, 16, 17, 131, 25],⟨areaIndex (4,6,7),true,(24163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 126, 2, 15, 86, 13, 116],⟨areaIndex (4,5,7),true,(106811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[100, 5, 138, 143, 24, 97],⟨areaIndex (2,6,8),false,(53129/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(53129/100000)⟩, ⟨areaIndex (4,5,7),true,(106811/1000000)⟩, ⟨areaIndex (4,6,7),true,(24163/200000)⟩,
   ⟨areaIndex (0,7,8),true,(153869/1000000)⟩, ⟨areaIndex (1,7,8),true,(124191/1000000)⟩, ⟨areaIndex (3,7,9),true,(131243/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(83639/500000)⟩, ⟨areaIndex (3,4,7),true,(69681/200000)⟩, ⟨areaIndex (2,4,8),true,(69681/200000)⟩,
   ⟨areaIndex (1,2,8),true,(72051/200000)⟩, ⟨areaIndex (0,3,9),true,(24027/62500)⟩, ⟨areaIndex (0,2,8),true,(408033/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[100, 7, 134, 13, 169, 168, 167],⟨areaIndex (0,1,7),true,(121247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[101, 126, 9, 137, 170, 169, 168],⟨areaIndex (0,1,8),true,(175839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[102, 127, 10, 138, 108, 107],⟨areaIndex (1,2,8),false,(655723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[101, 17, 131, 137, 165, 14],⟨areaIndex (0,2,7),true,(10213/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[102, 18, 132, 138, 155, 13],⟨areaIndex (1,2,7),true,(4487/31250)⟩⟩, .regular ⟨.polynomial 27,[1, 8, 133],⟨areaIndex (0,2,8),true,(410277/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 10, 134],⟨areaIndex (1,2,8),true,(14431/40000)⟩⟩, .regular ⟨.polynomial 29,[151, 147, 9],⟨areaIndex (1,4,7),true,(61363/200000)⟩⟩,
   .regular ⟨.polynomial 0,[159, 147, 1, 152, 109],⟨areaIndex (1,2,6),true,(61317/500000)⟩⟩, .regular ⟨.polynomial 2,[171, 137, 3, 143, 107],⟨areaIndex (0,2,7),true,(20477/125000)⟩⟩,
   .regular ⟨.polynomial 3,[161, 138, 3, 144, 108],⟨areaIndex (1,2,7),true,(71839/500000)⟩⟩, .regular ⟨.polynomial 5,[179, 18, 170, 157, 113],⟨areaIndex (0,3,7),true,(10077/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(10077/62500)⟩, ⟨areaIndex (1,2,7),true,(71839/500000)⟩, ⟨areaIndex (0,2,7),true,(20477/125000)⟩,
   ⟨areaIndex (1,2,6),true,(61317/500000)⟩, ⟨areaIndex (1,4,7),true,(61363/200000)⟩, ⟨areaIndex (1,2,8),true,(14431/40000)⟩,
   ⟨areaIndex (0,2,8),true,(410277/1000000)⟩, ⟨areaIndex (1,2,7),true,(4487/31250)⟩, ⟨areaIndex (0,2,7),true,(10213/62500)⟩,
   ⟨areaIndex (1,2,8),false,(655723/1000000)⟩, ⟨areaIndex (0,1,8),true,(175839/1000000)⟩, ⟨areaIndex (0,1,7),true,(121247/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[174, 130, 168, 20, 121],⟨areaIndex (2,4,5),true,(38649/250000)⟩⟩, .regular ⟨.polynomial 14,[147, 102, 141, 161, 21, 159, 119],⟨areaIndex (4,7,8),true,(3251/20000)⟩⟩,
   .regular ⟨.polynomial 35,[162, 142, 139, 3, 103, 148, 115],⟨areaIndex (2,3,7),true,(156753/1000000)⟩⟩, .regular ⟨.polynomial 32,[177, 139, 23, 173, 9, 142, 84],⟨areaIndex (0,4,8),true,(4176/15625)⟩⟩,
   .regular ⟨.polynomial 20,[6, 19, 144],⟨areaIndex (0,2,8),true,(82137/200000)⟩⟩, .regular ⟨.polynomial 33,[5, 170, 22],⟨areaIndex (0,3,9),true,(15419/40000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 22, 146],⟨areaIndex (1,2,8),true,(360869/1000000)⟩⟩, .regular ⟨.polynomial 24,[153, 147, 5],⟨areaIndex (2,4,8),true,(6971/20000)⟩⟩,
   .regular ⟨.polynomial 25,[145, 141, 6],⟨areaIndex (3,4,7),true,(6971/20000)⟩⟩, .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 21] ⟨areaIndex (4,6,8),true,(41883/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[133, 150, 25, 12, 4, 157, 142],⟨areaIndex (3,7,9),true,(6569/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[133, 148, 7, 180, 22, 169, 15],⟨areaIndex (1,7,8),true,(24849/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24849/200000)⟩, ⟨areaIndex (3,7,9),true,(6569/50000)⟩, ⟨areaIndex (4,6,8),true,(41883/250000)⟩,
   ⟨areaIndex (3,4,7),true,(6971/20000)⟩, ⟨areaIndex (2,4,8),true,(6971/20000)⟩, ⟨areaIndex (1,2,8),true,(360869/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(15419/40000)⟩, ⟨areaIndex (0,2,8),true,(82137/200000)⟩, ⟨areaIndex (0,4,8),true,(4176/15625)⟩,
   ⟨areaIndex (2,3,7),true,(156753/1000000)⟩, ⟨areaIndex (4,7,8),true,(3251/20000)⟩, ⟨areaIndex (2,4,5),true,(38649/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[130, 9, 170, 13, 22, 7, 181],⟨areaIndex (0,7,8),true,(77141/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[129, 157, 71, 16, 17, 159, 26],⟨areaIndex (4,6,7),true,(120921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 154, 2, 15, 114, 13, 144],⟨areaIndex (4,5,7),true,(13357/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[128, 5, 166, 171, 24, 125],⟨areaIndex (2,6,8),false,(531217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[128, 153, 8, 164, 197, 196, 195],⟨areaIndex (0,1,8),true,(17587/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[129, 154, 9, 165, 135, 134],⟨areaIndex (1,2,8),false,(655709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[128, 16, 158, 164, 192, 13],⟨areaIndex (0,2,7),true,(163891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[129, 17, 159, 165, 182, 12],⟨areaIndex (1,2,7),true,(28739/200000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 7, 160],⟨areaIndex (0,2,8),true,(411173/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 9, 161],⟨areaIndex (1,2,8),true,(18047/50000)⟩⟩,
   .regular ⟨.polynomial 29,[178, 174, 8],⟨areaIndex (1,4,7),true,(306921/1000000)⟩⟩, .regular ⟨.polynomial 0,[186, 174, 1, 179, 136],⟨areaIndex (1,2,6),true,(6133/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(6133/50000)⟩, ⟨areaIndex (1,4,7),true,(306921/1000000)⟩, ⟨areaIndex (1,2,8),true,(18047/50000)⟩,
   ⟨areaIndex (0,2,8),true,(411173/1000000)⟩, ⟨areaIndex (1,2,7),true,(28739/200000)⟩, ⟨areaIndex (0,2,7),true,(163891/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(655709/1000000)⟩, ⟨areaIndex (0,1,8),true,(17587/100000)⟩, ⟨areaIndex (2,6,8),false,(531217/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(13357/125000)⟩, ⟨areaIndex (4,6,7),true,(120921/1000000)⟩, ⟨areaIndex (0,7,8),true,(77141/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[198, 164, 3, 170, 134],⟨areaIndex (0,2,7),true,(8199/50000)⟩⟩, .regular ⟨.polynomial 3,[188, 165, 3, 171, 135],⟨areaIndex (1,2,7),true,(35927/250000)⟩⟩,
   .regular ⟨.polynomial 5,[206, 17, 197, 184, 140],⟨areaIndex (0,3,7),true,(161277/1000000)⟩⟩, .regular ⟨.polynomial 31,[201, 157, 195, 19, 148],⟨areaIndex (2,4,5),true,(154623/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[174, 129, 168, 188, 20, 186, 146],⟨areaIndex (4,7,8),true,(162569/1000000)⟩⟩, .regular ⟨.polynomial 35,[189, 169, 166, 3, 130, 175, 142],⟨areaIndex (2,3,7),true,(78379/500000)⟩⟩,
   .regular ⟨.polynomial 32,[204, 166, 22, 200, 9, 169, 111],⟨areaIndex (0,4,8),true,(66857/250000)⟩⟩, .regular ⟨.polynomial 20,[6, 18, 171],⟨areaIndex (0,2,8),true,(205631/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 197, 21],⟨areaIndex (0,3,9),true,(385657/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 21, 173],⟨areaIndex (1,2,8),true,(360953/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[180, 174, 5],⟨areaIndex (2,4,8),true,(348569/1000000)⟩⟩, .regular ⟨.polynomial 25,[172, 168, 6],⟨areaIndex (3,4,7),true,(348569/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(348569/1000000)⟩, ⟨areaIndex (2,4,8),true,(348569/1000000)⟩, ⟨areaIndex (1,2,8),true,(360953/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(385657/1000000)⟩, ⟨areaIndex (0,2,8),true,(205631/500000)⟩, ⟨areaIndex (0,4,8),true,(66857/250000)⟩,
   ⟨areaIndex (2,3,7),true,(78379/500000)⟩, ⟨areaIndex (4,7,8),true,(162569/1000000)⟩, ⟨areaIndex (2,4,5),true,(154623/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(161277/1000000)⟩, ⟨areaIndex (1,2,7),true,(35927/250000)⟩, ⟨areaIndex (0,2,7),true,(8199/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 20] ⟨areaIndex (4,6,8),true,(83783/500000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[160, 177, 24, 12, 4, 184, 169],⟨areaIndex (3,7,9),true,(32851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[160, 175, 7, 207, 49, 196, 15],⟨areaIndex (1,7,8),true,(62129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[157, 9, 197, 13, 22, 7, 208],⟨areaIndex (0,7,8),true,(154367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[156, 184, 98, 16, 17, 186, 25],⟨areaIndex (4,6,7),true,(120941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 181, 2, 15, 141, 13, 171],⟨areaIndex (4,5,7),true,(106863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[155, 5, 193, 198, 200, 6, 175],⟨areaIndex (3,6,7),true,(33183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[155, 180, 8, 191, 224, 223, 222],⟨areaIndex (0,1,8),true,(87937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[156, 181, 9, 192, 162, 161],⟨areaIndex (1,2,8),false,(655707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[155, 16, 185, 191, 219, 13],⟨areaIndex (0,2,7),true,(40999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[156, 17, 186, 192, 209, 12],⟨areaIndex (1,2,7),true,(143711/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 7, 187],⟨areaIndex (0,2,8),true,(411363/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(411363/1000000)⟩, ⟨areaIndex (1,2,7),true,(143711/1000000)⟩, ⟨areaIndex (0,2,7),true,(40999/250000)⟩,
   ⟨areaIndex (1,2,8),false,(655707/1000000)⟩, ⟨areaIndex (0,1,8),true,(87937/500000)⟩, ⟨areaIndex (3,6,7),true,(33183/250000)⟩,
   ⟨areaIndex (4,5,7),true,(106863/1000000)⟩, ⟨areaIndex (4,6,7),true,(120941/1000000)⟩, ⟨areaIndex (0,7,8),true,(154367/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(62129/500000)⟩, ⟨areaIndex (3,7,9),true,(32851/250000)⟩, ⟨areaIndex (4,6,8),true,(83783/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[1, 9, 188],⟨areaIndex (1,2,8),true,(360969/1000000)⟩⟩, .regular ⟨.polynomial 29,[205, 201, 8],⟨areaIndex (1,4,7),true,(306941/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[213, 201, 1, 206, 163],⟨areaIndex (1,2,6),true,(24533/200000)⟩⟩, .regular ⟨.polynomial 2,[225, 191, 3, 197, 161],⟨areaIndex (0,2,7),true,(82007/500000)⟩⟩,
   .regular ⟨.polynomial 3,[215, 192, 3, 198, 162],⟨areaIndex (1,2,7),true,(71857/500000)⟩⟩, .regular ⟨.polynomial 5,[233, 17, 224, 211, 167],⟨areaIndex (0,3,7),true,(161283/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[228, 184, 222, 19, 175],⟨areaIndex (2,4,5),true,(154627/1000000)⟩⟩, .regular ⟨.polynomial 14,[201, 156, 195, 215, 20, 213, 173],⟨areaIndex (4,7,8),true,(40643/250000)⟩⟩,
   .regular ⟨.polynomial 35,[216, 196, 193, 3, 157, 202, 169],⟨areaIndex (2,3,7),true,(156759/1000000)⟩⟩, .regular ⟨.polynomial 32,[231, 193, 22, 227, 9, 196, 138],⟨areaIndex (0,4,8),true,(267457/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 18, 198],⟨areaIndex (0,2,8),true,(411381/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 224, 21],⟨areaIndex (0,3,9),true,(385687/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(385687/1000000)⟩, ⟨areaIndex (0,2,8),true,(411381/1000000)⟩, ⟨areaIndex (0,4,8),true,(267457/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(156759/1000000)⟩, ⟨areaIndex (4,7,8),true,(40643/250000)⟩, ⟨areaIndex (2,4,5),true,(154627/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(161283/1000000)⟩, ⟨areaIndex (1,2,7),true,(71857/500000)⟩, ⟨areaIndex (0,2,7),true,(82007/500000)⟩,
   ⟨areaIndex (1,2,6),true,(24533/200000)⟩, ⟨areaIndex (1,4,7),true,(306941/1000000)⟩, ⟨areaIndex (1,2,8),true,(360969/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[3, 202, 17],⟨areaIndex (2,3,6),true,(382491/1000000)⟩⟩, .regular ⟨.polynomial 24,[207, 201, 5],⟨areaIndex (2,4,8),true,(87143/250000)⟩⟩,
   .regular ⟨.polynomial 25,[199, 195, 6],⟨areaIndex (3,4,7),true,(87143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[186, 203, 23, 11, 3, 210, 195],⟨areaIndex (3,7,9),true,(131407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[186, 201, 6, 233, 75, 222, 14],⟨areaIndex (1,7,8),true,(124261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[183, 8, 223, 12, 21, 6, 234],⟨areaIndex (0,7,8),true,(9649/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[182, 210, 124, 15, 16, 212, 24],⟨areaIndex (4,6,7),true,(24189/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[22, 207, 2, 14, 167, 12, 197],⟨areaIndex (4,5,7),true,(6679/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[178, 12, 208, 214, 242, 9],⟨areaIndex (0,2,7),true,(82009/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 3, 209],⟨areaIndex (0,2,8),true,(205701/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 5, 210],⟨areaIndex (1,2,8),true,(14439/40000)⟩⟩, .regular ⟨.polynomial 37,[229, 167, 7],⟨areaIndex (1,3,9),true,(65861/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(65861/200000)⟩, ⟨areaIndex (1,2,8),true,(14439/40000)⟩, ⟨areaIndex (0,2,8),true,(205701/500000)⟩,
   ⟨areaIndex (0,2,7),true,(82009/500000)⟩, ⟨areaIndex (4,5,7),true,(6679/62500)⟩, ⟨areaIndex (4,6,7),true,(24189/200000)⟩,
   ⟨areaIndex (0,7,8),true,(9649/62500)⟩, ⟨areaIndex (1,7,8),true,(124261/1000000)⟩, ⟨areaIndex (3,7,9),true,(131407/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(87143/250000)⟩, ⟨areaIndex (2,4,8),true,(87143/250000)⟩, ⟨areaIndex (2,3,6),true,(382491/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[228, 224, 5],⟨areaIndex (1,4,7),true,(61389/200000)⟩⟩, .regular ⟨.polynomial 38,[8, 169, 199],⟨areaIndex (1,8,9),true,(322159/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[237, 225, 3, 230, 187],⟨areaIndex (1,2,6),true,(61333/500000)⟩⟩, .regular ⟨.polynomial 39,[231, 1, 230, 226, 188],⟨areaIndex (1,6,9),true,(78989/500000)⟩⟩,
   .regular ⟨.polynomial 2,[250, 216, 6, 222, 186],⟨areaIndex (0,2,7),true,(164021/1000000)⟩⟩, .regular ⟨.polynomial 5,[257, 14, 248, 235, 191],⟨areaIndex (0,3,7),true,(40321/250000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 243, 14],⟨areaIndex (0,3,9),true,(385691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[202, 219, 13, 2, 0, 226, 211],⟨areaIndex (3,7,9),true,(8213/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[196, 224, 138, 5, 7, 226, 12],⟨areaIndex (4,6,7),true,(60473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,3,9, true⟩,[145, 0, 233, 237, 9, 165, 1],⟨areaIndex (3,6,9),true,(194289/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(194289/1000000)⟩, ⟨areaIndex (4,6,7),true,(60473/500000)⟩, ⟨areaIndex (3,7,9),true,(8213/62500)⟩,
   ⟨areaIndex (0,3,9),true,(385691/1000000)⟩, ⟨areaIndex (0,3,7),true,(40321/250000)⟩, ⟨areaIndex (0,2,7),true,(164021/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(78989/500000)⟩, ⟨areaIndex (1,2,6),true,(61333/500000)⟩, ⟨areaIndex (1,8,9),true,(322159/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(61389/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(130733/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(61333/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,6,9),true,(78989/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,6),true,(382491/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(87143/250000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(133311/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(194289/1000000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhhStage0
