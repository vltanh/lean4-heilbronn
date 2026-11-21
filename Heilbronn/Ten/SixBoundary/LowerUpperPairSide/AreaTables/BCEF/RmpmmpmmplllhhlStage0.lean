module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1499/12500),(937383/4000000)), ((26521/250000),(16637/62500)), ((1388479/2000000),(881577/1000000)), ((10314/15625),(907/1000)), ((26521/250000),(16637/62500)), ((160893/200000),(498283/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((477323/1000000),(363973/500000)), ((5323/25000),(32933/62500)), ((268983/500000),(352143/500000)), ((568251/1000000),(425517/500000)), ((837201/1000000),(1)), ((1499/12500),(680741/2000000))]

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
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,9) false, Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(607627596303/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(510586827787/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(934385744943/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(1678435077/2000000000)⟩, ⟨areaIndex (1,5,9),false,(463477078289/500000000000)⟩, ⟨areaIndex (1,4,9),false,(223479/250000)⟩,
   ⟨areaIndex (1,4,8),false,(299101/500000)⟩, ⟨areaIndex (1,4,7),false,(310931/500000)⟩, ⟨areaIndex (1,3,4),false,(223479/250000)⟩,
   ⟨areaIndex (1,2,8),false,(329985454881/500000000000)⟩, ⟨areaIndex (1,2,5),false,(386414978519/500000000000)⟩, ⟨areaIndex (1,2,4),false,(775493/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,8),false,(154352376189/250000000000)⟩, ⟨areaIndex (0,4,9),false,(11001/12500)⟩,
   ⟨areaIndex (0,4,8),false,(143066819269/250000000000)⟩, ⟨areaIndex (0,4,7),false,(246400353/390625000)⟩, ⟨areaIndex (0,3,4),false,(12855874519/15625000000)⟩,
   ⟨areaIndex (0,2,5),false,(386415475371/500000000000)⟩, ⟨areaIndex (0,2,4),false,(2019450077/2500000000)⟩, ⟨areaIndex (0,2,3),false,(3309369063009/4000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(639451/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(108103725987/1000000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(329273068771/2000000000000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(26521/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(47877195447/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (1,2,3),true,(882976383/3125000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(1150325317123/4000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(2280477/4000000)⟩, ⟨areaIndex (0,3,4),true,(146649767471/250000000000)⟩, ⟨areaIndex (0,2,8),true,(572608415283/1600000000000)⟩,
   ⟨areaIndex (0,2,4),true,(4451262065887/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(61866439519/125000000000)⟩, ⟨areaIndex (0,1,9),true,(1254964299/12500000000)⟩,
   ⟨areaIndex (0,1,8),true,(28018407131/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(26521/250000)⟩, ⟨areaIndex (0,1,3),true,(2769125481/15625000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (463477078289/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (223479/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (310931/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (154352376189/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (11001/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (143066819269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (246400353/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12855874519/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (386415475371/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (2019450077/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (3309369063009/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (108103725987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (329273068771/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (1150325317123/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (2280477/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (146649767471/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (572608415283/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4451262065887/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61866439519/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (1254964299/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (28018407131/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2769125481/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,6,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 5 1 4 6 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 4 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 0 2 6 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 6 0 4 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 3 4 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 3 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 7 1 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 0 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 7 0 1 2 4

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 6 1 2 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 0 1 4 6

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,7) 6

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨0,2,4,6,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 6 0 1 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 5 6 0 2 3 4

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,4,6,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,7) 6

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,5,7) 6

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,3,6) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 46, 51, 49, 6],⟨areaIndex (1,6,9),true,(37817/250000)⟩⟩, .regular ⟨.polynomial 1,[73, 35, 72, 41, 2],⟨areaIndex (0,2,7),true,(166531/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 36, 61, 42, 3],⟨areaIndex (1,2,7),true,(8049/62500)⟩⟩, .regular ⟨.polynomial 3,[48, 40, 47, 44, 5],⟨areaIndex (2,4,6),true,(101353/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 38, 47, 44, 5],⟨areaIndex (2,3,7),true,(78197/500000)⟩⟩, .regular ⟨.polynomial 5,[85, 36, 75, 60, 13],⟨areaIndex (0,3,7),true,(116341/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 36, 74, 63, 23],⟨areaIndex (1,3,8),true,(4119/40000)⟩⟩, .regular ⟨.polynomial 7,[79, 39, 74, 52, 24],⟨areaIndex (2,4,5),true,(17667/125000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 30, 73, 31, 23],⟨areaIndex (4,5,9),true,(15987/125000)⟩⟩, .regular ⟨.polynomial 9,[62, 47, 60, 5, 20],⟨areaIndex (4,6,9),true,(388/3125)⟩⟩,
   .regular ⟨.polynomial 10,[84, 48, 75, 68, 15],⟨areaIndex (0,2,9),true,(6471/62500)⟩⟩, .regular ⟨.polynomial 11,[64, 75, 1, 89, 10, 78, 16],⟨areaIndex (0,5,6),true,(12607/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(12607/125000)⟩, ⟨areaIndex (0,2,9),true,(6471/62500)⟩, ⟨areaIndex (4,6,9),true,(388/3125)⟩,
   ⟨areaIndex (4,5,9),true,(15987/125000)⟩, ⟨areaIndex (2,4,5),true,(17667/125000)⟩, ⟨areaIndex (1,3,8),true,(4119/40000)⟩,
   ⟨areaIndex (0,3,7),true,(116341/1000000)⟩, ⟨areaIndex (2,3,7),true,(78197/500000)⟩, ⟨areaIndex (2,4,6),true,(101353/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8049/62500)⟩, ⟨areaIndex (0,2,7),true,(166531/1000000)⟩, ⟨areaIndex (1,6,9),true,(37817/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 74, 36, 1, 52, 76, 26],⟨areaIndex (2,5,7),true,(24803/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 6, 36, 74, 52, 69, 21],⟨areaIndex (2,5,8),true,(71191/250000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 7, 48, 71, 53, 69, 26],⟨areaIndex (4,7,8),true,(149521/1000000)⟩⟩, .regular ⟨.polynomial 15,[2, 8, 49, 71, 1, 70, 27],⟨areaIndex (5,7,8),true,(77767/500000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 95, 79, 76, 14, 69, 23],⟨areaIndex (0,2,6),true,(6549/62500)⟩⟩, .regular ⟨.polynomial 17,[84, 16, 8, 94, 81, 70, 31],⟨areaIndex (1,5,6),true,(25709/250000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 60, 39, 63, 9, 13, 20],⟨areaIndex (4,7,9),true,(99737/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 58, 46, 91, 87, 59, 22],⟨areaIndex (0,7,8),true,(110643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 17, 74, 15, 76, 60, 28],⟨areaIndex (2,5,7),true,(111653/1000000)⟩⟩, .regular ⟨.polynomial 21,[93, 50, 60, 90, 92, 53, 23],⟨areaIndex (0,4,8),true,(16327/62500)⟩⟩,
   .regular ⟨.polynomial 22,[103, 53, 94, 77, 101, 17, 33],⟨areaIndex (0,3,7),true,(121579/1000000)⟩⟩, .regular ⟨.polynomial 23,[61, 5, 74, 60, 81, 48, 34],⟨areaIndex (5,6,9),true,(131377/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(131377/1000000)⟩, ⟨areaIndex (0,3,7),true,(121579/1000000)⟩, ⟨areaIndex (0,4,8),true,(16327/62500)⟩,
   ⟨areaIndex (2,5,7),true,(111653/1000000)⟩, ⟨areaIndex (0,7,8),true,(110643/1000000)⟩, ⟨areaIndex (4,7,9),true,(99737/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(25709/250000)⟩, ⟨areaIndex (0,2,6),true,(6549/62500)⟩, ⟨areaIndex (5,7,8),true,(77767/500000)⟩,
   ⟨areaIndex (4,7,8),true,(149521/1000000)⟩, ⟨areaIndex (2,5,8),true,(71191/250000)⟩, ⟨areaIndex (2,5,7),true,(24803/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[103, 0, 77, 88, 101, 15, 28],⟨areaIndex (0,4,6),true,(48747/500000)⟩⟩, .regular ⟨.polynomial 25,[23, 5, 59],⟨areaIndex (0,2,8),true,(185087/500000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 74, 60],⟨areaIndex (1,2,8),true,(9837/31250)⟩⟩, .regular ⟨.polynomial 27,[67, 61, 12],⟨areaIndex (2,4,8),true,(335521/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[68, 61, 9],⟨areaIndex (2,4,9),true,(285737/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 63, 13],⟨areaIndex (2,5,8),true,(360187/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[60, 57, 15],⟨areaIndex (3,4,7),true,(335521/1000000)⟩⟩, .regular ⟨.polynomial 31,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[52, 27, 9, 30, 99, 24, 64],⟨areaIndex (4,5,7),true,(100103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[51, 70, 21, 16, 99, 73, 0],⟨areaIndex (4,6,7),true,(58689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[51, 64, 12, 102, 110, 89, 86],⟨areaIndex (1,7,8),true,(114023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,2, false⟩,[51, 1, 98, 10, 116, 95, 32],⟨areaIndex (1,2,6),true,(18491/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(18491/125000)⟩, ⟨areaIndex (1,7,8),true,(114023/1000000)⟩, ⟨areaIndex (4,6,7),true,(58689/500000)⟩,
   ⟨areaIndex (4,5,7),true,(100103/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(335521/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(360187/1000000)⟩, ⟨areaIndex (2,4,9),true,(285737/1000000)⟩, ⟨areaIndex (2,4,8),true,(335521/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(9837/31250)⟩, ⟨areaIndex (0,2,8),true,(185087/500000)⟩, ⟨areaIndex (0,4,6),true,(48747/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[52, 2, 99, 11, 110, 87, 83],⟨areaIndex (1,6,9),true,(36597/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[49, 32, 92, 34, 112, 11, 105],⟨areaIndex (0,7,8),true,(134441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[48, 75, 20, 2, 89, 9, 29],⟨areaIndex (4,6,9),true,(108511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[48, 73, 4, 36, 93, 31, 62],⟨areaIndex (4,5,7),true,(51597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,4, true⟩,[45, 1, 3, 93, 119, 105],⟨areaIndex (0,4,6),true,(24489/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[46, 2, 4, 94, 119, 108, 105],⟨areaIndex (0,5,6),true,(77763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[45, 11, 82, 37, 123, 122, 121],⟨areaIndex (0,1,7),true,(104771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[46, 73, 15, 86, 124, 123, 122],⟨areaIndex (0,1,8),true,(129239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[47, 74, 16, 87, 56, 55],⟨areaIndex (1,2,8),false,(328487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[46, 30, 79, 85, 117, 19],⟨areaIndex (0,2,7),true,(16877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,4, false⟩,[47, 31, 80, 86, 65, 61],⟨areaIndex (0,4,7),false,(77219/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[48, 32, 81, 87, 107, 20],⟨areaIndex (1,2,7),true,(135301/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(135301/1000000)⟩, ⟨areaIndex (0,4,7),false,(77219/125000)⟩, ⟨areaIndex (0,2,7),true,(16877/100000)⟩,
   ⟨areaIndex (1,2,8),false,(328487/500000)⟩, ⟨areaIndex (0,1,8),true,(129239/1000000)⟩, ⟨areaIndex (0,1,7),true,(104771/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(77763/500000)⟩, ⟨areaIndex (0,4,6),true,(24489/250000)⟩, ⟨areaIndex (4,5,7),true,(51597/500000)⟩,
   ⟨areaIndex (4,6,9),true,(108511/500000)⟩, ⟨areaIndex (0,7,8),true,(134441/1000000)⟩, ⟨areaIndex (1,6,9),true,(36597/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[48, 32, 82, 27, 90, 76, 74],⟨areaIndex (3,7,9),true,(127701/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 11, 83],⟨areaIndex (0,2,8),true,(396211/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 15, 84],⟨areaIndex (1,2,8),true,(85581/250000)⟩⟩, .regular ⟨.polynomial 34,[104, 101, 17],⟨areaIndex (1,4,7),true,(151689/500000)⟩⟩,
   .regular ⟨.polynomial 35,[124, 115, 6, 11, 5],⟨areaIndex (0,2,6),true,(55263/500000)⟩⟩, .regular ⟨.polynomial 1,[125, 87, 3, 93, 54],⟨areaIndex (0,2,7),true,(173513/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[114, 88, 3, 94, 55],⟨areaIndex (1,2,7),true,(70159/500000)⟩⟩, .regular ⟨.polynomial 36,[127, 78, 122, 27, 70],⟨areaIndex (2,4,5),true,(36237/250000)⟩⟩,
   .regular ⟨.polynomial 14,[96, 49, 90, 113, 28, 111, 68],⟨areaIndex (4,7,8),true,(31419/200000)⟩⟩, .regular ⟨.polynomial 15,[36, 50, 91, 113, 27, 112, 69],⟨areaIndex (5,7,8),true,(167487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 100, 79, 103, 49, 53, 26],⟨areaIndex (4,7,9),true,(51897/500000)⟩⟩, .regular ⟨.polynomial 20,[91, 4, 113, 54, 115, 99, 67],⟨areaIndex (2,5,7),true,(112853/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(112853/1000000)⟩, ⟨areaIndex (4,7,9),true,(51897/500000)⟩, ⟨areaIndex (5,7,8),true,(167487/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(31419/200000)⟩, ⟨areaIndex (2,4,5),true,(36237/250000)⟩, ⟨areaIndex (1,2,7),true,(70159/500000)⟩,
   ⟨areaIndex (0,2,7),true,(173513/1000000)⟩, ⟨areaIndex (0,2,6),true,(55263/500000)⟩, ⟨areaIndex (1,4,7),true,(151689/500000)⟩,
   ⟨areaIndex (1,2,8),true,(85581/250000)⟩, ⟨areaIndex (0,2,8),true,(396211/1000000)⟩, ⟨areaIndex (3,7,9),true,(127701/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[132, 89, 32, 129, 10, 92, 28],⟨areaIndex (0,4,8),true,(154289/500000)⟩⟩, .regular ⟨.polynomial 37,[139, 22, 125, 114, 135, 86, 65],⟨areaIndex (0,4,6),true,(50737/500000)⟩⟩,
   .regular ⟨.polynomial 38,[135, 87, 107, 20, 132, 99, 81],⟨areaIndex (3,5,6),true,(32267/125000)⟩⟩, .regular ⟨.polynomial 25,[9, 25, 97],⟨areaIndex (0,2,8),true,(200477/500000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 127, 30],⟨areaIndex (0,4,7),true,(77963/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 30, 99],⟨areaIndex (1,2,8),true,(347341/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[106, 100, 9],⟨areaIndex (2,4,8),true,(68619/200000)⟩⟩, .regular ⟨.polynomial 28,[107, 100, 8],⟨areaIndex (2,4,9),true,(144897/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 102, 10],⟨areaIndex (2,5,8),true,(18667/50000)⟩⟩, .regular ⟨.polynomial 30,[99, 96, 12],⟨areaIndex (3,4,7),true,(68619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[88, 107, 28, 17, 140, 115, 102],⟨areaIndex (3,4,6),true,(4271/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[89, 108, 29, 18, 6, 111, 31],⟨areaIndex (4,6,7),true,(120793/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(120793/1000000)⟩, ⟨areaIndex (3,4,6),true,(4271/15625)⟩, ⟨areaIndex (3,4,7),true,(68619/200000)⟩,
   ⟨areaIndex (2,5,8),true,(18667/50000)⟩, ⟨areaIndex (2,4,9),true,(144897/500000)⟩, ⟨areaIndex (2,4,8),true,(68619/200000)⟩,
   ⟨areaIndex (1,2,8),true,(347341/1000000)⟩, ⟨areaIndex (0,4,7),true,(77963/250000)⟩, ⟨areaIndex (0,2,8),true,(200477/500000)⟩,
   ⟨areaIndex (3,5,6),true,(32267/125000)⟩, ⟨areaIndex (0,4,6),true,(50737/500000)⟩, ⟨areaIndex (0,4,8),true,(154289/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[90, 109, 30, 19, 137, 4, 63],⟨areaIndex (4,6,9),true,(228599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[90, 103, 12, 141, 30, 128, 21],⟨areaIndex (1,7,8),true,(118109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[86, 69, 129, 19, 30, 10, 142],⟨areaIndex (0,7,8),true,(71217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[30, 109, 1, 20, 129, 19, 98],⟨areaIndex (4,5,7),true,(104191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[79, 6, 116, 71, 113, 13, 101],⟨areaIndex (5,6,7),true,(111299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[80, 107, 10, 120, 158, 157, 156],⟨areaIndex (0,1,8),true,(129999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[81, 108, 11, 121, 90, 89],⟨areaIndex (1,2,8),false,(656239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[80, 22, 113, 119, 151, 15],⟨areaIndex (0,2,7),true,(174377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[81, 23, 114, 120, 140, 14],⟨areaIndex (1,2,7),true,(141231/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 6, 115],⟨areaIndex (0,2,8),true,(409811/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 8, 116],⟨areaIndex (1,2,8),true,(17617/50000)⟩⟩, .regular ⟨.polynomial 34,[136, 133, 11],⟨areaIndex (1,4,7),true,(306793/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(306793/1000000)⟩, ⟨areaIndex (1,2,8),true,(17617/50000)⟩, ⟨areaIndex (0,2,8),true,(409811/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(141231/1000000)⟩, ⟨areaIndex (0,2,7),true,(174377/1000000)⟩, ⟨areaIndex (1,2,8),false,(656239/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(129999/1000000)⟩, ⟨areaIndex (5,6,7),true,(111299/1000000)⟩, ⟨areaIndex (4,5,7),true,(104191/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(71217/500000)⟩, ⟨areaIndex (1,7,8),true,(118109/1000000)⟩, ⟨areaIndex (4,6,9),true,(228599/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[156, 147, 4, 22, 37],⟨areaIndex (0,2,6),true,(14051/125000)⟩⟩, .regular ⟨.polynomial 1,[157, 119, 3, 125, 86],⟨areaIndex (0,2,7),true,(17599/100000)⟩⟩,
   .regular ⟨.polynomial 2,[146, 120, 3, 126, 87],⟨areaIndex (1,2,7),true,(71071/500000)⟩⟩, .regular ⟨.polynomial 36,[159, 110, 154, 20, 102],⟨areaIndex (2,4,5),true,(146179/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[128, 81, 122, 145, 21, 143, 100],⟨areaIndex (4,7,8),true,(15811/100000)⟩⟩, .regular ⟨.polynomial 15,[29, 82, 123, 145, 20, 144, 101],⟨areaIndex (5,7,8),true,(169427/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 132, 111, 135, 81, 85, 58],⟨areaIndex (4,7,9),true,(12987/125000)⟩⟩, .regular ⟨.polynomial 20,[123, 4, 145, 86, 147, 131, 99],⟨areaIndex (2,5,7),true,(113043/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[164, 121, 25, 161, 10, 124, 60],⟨areaIndex (0,4,8),true,(314733/1000000)⟩⟩, .regular ⟨.polynomial 37,[171, 20, 157, 146, 167, 118, 97],⟨areaIndex (0,4,6),true,(20527/200000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 19, 128],⟨areaIndex (0,2,8),true,(12857/31250)⟩⟩, .regular ⟨.polynomial 39,[1, 158, 23],⟨areaIndex (0,4,7),true,(79107/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(79107/250000)⟩, ⟨areaIndex (0,2,8),true,(12857/31250)⟩, ⟨areaIndex (0,4,6),true,(20527/200000)⟩,
   ⟨areaIndex (0,4,8),true,(314733/1000000)⟩, ⟨areaIndex (2,5,7),true,(113043/1000000)⟩, ⟨areaIndex (4,7,9),true,(12987/125000)⟩,
   ⟨areaIndex (5,7,8),true,(169427/1000000)⟩, ⟨areaIndex (4,7,8),true,(15811/100000)⟩, ⟨areaIndex (2,4,5),true,(146179/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(71071/500000)⟩, ⟨areaIndex (0,2,7),true,(17599/100000)⟩, ⟨areaIndex (0,2,6),true,(14051/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[9, 22, 130],⟨areaIndex (1,2,8),true,(353251/1000000)⟩⟩, .regular ⟨.polynomial 27,[137, 131, 8],⟨areaIndex (2,4,8),true,(34411/100000)⟩⟩,
   .regular ⟨.polynomial 28,[138, 131, 7],⟨areaIndex (2,4,9),true,(36237/125000)⟩⟩, .regular ⟨.polynomial 29,[7, 133, 9],⟨areaIndex (2,5,8),true,(37547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[118, 137, 58, 15, 4, 140, 24],⟨areaIndex (4,6,7),true,(60757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[119, 138, 59, 16, 166, 2, 92],⟨areaIndex (4,6,9),true,(11431/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[119, 132, 9, 170, 59, 157, 18],⟨areaIndex (1,7,8),true,(23699/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[115, 98, 158, 16, 25, 8, 171],⟨areaIndex (0,7,8),true,(18001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[25, 138, 1, 17, 158, 16, 127],⟨areaIndex (4,5,7),true,(13057/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[108, 135, 7, 148, 186, 185, 184],⟨areaIndex (0,1,8),true,(130101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[109, 136, 8, 149, 118, 117],⟨areaIndex (1,2,8),false,(32807/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[108, 18, 141, 147, 179, 12],⟨areaIndex (0,2,7),true,(44071/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(44071/250000)⟩, ⟨areaIndex (1,2,8),false,(32807/50000)⟩, ⟨areaIndex (0,1,8),true,(130101/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(13057/125000)⟩, ⟨areaIndex (0,7,8),true,(18001/125000)⟩, ⟨areaIndex (1,7,8),true,(23699/200000)⟩,
   ⟨areaIndex (4,6,9),true,(11431/50000)⟩, ⟨areaIndex (4,6,7),true,(60757/500000)⟩, ⟨areaIndex (2,5,8),true,(37547/100000)⟩,
   ⟨areaIndex (2,4,9),true,(36237/125000)⟩, ⟨areaIndex (2,4,8),true,(34411/100000)⟩, ⟨areaIndex (1,2,8),true,(353251/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[109, 19, 142, 148, 168, 11],⟨areaIndex (1,2,7),true,(35577/250000)⟩⟩, .regular ⟨.polynomial 32,[1, 5, 143],⟨areaIndex (0,2,8),true,(103323/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 7, 144],⟨areaIndex (1,2,8),true,(353803/1000000)⟩⟩, .regular ⟨.polynomial 34,[164, 161, 10],⟨areaIndex (1,4,7),true,(153757/500000)⟩⟩,
   .regular ⟨.polynomial 35,[184, 175, 4, 18, 65],⟨areaIndex (0,2,6),true,(113053/1000000)⟩⟩, .regular ⟨.polynomial 1,[185, 147, 3, 153, 114],⟨areaIndex (0,2,7),true,(11039/62500)⟩⟩,
   .regular ⟨.polynomial 2,[174, 148, 3, 154, 115],⟨areaIndex (1,2,7),true,(17801/125000)⟩⟩, .regular ⟨.polynomial 36,[187, 138, 182, 17, 130],⟨areaIndex (2,4,5),true,(18293/125000)⟩⟩,
   .regular ⟨.polynomial 14,[156, 109, 150, 173, 18, 171, 128],⟨areaIndex (4,7,8),true,(79123/500000)⟩⟩, .regular ⟨.polynomial 15,[25, 110, 151, 173, 17, 172, 129],⟨areaIndex (5,7,8),true,(169741/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 160, 139, 163, 109, 113, 86],⟨areaIndex (4,7,9),true,(103923/1000000)⟩⟩, .regular ⟨.polynomial 20,[151, 4, 173, 114, 175, 159, 127],⟨areaIndex (2,5,7),true,(113071/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(113071/1000000)⟩, ⟨areaIndex (4,7,9),true,(103923/1000000)⟩, ⟨areaIndex (5,7,8),true,(169741/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(79123/500000)⟩, ⟨areaIndex (2,4,5),true,(18293/125000)⟩, ⟨areaIndex (1,2,7),true,(17801/125000)⟩,
   ⟨areaIndex (0,2,7),true,(11039/62500)⟩, ⟨areaIndex (0,2,6),true,(113053/1000000)⟩, ⟨areaIndex (1,4,7),true,(153757/500000)⟩,
   ⟨areaIndex (1,2,8),true,(353803/1000000)⟩, ⟨areaIndex (0,2,8),true,(103323/250000)⟩, ⟨areaIndex (1,2,7),true,(35577/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[192, 149, 22, 189, 10, 152, 88],⟨areaIndex (0,4,8),true,(19733/62500)⟩⟩, .regular ⟨.polynomial 37,[199, 19, 185, 174, 195, 146, 125],⟨areaIndex (0,4,6),true,(102637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 18, 156],⟨areaIndex (0,2,8),true,(6463/15625)⟩⟩, .regular ⟨.polynomial 39,[1, 186, 22],⟨areaIndex (0,4,7),true,(317151/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 21, 158],⟨areaIndex (1,2,8),true,(353903/1000000)⟩⟩, .regular ⟨.polynomial 27,[165, 159, 8],⟨areaIndex (2,4,8),true,(172123/500000)⟩⟩,
   .regular ⟨.polynomial 28,[166, 159, 7],⟨areaIndex (2,4,9),true,(289923/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 161, 9],⟨areaIndex (2,5,8),true,(93953/250000)⟩⟩,
   .regular ⟨.polynomial 30,[158, 155, 11],⟨areaIndex (3,4,7),true,(172123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[147, 166, 87, 16, 5, 169, 24],⟨areaIndex (4,6,7),true,(121649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[148, 167, 88, 17, 195, 3, 121],⟨areaIndex (4,6,9),true,(1829/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[148, 161, 10, 199, 88, 186, 19],⟨areaIndex (1,7,8),true,(118577/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(118577/1000000)⟩, ⟨areaIndex (4,6,9),true,(1829/8000)⟩, ⟨areaIndex (4,6,7),true,(121649/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(172123/500000)⟩, ⟨areaIndex (2,5,8),true,(93953/250000)⟩, ⟨areaIndex (2,4,9),true,(289923/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(172123/500000)⟩, ⟨areaIndex (1,2,8),true,(353903/1000000)⟩, ⟨areaIndex (0,4,7),true,(317151/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(6463/15625)⟩, ⟨areaIndex (0,4,6),true,(102637/1000000)⟩, ⟨areaIndex (0,4,8),true,(19733/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[144, 127, 187, 17, 26, 9, 200],⟨areaIndex (0,7,8),true,(144327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 167, 1, 18, 187, 17, 156],⟨areaIndex (4,5,7),true,(52247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[137, 164, 8, 177, 215, 214, 213],⟨areaIndex (0,1,8),true,(26023/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[138, 165, 9, 178, 147, 146],⟨areaIndex (1,2,8),false,(656127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[137, 19, 170, 176, 208, 13],⟨areaIndex (0,2,7),true,(88343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[138, 20, 171, 177, 197, 12],⟨areaIndex (1,2,7),true,(142427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[138, 20, 172, 18, 156, 151],⟨areaIndex (0,5,7),false,(1001/1600)⟩⟩, .regular ⟨.polynomial 32,[2, 6, 173],⟨areaIndex (0,2,8),true,(414013/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 8, 174],⟨areaIndex (1,2,8),true,(88501/250000)⟩⟩, .regular ⟨.polynomial 34,[194, 191, 11],⟨areaIndex (1,4,7),true,(307649/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[214, 205, 5, 20, 95],⟨areaIndex (0,2,6),true,(707/6250)⟩⟩, .regular ⟨.polynomial 40,[101, 205, 207, 206, 4],⟨areaIndex (0,6,9),true,(126283/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(126283/1000000)⟩, ⟨areaIndex (0,2,6),true,(707/6250)⟩, ⟨areaIndex (1,4,7),true,(307649/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(88501/250000)⟩, ⟨areaIndex (0,2,8),true,(414013/1000000)⟩, ⟨areaIndex (0,5,7),false,(1001/1600)⟩,
   ⟨areaIndex (1,2,7),true,(142427/1000000)⟩, ⟨areaIndex (0,2,7),true,(88343/500000)⟩, ⟨areaIndex (1,2,8),false,(656127/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(26023/200000)⟩, ⟨areaIndex (4,5,7),true,(52247/500000)⟩, ⟨areaIndex (0,7,8),true,(144327/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[216, 178, 4, 184, 145],⟨areaIndex (0,2,7),true,(35351/200000)⟩⟩, .regular ⟨.polynomial 2,[205, 179, 4, 185, 146],⟨areaIndex (1,2,7),true,(28489/200000)⟩⟩,
   .regular ⟨.polynomial 36,[218, 169, 213, 20, 161],⟨areaIndex (2,4,5),true,(73183/500000)⟩⟩, .regular ⟨.polynomial 14,[187, 140, 181, 204, 21, 202, 159],⟨areaIndex (4,7,8),true,(19783/125000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 141, 182, 204, 20, 203, 160],⟨areaIndex (5,7,8),true,(169791/1000000)⟩⟩, .regular ⟨.polynomial 20,[181, 3, 203, 144, 205, 189, 157],⟨areaIndex (2,5,7),true,(4523/40000)⟩⟩,
   .regular ⟨.polynomial 21,[222, 179, 24, 219, 10, 182, 118],⟨areaIndex (0,4,8),true,(315887/1000000)⟩⟩, .regular ⟨.polynomial 22,[232, 22, 223, 206, 230, 146, 162],⟨areaIndex (0,3,7),true,(129403/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[230, 21, 216, 205, 226, 177, 156],⟨areaIndex (0,4,6),true,(51319/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 20, 187],⟨areaIndex (0,2,8),true,(207041/500000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 216, 105],⟨areaIndex (0,3,9),true,(43763/125000)⟩⟩, .regular ⟨.polynomial 39,[2, 218, 25],⟨areaIndex (0,4,7),true,(317287/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(317287/1000000)⟩, ⟨areaIndex (0,3,9),true,(43763/125000)⟩, ⟨areaIndex (0,2,8),true,(207041/500000)⟩,
   ⟨areaIndex (0,4,6),true,(51319/500000)⟩, ⟨areaIndex (0,3,7),true,(129403/1000000)⟩, ⟨areaIndex (0,4,8),true,(315887/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4523/40000)⟩, ⟨areaIndex (5,7,8),true,(169791/1000000)⟩, ⟨areaIndex (4,7,8),true,(19783/125000)⟩,
   ⟨areaIndex (2,4,5),true,(73183/500000)⟩, ⟨areaIndex (1,2,7),true,(28489/200000)⟩, ⟨areaIndex (0,2,7),true,(35351/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[10, 24, 190],⟨areaIndex (1,2,8),true,(177011/500000)⟩⟩, .regular ⟨.polynomial 27,[197, 191, 9],⟨areaIndex (2,4,8),true,(43033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[176, 195, 116, 15, 2, 198, 24],⟨areaIndex (4,6,7),true,(15209/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[176, 189, 8, 227, 116, 214, 17],⟨areaIndex (1,7,8),true,(1853/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[21, 83, 223, 118, 5, 188, 111],⟨areaIndex (3,6,9),true,(195811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[173, 156, 216, 15, 26, 7, 229],⟨areaIndex (0,7,8),true,(14439/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 196, 2, 16, 216, 15, 185],⟨areaIndex (4,5,7),true,(209/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[166, 193, 5, 206, 244, 243, 242],⟨areaIndex (0,1,8),true,(130117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[165, 16, 198, 204, 236, 10],⟨areaIndex (0,2,7),true,(2762/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[166, 17, 199, 205, 225, 8],⟨areaIndex (1,2,7),true,(8903/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[166, 17, 200, 16, 184, 179],⟨areaIndex (0,5,7),false,(78203/125000)⟩⟩, .regular ⟨.polynomial 32,[2, 5, 201],⟨areaIndex (0,2,8),true,(207079/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(207079/500000)⟩, ⟨areaIndex (0,5,7),false,(78203/125000)⟩, ⟨areaIndex (1,2,7),true,(8903/62500)⟩,
   ⟨areaIndex (0,2,7),true,(2762/15625)⟩, ⟨areaIndex (0,1,8),true,(130117/1000000)⟩, ⟨areaIndex (4,5,7),true,(209/2000)⟩,
   ⟨areaIndex (0,7,8),true,(14439/100000)⟩, ⟨areaIndex (3,6,9),true,(195811/1000000)⟩, ⟨areaIndex (1,7,8),true,(1853/15625)⟩,
   ⟨areaIndex (4,6,7),true,(15209/125000)⟩, ⟨areaIndex (2,4,8),true,(43033/125000)⟩, ⟨areaIndex (1,2,8),true,(177011/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[15, 231, 9],⟨areaIndex (0,4,7),true,(31731/100000)⟩⟩, .regular ⟨.polynomial 43,[2, 232, 92],⟨areaIndex (0,5,6),false,(16853/40000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 10, 204],⟨areaIndex (1,2,8),true,(8851/25000)⟩⟩, .regular ⟨.polynomial 34,[224, 221, 12],⟨areaIndex (1,4,7),true,(38459/125000)⟩⟩,
   .regular ⟨.polynomial 35,[244, 235, 7, 19, 125],⟨areaIndex (0,2,6),true,(56567/500000)⟩⟩, .regular ⟨.polynomial 1,[245, 207, 5, 213, 174],⟨areaIndex (0,2,7),true,(88391/500000)⟩⟩,
   .regular ⟨.polynomial 2,[234, 208, 3, 214, 175],⟨areaIndex (1,2,7),true,(35613/250000)⟩⟩, .regular ⟨.polynomial 14,[215, 168, 209, 232, 17, 230, 187],⟨areaIndex (4,7,8),true,(158267/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[248, 205, 18, 245, 8, 208, 144],⟨areaIndex (0,4,8),true,(157957/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 15, 211],⟨areaIndex (0,2,8),true,(103543/250000)⟩⟩,
   .regular ⟨.polynomial 27,[218, 212, 2],⟨areaIndex (2,4,8),true,(344267/1000000)⟩⟩, .regular ⟨.polynomial 30,[209, 206, 3],⟨areaIndex (3,4,7),true,(344267/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(344267/1000000)⟩, ⟨areaIndex (2,4,8),true,(344267/1000000)⟩, ⟨areaIndex (0,2,8),true,(103543/250000)⟩,
   ⟨areaIndex (0,4,8),true,(157957/500000)⟩, ⟨areaIndex (4,7,8),true,(158267/1000000)⟩, ⟨areaIndex (1,2,7),true,(35613/250000)⟩,
   ⟨areaIndex (0,2,7),true,(88391/500000)⟩, ⟨areaIndex (0,2,6),true,(56567/500000)⟩, ⟨areaIndex (1,4,7),true,(38459/125000)⟩,
   ⟨areaIndex (1,2,8),true,(8851/25000)⟩, ⟨areaIndex (0,5,6),false,(16853/40000)⟩, ⟨areaIndex (0,4,7),true,(31731/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[198, 217, 138, 7, 11, 220, 17],⟨areaIndex (4,6,7),true,(30419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[199, 218, 139, 8, 4, 2, 204],⟨areaIndex (4,6,8),true,(17039/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[199, 212, 5, 250, 139, 237, 10],⟨areaIndex (1,7,8),true,(23719/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,2, false⟩,[136, 2, 246, 30, 264, 243, 8],⟨areaIndex (1,2,6),true,(18957/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[137, 3, 247, 31, 258, 235, 231],⟨areaIndex (1,6,9),true,(36987/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[197, 180, 240, 10, 21, 7, 253],⟨areaIndex (0,7,8),true,(144403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[192, 4, 235, 239, 241, 6, 213],⟨areaIndex (3,6,7),true,(132063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[188, 11, 221, 227, 259, 9],⟨areaIndex (0,2,7),true,(11049/62500)⟩⟩,
   .regular ⟨.polynomial 32,[0, 2, 222],⟨areaIndex (0,2,8),true,(414187/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 6, 223],⟨areaIndex (1,2,8),true,(354047/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[185, 226, 3],⟨areaIndex (2,3,6),true,(381457/1000000)⟩⟩, .regular ⟨.polynomial 1,[263, 225, 2, 231, 192],⟨areaIndex (0,2,7),true,(176787/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(176787/1000000)⟩, ⟨areaIndex (2,3,6),true,(381457/1000000)⟩, ⟨areaIndex (1,2,8),true,(354047/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(414187/1000000)⟩, ⟨areaIndex (0,2,7),true,(11049/62500)⟩, ⟨areaIndex (3,6,7),true,(132063/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(144403/1000000)⟩, ⟨areaIndex (1,6,9),true,(36987/200000)⟩, ⟨areaIndex (1,2,6),true,(18957/125000)⟩,
   ⟨areaIndex (1,7,8),true,(23719/200000)⟩, ⟨areaIndex (4,6,8),true,(17039/100000)⟩, ⟨areaIndex (4,6,7),true,(30419/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 2,[252, 226, 2, 232, 193],⟨areaIndex (1,2,7),true,(142453/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 7, 227],⟨areaIndex (0,2,8),true,(41419/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[206, 189, 249, 1, 30, 0, 262],⟨areaIndex (0,7,8),true,(28881/200000)⟩⟩, .regular ⟨.polynomial 32,[3, 0, 229],⟨areaIndex (0,2,8),true,(25887/62500)⟩⟩,
   .regular ⟨.polynomial 1,[268, 230, 0, 236, 197],⟨areaIndex (0,2,7),true,(44197/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(44197/250000)⟩, ⟨areaIndex (0,2,8),true,(25887/62500)⟩, ⟨areaIndex (0,7,8),true,(28881/200000)⟩,
   ⟨areaIndex (0,2,8),true,(41419/100000)⟩, ⟨areaIndex (1,2,7),true,(142453/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(44197/250000)⟩, ⟨areaIndex (0,5,6),true,(77763/500000)⟩, ⟨areaIndex (0,5,6),false,(16853/40000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(126283/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(18957/125000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,6,9),true,(36987/200000)⟩, ⟨areaIndex (2,3,6),true,(381457/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(4271/15625)⟩, ⟨areaIndex (3,6,9),true,(195811/1000000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlStage0
