module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1499/12500),(937383/4000000)), ((26521/250000),(16637/62500)), ((1388479/2000000),(881577/1000000)), ((10314/15625),(907/1000)), ((26521/250000),(16637/62500)), ((5087/6250),(498283/500000)), ((49771/250000),(496267/1000000)), ((275897/1000000),(333011/500000)), ((239207/500000),(363059/500000)), ((55419/250000),(525073/1000000)), ((268983/500000),(352143/500000)), ((568251/1000000),(425517/500000)), ((837201/1000000),(1)), ((1499/12500),(680741/2000000))]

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,3,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,6,8) false,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(510586827787/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(1678435077/2000000000)⟩, ⟨areaIndex (1,3,5),false,(123383060057/125000000000)⟩,
   ⟨areaIndex (1,3,4),false,(223479/250000)⟩, ⟨areaIndex (1,2,8),false,(329985454881/500000000000)⟩, ⟨areaIndex (1,2,5),false,(386414978519/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(775493/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,8),false,(143066819269/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(438323/500000)⟩, ⟨areaIndex (0,3,4),false,(12855874519/15625000000)⟩, ⟨areaIndex (0,2,5),false,(386415475371/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(2019450077/2500000000)⟩, ⟨areaIndex (0,2,3),false,(3309369063009/4000000000000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(329273068771/2000000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(26521/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(45863/62500)⟩,
   ⟨areaIndex (1,2,7),true,(9488785761/100000000000)⟩, ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (1,2,3),true,(882976383/3125000000)⟩,
   ⟨areaIndex (0,5,8),true,(623582481951/2000000000000)⟩, ⟨areaIndex (0,5,6),true,(115383959987/1000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(572608415283/1600000000000)⟩,
   ⟨areaIndex (0,2,4),true,(4451262065887/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(61866439519/125000000000)⟩, ⟨areaIndex (0,1,8),true,(28018407131/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(26521/250000)⟩, ⟨areaIndex (0,1,3),true,(2769125481/15625000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (510586827787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123383060057/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (143066819269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (438323/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (329273068771/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (45863/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (9488785761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (623582481951/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (115383959987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,2,8) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 4 5 6

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 4 5 6

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 6 1 2 3 4

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 3 6

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 4 0 2 5 6

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 6 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 6 0 2 3 4

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,5,6,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[(0,3,4),(3,4,7)]), ((-105741/100000),[(0,3,4)]), ((-105741/100000),[(0,4,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 0 1 7 3 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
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

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,4,7) 6

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 6 1 2 3 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 5 0 2 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 7 0 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 30, 22],⟨areaIndex (1,2,8),true,(280887/1000000)⟩⟩, .regular ⟨.polynomial 1,[49, 23, 48, 27, 1],⟨areaIndex (0,2,7),true,(166531/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 24, 1, 28, 2],⟨areaIndex (1,2,7),true,(129127/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 25, 30, 29, 3],⟨areaIndex (2,3,7),true,(78197/500000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 24, 50, 38, 7],⟨areaIndex (0,3,7),true,(63757/500000)⟩⟩, .regular ⟨.polynomial 5,[60, 24, 48, 40, 15],⟨areaIndex (1,3,8),true,(4119/40000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 27, 48, 35, 16],⟨areaIndex (2,4,5),true,(17667/125000)⟩⟩, .regular ⟨.polynomial 7,[40, 51, 23, 62, 39, 52, 17],⟨areaIndex (1,5,6),true,(110467/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 52, 24, 57, 32, 54, 17],⟨areaIndex (2,4,6),true,(70561/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 50, 38, 61, 46, 53, 12],⟨areaIndex (0,2,6),true,(146129/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 4, 32, 45, 35, 44, 17],⟨areaIndex (4,7,8),true,(149521/1000000)⟩⟩, .regular ⟨.polynomial 11,[66, 2, 55, 48, 63, 40, 23],⟨areaIndex (1,3,6),true,(160143/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(160143/1000000)⟩, ⟨areaIndex (4,7,8),true,(149521/1000000)⟩, ⟨areaIndex (0,2,6),true,(146129/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(70561/500000)⟩, ⟨areaIndex (1,5,6),true,(110467/1000000)⟩, ⟨areaIndex (2,4,5),true,(17667/125000)⟩,
   ⟨areaIndex (1,3,8),true,(4119/40000)⟩, ⟨areaIndex (0,3,7),true,(63757/500000)⟩, ⟨areaIndex (2,3,7),true,(78197/500000)⟩,
   ⟨areaIndex (1,2,7),true,(129127/1000000)⟩, ⟨areaIndex (0,2,7),true,(166531/1000000)⟩, ⟨areaIndex (1,2,8),true,(280887/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 37, 29, 60, 55, 38, 13],⟨areaIndex (0,7,8),true,(57179/500000)⟩⟩, .regular ⟨.polynomial 13,[37, 59, 53, 42, 3, 34, 24],⟨areaIndex (3,4,6),true,(25589/125000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 30, 59, 46, 67, 0, 16],⟨areaIndex (0,4,6),true,(101373/1000000)⟩⟩, .regular ⟨.polynomial 15,[64, 31, 44, 55, 61, 39, 27],⟨areaIndex (3,5,6),true,(236013/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 3, 38],⟨areaIndex (0,2,8),true,(373889/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 51, 13],⟨areaIndex (1,2,3),true,(378521/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 48, 40],⟨areaIndex (1,2,8),true,(315127/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 50, 33],⟨areaIndex (1,5,7),true,(296467/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 16, 46],⟨areaIndex (3,4,7),false,(9216/15625)⟩⟩, .regular ⟨.polynomial 21,[47, 43, 10],⟨areaIndex (2,4,8),true,(335521/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 39, 11],⟨areaIndex (3,4,7),true,(335521/1000000)⟩⟩, .support 23 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (105741/100000)⟩ [69, 2] ⟨areaIndex (0,4,7),true,(153443/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(153443/500000)⟩, ⟨areaIndex (3,4,7),true,(335521/1000000)⟩, ⟨areaIndex (2,4,8),true,(335521/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(9216/15625)⟩, ⟨areaIndex (1,5,7),true,(296467/1000000)⟩, ⟨areaIndex (1,2,8),true,(315127/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(378521/1000000)⟩, ⟨areaIndex (0,2,8),true,(373889/1000000)⟩, ⟨areaIndex (3,5,6),true,(236013/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(101373/1000000)⟩, ⟨areaIndex (3,4,6),true,(25589/125000)⟩, ⟨areaIndex (0,7,8),true,(57179/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6],⟨areaIndex (1,2,5),true,(378521/1000000)⟩⟩, .regular ⟨.polynomial 25,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[39, 22, 21, 24, 68, 19, 47],⟨areaIndex (4,5,7),true,(100449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[38, 51, 67, 17, 73, 56, 48],⟨areaIndex (3,4,6),true,(255051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[39, 52, 68, 18, 4, 54, 1],⟨areaIndex (4,6,7),true,(60073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[39, 1, 14, 73, 85, 11, 66],⟨areaIndex (1,2,6),true,(166049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[39, 14, 70, 74, 81, 64, 10],⟨areaIndex (1,6,7),true,(22917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[40, 49, 70, 74, 82, 65, 11],⟨areaIndex (1,7,8),true,(22917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[39, 28, 66, 29, 82, 15, 75],⟨areaIndex (0,7,8),true,(134939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[38, 57, 25, 3, 68, 62, 54],⟨areaIndex (3,4,6),true,(128009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[38, 56, 2, 31, 67, 27, 49],⟨areaIndex (4,5,7),true,(20647/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[38, 1, 67, 23, 88, 80, 77],⟨areaIndex (0,5,6),true,(77763/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(77763/500000)⟩, ⟨areaIndex (4,5,7),true,(20647/200000)⟩, ⟨areaIndex (3,4,6),true,(128009/500000)⟩,
   ⟨areaIndex (0,7,8),true,(134939/1000000)⟩, ⟨areaIndex (1,7,8),true,(22917/200000)⟩, ⟨areaIndex (1,6,7),true,(22917/200000)⟩,
   ⟨areaIndex (1,2,6),true,(166049/1000000)⟩, ⟨areaIndex (4,6,7),true,(60073/500000)⟩, ⟨areaIndex (3,4,6),true,(255051/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(100449/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(378521/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[37, 13, 62, 32, 92, 91, 90],⟨areaIndex (0,1,7),true,(104771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[38, 56, 15, 64, 93, 92, 91],⟨areaIndex (0,1,8),true,(129239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[39, 57, 16, 65, 45, 44],⟨areaIndex (1,2,8),false,(328487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[39, 28, 61, 65, 87, 22],⟨areaIndex (0,2,7),true,(169447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[40, 29, 62, 66, 77, 21],⟨areaIndex (1,2,7),true,(33841/250000)⟩⟩, .regular ⟨.polynomial 26,[1, 8, 63],⟨areaIndex (0,2,8),true,(198693/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 76, 38],⟨areaIndex (1,2,3),true,(192379/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 11, 65],⟨areaIndex (1,2,8),true,(342949/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 13, 15],⟨areaIndex (1,4,7),true,(327731/1000000)⟩⟩, .regular ⟨.polynomial 1,[93, 67, 3, 71, 45],⟨areaIndex (0,2,7),true,(173727/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[83, 68, 2, 72, 46],⟨areaIndex (1,2,7),true,(140431/1000000)⟩⟩, .regular ⟨.polynomial 29,[95, 62, 89, 25, 55],⟨areaIndex (2,4,5),true,(36237/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(36237/250000)⟩, ⟨areaIndex (1,2,7),true,(140431/1000000)⟩, ⟨areaIndex (0,2,7),true,(173727/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(327731/1000000)⟩, ⟨areaIndex (1,2,8),true,(342949/1000000)⟩, ⟨areaIndex (1,2,3),true,(192379/500000)⟩,
   ⟨areaIndex (0,2,8),true,(198693/500000)⟩, ⟨areaIndex (1,2,7),true,(33841/250000)⟩, ⟨areaIndex (0,2,7),true,(169447/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(328487/500000)⟩, ⟨areaIndex (0,1,8),true,(129239/1000000)⟩, ⟨areaIndex (0,1,7),true,(104771/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[5, 12, 76, 100, 23, 92, 50],⟨areaIndex (0,2,6),true,(6467/40000)⟩⟩, .regular ⟨.polynomial 10,[75, 43, 71, 84, 27, 83, 56],⟨areaIndex (4,7,8),true,(31419/200000)⟩⟩,
   .regular ⟨.polynomial 31,[98, 68, 28, 95, 8, 71, 24],⟨areaIndex (0,4,8),true,(14181/40000)⟩⟩, .regular ⟨.polynomial 14,[106, 67, 96, 83, 104, 17, 53],⟨areaIndex (0,4,6),true,(106207/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[101, 68, 81, 16, 98, 76, 64],⟨areaIndex (3,5,6),true,(270501/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 20, 75],⟨areaIndex (0,2,8),true,(200833/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 88, 50],⟨areaIndex (1,2,3),true,(15593/40000)⟩⟩, .regular ⟨.polynomial 18,[8, 23, 77],⟨areaIndex (1,2,8),true,(21751/62500)⟩⟩,
   .regular ⟨.polynomial 21,[82, 78, 6],⟨areaIndex (2,4,8),true,(68619/200000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(15593/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[69, 82, 22, 9, 104, 87, 79],⟨areaIndex (3,4,6),true,(71567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[69, 0, 7, 103, 22, 93, 14],⟨areaIndex (1,6,7),true,(123627/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(123627/1000000)⟩, ⟨areaIndex (3,4,6),true,(71567/250000)⟩, ⟨areaIndex (1,2,5),true,(15593/40000)⟩,
   ⟨areaIndex (2,4,8),true,(68619/200000)⟩, ⟨areaIndex (1,2,8),true,(21751/62500)⟩, ⟨areaIndex (1,2,3),true,(15593/40000)⟩,
   ⟨areaIndex (0,2,8),true,(200833/500000)⟩, ⟨areaIndex (3,5,6),true,(270501/1000000)⟩, ⟨areaIndex (0,4,6),true,(106207/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(14181/40000)⟩, ⟨areaIndex (4,7,8),true,(31419/200000)⟩, ⟨areaIndex (0,2,6),true,(6467/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[70, 79, 9, 103, 23, 94, 15],⟨areaIndex (1,7,8),true,(60431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[70, 8, 25, 105, 117, 6, 3],⟨areaIndex (1,2,6),true,(44287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[69, 58, 96, 15, 24, 8, 105],⟨areaIndex (0,7,8),true,(142529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[68, 87, 55, 1, 18, 89, 28],⟨areaIndex (4,6,7),true,(15449/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[25, 86, 3, 17, 97, 16, 79],⟨areaIndex (4,5,7),true,(13051/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[66, 84, 8, 92, 121, 120, 119],⟨areaIndex (0,1,8),true,(129999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[67, 85, 9, 93, 73, 72],⟨areaIndex (1,2,8),false,(656239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[67, 17, 89, 93, 115, 13],⟨areaIndex (0,2,7),true,(87253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[68, 18, 90, 94, 105, 12],⟨areaIndex (1,2,7),true,(70677/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 6, 91],⟨areaIndex (0,2,8),true,(82007/200000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 9, 92],⟨areaIndex (1,2,8),true,(22201/62500)⟩⟩, .regular ⟨.polynomial 28,[103, 11, 7],⟨areaIndex (1,4,7),true,(340219/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(340219/1000000)⟩, ⟨areaIndex (1,2,8),true,(22201/62500)⟩, ⟨areaIndex (0,2,8),true,(82007/200000)⟩,
   ⟨areaIndex (1,2,7),true,(70677/500000)⟩, ⟨areaIndex (0,2,7),true,(87253/500000)⟩, ⟨areaIndex (1,2,8),false,(656239/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(129999/1000000)⟩, ⟨areaIndex (4,5,7),true,(13051/125000)⟩, ⟨areaIndex (4,6,7),true,(15449/125000)⟩,
   ⟨areaIndex (0,7,8),true,(142529/1000000)⟩, ⟨areaIndex (1,2,6),true,(44287/250000)⟩, ⟨areaIndex (1,7,8),true,(60431/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[120, 94, 2, 98, 72],⟨areaIndex (0,2,7),true,(176031/1000000)⟩⟩, .regular ⟨.polynomial 2,[110, 95, 2, 99, 73],⟨areaIndex (1,2,7),true,(71333/500000)⟩⟩,
   .regular ⟨.polynomial 29,[122, 89, 116, 17, 82],⟨areaIndex (2,4,5),true,(146179/1000000)⟩⟩, .regular ⟨.polynomial 10,[101, 69, 97, 110, 18, 109, 82],⟨areaIndex (4,7,8),true,(15811/100000)⟩⟩,
   .regular ⟨.polynomial 32,[122, 98, 95, 3, 119, 102, 84],⟨areaIndex (2,3,7),true,(156503/1000000)⟩⟩, .regular ⟨.polynomial 31,[125, 95, 20, 122, 7, 98, 51],⟨areaIndex (0,4,8),true,(361617/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[133, 94, 123, 110, 131, 19, 80],⟨areaIndex (0,4,6),true,(109057/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 16, 101],⟨areaIndex (0,2,8),true,(10289/25000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 114, 3],⟨areaIndex (1,2,3),true,(392169/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 20, 103],⟨areaIndex (1,2,8),true,(22283/62500)⟩⟩,
   .regular ⟨.polynomial 21,[108, 104, 6],⟨areaIndex (2,4,8),true,(34411/100000)⟩⟩, .regular ⟨.polynomial 22,[102, 100, 7],⟨areaIndex (3,4,7),true,(34411/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(34411/100000)⟩, ⟨areaIndex (2,4,8),true,(34411/100000)⟩, ⟨areaIndex (1,2,8),true,(22283/62500)⟩,
   ⟨areaIndex (1,2,3),true,(392169/1000000)⟩, ⟨areaIndex (0,2,8),true,(10289/25000)⟩, ⟨areaIndex (0,4,6),true,(109057/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(361617/1000000)⟩, ⟨areaIndex (2,3,7),true,(156503/1000000)⟩, ⟨areaIndex (4,7,8),true,(15811/100000)⟩,
   ⟨areaIndex (2,4,5),true,(146179/1000000)⟩, ⟨areaIndex (1,2,7),true,(71333/500000)⟩, ⟨areaIndex (0,2,7),true,(176031/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(392169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[95, 26, 6, 129, 48, 119, 13],⟨areaIndex (1,6,7),true,(125039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[96, 105, 8, 129, 49, 120, 14],⟨areaIndex (1,7,8),true,(61137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[96, 34, 51, 131, 143, 6, 2],⟨areaIndex (1,2,6),true,(177813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 11, 122, 14, 22, 8, 131],⟨areaIndex (0,7,8),true,(4501/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[94, 113, 81, 1, 17, 115, 24],⟨areaIndex (4,6,7),true,(62687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 112, 3, 16, 123, 15, 105],⟨areaIndex (4,5,7),true,(52381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[92, 7, 117, 14, 147, 146, 145],⟨areaIndex (0,1,7),true,(104773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[93, 111, 9, 119, 148, 147, 146],⟨areaIndex (0,1,8),true,(130101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[93, 17, 115, 119, 141, 13],⟨areaIndex (0,2,7),true,(44077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[94, 18, 116, 120, 131, 12],⟨areaIndex (1,2,7),true,(28581/200000)⟩⟩, .regular ⟨.polynomial 26,[1, 6, 117],⟨areaIndex (0,2,8),true,(20667/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(20667/50000)⟩, ⟨areaIndex (1,2,7),true,(28581/200000)⟩, ⟨areaIndex (0,2,7),true,(44077/250000)⟩,
   ⟨areaIndex (0,1,8),true,(130101/1000000)⟩, ⟨areaIndex (0,1,7),true,(104773/1000000)⟩, ⟨areaIndex (4,5,7),true,(52381/500000)⟩,
   ⟨areaIndex (4,6,7),true,(62687/500000)⟩, ⟨areaIndex (0,7,8),true,(4501/31250)⟩, ⟨areaIndex (1,2,6),true,(177813/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(61137/500000)⟩, ⟨areaIndex (1,6,7),true,(125039/1000000)⟩, ⟨areaIndex (1,2,5),true,(392169/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[1, 9, 118],⟨areaIndex (1,2,8),true,(358179/1000000)⟩⟩, .regular ⟨.polynomial 28,[129, 11, 7],⟨areaIndex (1,4,7),true,(343413/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[146, 120, 2, 124, 98],⟨areaIndex (0,2,7),true,(176633/1000000)⟩⟩, .regular ⟨.polynomial 2,[136, 121, 2, 125, 99],⟨areaIndex (1,2,7),true,(28641/200000)⟩⟩,
   .regular ⟨.polynomial 10,[126, 94, 122, 135, 17, 134, 107],⟨areaIndex (4,7,8),true,(79123/500000)⟩⟩, .regular ⟨.polynomial 32,[147, 123, 120, 2, 144, 127, 109],⟨areaIndex (2,3,7),true,(156601/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[150, 120, 19, 147, 6, 123, 76],⟨areaIndex (0,4,8),true,(362733/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 14, 125],⟨areaIndex (0,2,8),true,(82733/200000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 138, 2],⟨areaIndex (1,2,3),true,(196403/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 18, 127],⟨areaIndex (1,2,8),true,(358479/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[132, 128, 5],⟨areaIndex (2,4,8),true,(172123/500000)⟩⟩, .regular ⟨.polynomial 22,[126, 124, 6],⟨areaIndex (3,4,7),true,(172123/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(172123/500000)⟩, ⟨areaIndex (2,4,8),true,(172123/500000)⟩, ⟨areaIndex (1,2,8),true,(358479/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(196403/500000)⟩, ⟨areaIndex (0,2,8),true,(82733/200000)⟩, ⟨areaIndex (0,4,8),true,(362733/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(156601/1000000)⟩, ⟨areaIndex (4,7,8),true,(79123/500000)⟩, ⟨areaIndex (1,2,7),true,(28641/200000)⟩,
   ⟨areaIndex (0,2,7),true,(176633/1000000)⟩, ⟨areaIndex (1,4,7),true,(343413/1000000)⟩, ⟨areaIndex (1,2,8),true,(358179/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(196403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[119, 50, 30, 153, 17, 143, 11],⟨areaIndex (1,6,7),true,(627/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[120, 129, 7, 153, 18, 144, 12],⟨areaIndex (1,7,8),true,(24527/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[120, 58, 75, 155, 167, 6, 2],⟨areaIndex (1,2,6),true,(177993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[119, 10, 146, 12, 19, 8, 155],⟨areaIndex (0,7,8),true,(72171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[118, 137, 105, 1, 15, 139, 22],⟨areaIndex (4,6,7),true,(62921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[115, 6, 140, 12, 170, 169, 168],⟨areaIndex (0,1,7),true,(4191/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[116, 134, 8, 142, 171, 170, 169],⟨areaIndex (0,1,8),true,(26023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[116, 15, 138, 142, 164, 12],⟨areaIndex (0,2,7),true,(44173/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[117, 16, 139, 143, 154, 11],⟨areaIndex (1,2,7),true,(7163/50000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 5, 140],⟨areaIndex (0,2,8),true,(207017/500000)⟩⟩, .regular ⟨.polynomial 0,[1, 8, 141],⟨areaIndex (1,2,8),true,(71779/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(71779/200000)⟩, ⟨areaIndex (0,2,8),true,(207017/500000)⟩, ⟨areaIndex (1,2,7),true,(7163/50000)⟩,
   ⟨areaIndex (0,2,7),true,(44173/250000)⟩, ⟨areaIndex (0,1,8),true,(26023/200000)⟩, ⟨areaIndex (0,1,7),true,(4191/40000)⟩,
   ⟨areaIndex (4,6,7),true,(62921/500000)⟩, ⟨areaIndex (0,7,8),true,(72171/500000)⟩, ⟨areaIndex (1,2,6),true,(177993/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24527/200000)⟩, ⟨areaIndex (1,6,7),true,(627/5000)⟩, ⟨areaIndex (1,2,5),true,(196403/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[152, 10, 6],⟨areaIndex (1,4,7),true,(172121/500000)⟩⟩, .regular ⟨.polynomial 1,[169, 143, 2, 147, 121],⟨areaIndex (0,2,7),true,(176759/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[159, 144, 2, 148, 122],⟨areaIndex (1,2,7),true,(17917/125000)⟩⟩, .regular ⟨.polynomial 10,[149, 117, 145, 158, 16, 157, 130],⟨areaIndex (4,7,8),true,(19783/125000)⟩⟩,
   .regular ⟨.polynomial 32,[170, 146, 143, 2, 167, 150, 132],⟨areaIndex (2,3,7),true,(156621/1000000)⟩⟩, .regular ⟨.polynomial 31,[173, 143, 18, 170, 6, 146, 99],⟨areaIndex (0,4,8),true,(90727/250000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 13, 148],⟨areaIndex (0,2,8),true,(414101/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 16, 149],⟨areaIndex (1,2,8),true,(358971/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[154, 150, 4],⟨areaIndex (2,4,8),true,(43033/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[139, 148, 3, 172, 14, 163, 8],⟨areaIndex (1,7,8),true,(122729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[137, 5, 164, 7, 14, 3, 173],⟨areaIndex (0,7,8),true,(28881/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[132, 150, 2, 158, 187, 186, 185],⟨areaIndex (0,1,8),true,(130117/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(130117/1000000)⟩, ⟨areaIndex (0,7,8),true,(28881/200000)⟩, ⟨areaIndex (1,7,8),true,(122729/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(43033/125000)⟩, ⟨areaIndex (1,2,8),true,(358971/1000000)⟩, ⟨areaIndex (0,2,8),true,(414101/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(90727/250000)⟩, ⟨areaIndex (2,3,7),true,(156621/1000000)⟩, ⟨areaIndex (4,7,8),true,(19783/125000)⟩,
   ⟨areaIndex (1,2,7),true,(17917/125000)⟩, ⟨areaIndex (0,2,7),true,(176759/1000000)⟩, ⟨areaIndex (1,4,7),true,(172121/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[132, 8, 154, 158, 180, 5],⟨areaIndex (0,2,7),true,(176771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[133, 9, 155, 159, 170, 5],⟨areaIndex (1,2,7),true,(2867/20000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 3, 156],⟨areaIndex (0,2,8),true,(12943/31250)⟩⟩, .regular ⟨.polynomial 0,[1, 5, 157],⟨areaIndex (1,2,8),true,(359079/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[184, 158, 1, 162, 136],⟨areaIndex (0,2,7),true,(35357/200000)⟩⟩, .regular ⟨.polynomial 2,[174, 159, 1, 163, 137],⟨areaIndex (1,2,7),true,(143369/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[164, 132, 160, 173, 9, 172, 145],⟨areaIndex (4,7,8),true,(158267/1000000)⟩⟩, .regular ⟨.polynomial 32,[185, 161, 158, 2, 182, 165, 147],⟨areaIndex (2,3,7),true,(78313/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 9, 162],⟨areaIndex (0,2,8),true,(41419/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[148, 1, 175, 3, 9, 0, 184],⟨areaIndex (0,7,8),true,(72209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[142, 3, 164, 168, 190, 1],⟨areaIndex (0,2,7),true,(176787/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 1, 165],⟨areaIndex (0,2,8),true,(82841/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(82841/200000)⟩, ⟨areaIndex (0,2,7),true,(176787/1000000)⟩, ⟨areaIndex (0,7,8),true,(72209/500000)⟩,
   ⟨areaIndex (0,2,8),true,(41419/100000)⟩, ⟨areaIndex (2,3,7),true,(78313/500000)⟩, ⟨areaIndex (4,7,8),true,(158267/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(143369/1000000)⟩, ⟨areaIndex (0,2,7),true,(35357/200000)⟩, ⟨areaIndex (1,2,8),true,(359079/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(12943/31250)⟩, ⟨areaIndex (1,2,7),true,(2867/20000)⟩, ⟨areaIndex (0,2,7),true,(176771/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[192, 166, 0, 170, 144],⟨areaIndex (0,2,7),true,(17679/100000)⟩⟩, .regular ⟨.polynomial 16,[0, 3, 167],⟨areaIndex (0,2,8),true,(6472/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[146, 7, 168, 172, 194, 0],⟨areaIndex (0,2,7),true,(176791/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(176791/1000000)⟩, ⟨areaIndex (0,2,8),true,(6472/15625)⟩, ⟨areaIndex (0,2,7),true,(17679/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(176791/1000000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlpStage0
