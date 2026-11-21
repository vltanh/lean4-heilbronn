module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlmStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,3,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,6,8) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (0,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(159659564337/250000000000)⟩, ⟨areaIndex (2,5,8),false,(302975654949/500000000000)⟩, ⟨areaIndex (2,4,8),false,(510586827787/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(934385744943/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(1678435077/2000000000)⟩, ⟨areaIndex (1,5,8),false,(171607216297/250000000000)⟩,
   ⟨areaIndex (1,4,8),false,(299101/500000)⟩, ⟨areaIndex (1,3,4),false,(223479/250000)⟩, ⟨areaIndex (0,8,9),false,(365557/500000)⟩,
   ⟨areaIndex (0,7,8),false,(119033441789/250000000000)⟩, ⟨areaIndex (0,5,8),false,(154352376189/250000000000)⟩, ⟨areaIndex (0,4,9),false,(11001/12500)⟩,
   ⟨areaIndex (0,4,8),false,(143066819269/250000000000)⟩, ⟨areaIndex (0,3,9),false,(19677/25000)⟩, ⟨areaIndex (0,3,7),false,(1002192217403/2000000000000)⟩,
   ⟨areaIndex (0,3,4),false,(12855874519/15625000000)⟩, ⟨areaIndex (0,2,8),false,(364495631949/500000000000)⟩, ⟨areaIndex (0,2,5),false,(386415475371/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(2019450077/2500000000)⟩, ⟨areaIndex (0,2,3),false,(3309369063009/4000000000000)⟩, ⟨areaIndex (0,1,8),false,(658407819057/2000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(7292379751/31250000000)⟩, ⟨areaIndex (0,1,4),false,(16637/62500)⟩, ⟨areaIndex (0,1,3),false,(103350232529/250000000000)⟩,
   ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(329273068771/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(26521/250000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(1509713441/1953125000)⟩, ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(115383959987/1000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(115564177691/400000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(2318297/4000000)⟩, ⟨areaIndex (0,3,4),true,(146649767471/250000000000)⟩, ⟨areaIndex (0,2,9),true,(47659693419/500000000000)⟩,
   ⟨areaIndex (0,2,8),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(4451262065887/8000000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (159659564337/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (302975654949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (171607216297/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (365557/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,8) true false
      [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10])] (119033441789/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (19677/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (1002192217403/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (364495631949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (658407819057/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (7292379751/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16637/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (103350232529/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (329273068771/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1509713441/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (115383959987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (115564177691/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (2318297/4000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (47659693419/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4451262065887/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,8)]), ((1),[(0,6,7)]), ((1),[(2,6,7)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 8 0 2 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,8) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,8) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,5,7) 6

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,4,8) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,6,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,3,5,6,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,3,6,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨0,6,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨1,3,4,6,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,1,4,6,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨6,0,1,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 2 1 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 3 1 4 6 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 3 2 4 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 6 2 4 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 9 1 4 5 6

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 8 0 3 6 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 5 0 2 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,2,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,6,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,1,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,5,6)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,6,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,6,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,6,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,6,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,6,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(0,7,8),(0,1,8)]), ((-2697/5000),[(0,7,8)]), ((2697/5000),[(1,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 8) (b := 0) (c := 1) (d := 7) (sg := true) (ps := [6]) (i := 0) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(0,3,9),(0,8,9)]), ((897/1000),[(0,3,9)]), ((897/1000),[(3,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 9) (b := 0) (c := 8) (d := 3) (sg := false) (ps := [6, 7]) (i := 2) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,4) 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,7) 6

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,4) 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,5,7) 6

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨0,1,3,6,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,2,3,6,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨6,0,2,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨6,0,3,4,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨6,0,3,5,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨6,0,3,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,0,1,2,6⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨8,1,2,3,6⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 2 1 3 6 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 3 1 2 4 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 6 1 2 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 4 0 3 6 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 5 0 3 6 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 8 0 2 3 6

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 8 0 3 6 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 4 0 3 6 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 7 1 3 4 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 3 5 0 1 6 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 7 2 3 5 6

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 6 7 0 1 2 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,1,3,6)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,1,4,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,2,3,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,4,6)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,6,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,3,4,6)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,3,5,6)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,4,6,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,4,6,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,5,6,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (0,2,5) 6

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,3,5) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (0,4,7) 6

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (3,4,6) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (3,5,6) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨6,0,1,3,7⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨6,0,2,3,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨6,0,2,4,7⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨6,1,3,5,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 4 8 0 2 3 5

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 4 8 2 3 5 6

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (0,1,5,6)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (0,3,4,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (3,4,6,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (3,5,6,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def terms97 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms98 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause98 : Clause := [(terms98.index facts).getD []]

theorem clause98_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause98).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms98 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms98,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation99 : Relation := .plucker ⟨1,0,3,6,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨2,4,6,7,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨6,0,1,2,7⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨6,0,1,3,8⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   clause97_holds S hs,
   clause98_holds S hs,
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 51],⟨areaIndex (2,6,7),false,(64571/500000)⟩⟩, .regular ⟨.polynomial 1,[24, 67, 60],⟨areaIndex (1,3,6),false,(227401/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 52, 41],⟨areaIndex (0,1,6),false,(35801/250000)⟩⟩, .regular ⟨.polynomial 3,[19, 52, 35],⟨areaIndex (0,2,7),false,(5578/15625)⟩⟩,
   .regular ⟨.polynomial 4,[57, 55, 28],⟨areaIndex (0,5,7),true,(301383/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 40, 37],⟨areaIndex (4,7,8),false,(324587/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 53, 71, 68, 22],⟨areaIndex (0,1,9),true,(15627/125000)⟩⟩, .regular ⟨.polynomial 7,[68, 58, 66, 61, 21],⟨areaIndex (0,4,6),true,(20311/125000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 59, 67, 3, 22],⟨areaIndex (0,5,6),true,(163499/1000000)⟩⟩, .regular ⟨.polynomial 9,[68, 57, 65, 60, 23],⟨areaIndex (0,6,9),true,(146061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 57, 67, 0, 23],⟨areaIndex (0,6,8),true,(4963/50000)⟩⟩, .regular ⟨.polynomial 11,[62, 58, 0, 59, 20],⟨areaIndex (0,6,9),true,(77471/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(77471/500000)⟩, ⟨areaIndex (0,6,8),true,(4963/50000)⟩, ⟨areaIndex (0,6,9),true,(146061/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(163499/1000000)⟩, ⟨areaIndex (0,4,6),true,(20311/125000)⟩, ⟨areaIndex (0,1,9),true,(15627/125000)⟩,
   ⟨areaIndex (4,7,8),false,(324587/1000000)⟩, ⟨areaIndex (0,5,7),true,(301383/1000000)⟩, ⟨areaIndex (0,2,7),false,(5578/15625)⟩,
   ⟨areaIndex (0,1,6),false,(35801/250000)⟩, ⟨areaIndex (1,3,6),false,(227401/1000000)⟩, ⟨areaIndex (2,6,7),false,(64571/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 51, 55, 53, 18],⟨areaIndex (1,3,6),true,(6427/50000)⟩⟩, .regular ⟨.polynomial 12,[59, 52, 56, 54, 11],⟨areaIndex (1,4,8),true,(169069/500000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 46, 77, 49, 16],⟨areaIndex (0,2,7),true,(227753/1000000)⟩⟩, .regular ⟨.polynomial 13,[79, 47, 78, 50, 11],⟨areaIndex (2,4,8),true,(325743/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 48, 53, 51, 18],⟨areaIndex (2,3,7),true,(78197/500000)⟩⟩, .regular ⟨.polynomial 15,[63, 45, 4, 47, 17],⟨areaIndex (1,3,8),true,(125577/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[82, 43, 73, 2, 30],⟨areaIndex (2,4,5),true,(143359/1000000)⟩⟩, .regular ⟨.polynomial 17,[70, 58, 8, 59, 16],⟨areaIndex (6,7,8),true,(62429/500000)⟩⟩,
   .regular ⟨.polynomial 18,[83, 50, 77, 4, 32],⟨areaIndex (2,3,8),true,(165719/1000000)⟩⟩, .regular ⟨.polynomial 19,[65, 84, 48, 89, 3, 6, 40],⟨areaIndex (1,7,8),true,(61517/500000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 79, 61, 83, 8, 81, 45],⟨areaIndex (4,6,8),true,(228953/1000000)⟩⟩, .regular ⟨.polynomial 21,[58, 80, 55, 84, 7, 81, 42],⟨areaIndex (4,7,8),true,(582/3125)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(582/3125)⟩, ⟨areaIndex (4,6,8),true,(228953/1000000)⟩, ⟨areaIndex (1,7,8),true,(61517/500000)⟩,
   ⟨areaIndex (2,3,8),true,(165719/1000000)⟩, ⟨areaIndex (6,7,8),true,(62429/500000)⟩, ⟨areaIndex (2,4,5),true,(143359/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(125577/1000000)⟩, ⟨areaIndex (2,3,7),true,(78197/500000)⟩, ⟨areaIndex (2,4,8),true,(325743/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(227753/1000000)⟩, ⟨areaIndex (1,4,8),true,(169069/500000)⟩, ⟨areaIndex (1,3,6),true,(6427/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[59, 13, 56, 16, 8, 75, 18],⟨areaIndex (0,2,6),true,(84163/500000)⟩⟩, .regular ⟨.polynomial 23,[67, 13, 51, 18, 66, 77, 36],⟨areaIndex (1,5,6),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[85, 4, 77, 8, 84, 65, 46],⟨areaIndex (3,6,7),true,(149049/1000000)⟩⟩, .regular ⟨.polynomial 25,[91, 56, 11, 87, 90, 58, 30],⟨areaIndex (0,4,8),true,(326503/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[96, 48, 91],⟨areaIndex (1,2,8),true,(114449/250000)⟩⟩, .regular ⟨.polynomial 27,[95, 18, 68],⟨areaIndex (0,1,8),true,(14263/50000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 23, 77],⟨areaIndex (1,8,9),true,(122453/250000)⟩⟩, .regular ⟨.polynomial 29,[6, 22, 65],⟨areaIndex (0,2,5),true,(16993/40000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 83, 31],⟨areaIndex (0,2,6),true,(191611/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 49, 65],⟨areaIndex (0,7,8),false,(408239/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[93, 85, 7],⟨areaIndex (0,3,7),true,(335049/1000000)⟩⟩, .regular ⟨.polynomial 33,[86, 24, 15],⟨areaIndex (0,7,8),true,(158559/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(158559/500000)⟩, ⟨areaIndex (0,3,7),true,(335049/1000000)⟩, ⟨areaIndex (0,7,8),false,(408239/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(191611/1000000)⟩, ⟨areaIndex (0,2,5),true,(16993/40000)⟩, ⟨areaIndex (1,8,9),true,(122453/250000)⟩,
   ⟨areaIndex (0,1,8),true,(14263/50000)⟩, ⟨areaIndex (1,2,8),true,(114449/250000)⟩, ⟨areaIndex (0,4,8),true,(326503/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(149049/1000000)⟩, ⟨areaIndex (1,5,6),true,(105223/1000000)⟩, ⟨areaIndex (0,2,6),true,(84163/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[77, 75, 13],⟨areaIndex (1,4,8),true,(414953/1000000)⟩⟩, .regular ⟨.polynomial 35,[41, 20, 72],⟨areaIndex (3,4,7),false,(9216/15625)⟩⟩,
   .regular ⟨.polynomial 36,[21, 71, 11],⟨areaIndex (2,3,6),true,(398443/1000000)⟩⟩, .regular ⟨.polynomial 37,[74, 71, 15],⟨areaIndex (2,4,8),true,(4653/12500)⟩⟩,
   .regular ⟨.polynomial 38,[73, 72, 20],⟨areaIndex (2,6,8),true,(155429/500000)⟩⟩, .support 39 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (2697/5000)⟩ [5, 61] ⟨areaIndex (1,7,8),true,(15447/125000)⟩,
   .support 40 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (897/1000)⟩ [98, 50] ⟨areaIndex (3,8,9),true,(16043/125000)⟩, .support 41 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 45] ⟨areaIndex (2,4,6),true,(77853/500000)⟩,
   .regular ⟨.polynomial 42,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[65, 84, 34, 111, 113, 61],⟨areaIndex (0,2,6),false,(275209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[66, 85, 35, 112, 68, 58],⟨areaIndex (0,4,6),false,(79579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[67, 86, 36, 113, 68, 57],⟨areaIndex (0,5,6),false,(163597/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(163597/500000)⟩, ⟨areaIndex (0,4,6),false,(79579/250000)⟩, ⟨areaIndex (0,2,6),false,(275209/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,6),true,(77853/500000)⟩, ⟨areaIndex (3,8,9),true,(16043/125000)⟩,
   ⟨areaIndex (1,7,8),true,(15447/125000)⟩, ⟨areaIndex (2,6,8),true,(155429/500000)⟩, ⟨areaIndex (2,4,8),true,(4653/12500)⟩,
   ⟨areaIndex (2,3,6),true,(398443/1000000)⟩, ⟨areaIndex (3,4,7),false,(9216/15625)⟩, ⟨areaIndex (1,4,8),true,(414953/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,2,8, false⟩,[68, 87, 37, 114, 111, 19],⟨areaIndex (2,6,8),true,(334087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,4, false⟩,[69, 88, 38, 115, 110, 95, 79],⟨areaIndex (3,4,6),true,(212827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,5, false⟩,[70, 89, 39, 116, 110, 95, 79],⟨areaIndex (3,5,6),true,(435479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[71, 90, 40, 117, 16, 95, 78],⟨areaIndex (3,6,7),true,(80689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,7,8, false⟩,[72, 91, 41, 118, 16, 10],⟨areaIndex (6,7,8),true,(25369/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,5, true⟩,[72, 14, 112, 20, 21, 113],⟨areaIndex (0,5,6),true,(90991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[73, 15, 113, 21, 117, 111],⟨areaIndex (0,6,8),true,(99549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,4, true⟩,[74, 38, 20, 40, 119, 116],⟨areaIndex (0,4,7),true,(386809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[75, 39, 21, 41, 75],⟨areaIndex (2,3,7),false,(264541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[76, 40, 22, 42, 112, 38, 88],⟨areaIndex (4,5,7),true,(113393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[75, 92, 4, 25, 2, 93, 0],⟨areaIndex (4,6,7),true,(33353/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[75, 10, 4, 26, 115, 95, 16],⟨areaIndex (3,6,9),true,(9443/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(9443/25000)⟩, ⟨areaIndex (4,6,7),true,(33353/250000)⟩, ⟨areaIndex (4,5,7),true,(113393/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(264541/1000000)⟩, ⟨areaIndex (0,4,7),true,(386809/1000000)⟩, ⟨areaIndex (0,6,8),true,(99549/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(90991/500000)⟩, ⟨areaIndex (6,7,8),true,(25369/200000)⟩, ⟨areaIndex (3,6,7),true,(80689/500000)⟩,
   ⟨areaIndex (3,5,6),true,(435479/1000000)⟩, ⟨areaIndex (3,4,6),true,(212827/500000)⟩, ⟨areaIndex (2,6,8),true,(334087/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[76, 11, 5, 27, 115, 41, 85],⟨areaIndex (4,5,6),true,(24969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, false⟩,[77, 93, 25, 46, 129, 31],⟨areaIndex (0,1,7),true,(129577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,3, false⟩,[78, 94, 26, 47, 81, 119],⟨areaIndex (0,3,7),false,(21713/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,2, false⟩,[79, 95, 27, 48, 131, 34],⟨areaIndex (1,2,7),true,(154889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[80, 96, 28, 49, 125, 102, 94],⟨areaIndex (3,4,7),true,(41741/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[81, 97, 29, 50, 120, 46, 90],⟨areaIndex (4,5,7),true,(57453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[82, 98, 30, 51, 38, 26],⟨areaIndex (4,7,8),true,(203581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[82, 97, 39, 124, 52, 10, 102],⟨areaIndex (2,7,8),false,(168483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,4, true⟩,[5, 16, 119, 127, 129, 12],⟨areaIndex (0,4,6),true,(104231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,9, false⟩,[6, 17, 120, 128, 125, 117],⟨areaIndex (0,6,9),true,(168541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,3, true⟩,[7, 18, 121, 129, 89, 13],⟨areaIndex (2,3,6),false,(529633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[8, 19, 122, 130, 89, 109, 106],⟨areaIndex (2,4,6),false,(146627/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(146627/500000)⟩, ⟨areaIndex (2,3,6),false,(529633/1000000)⟩, ⟨areaIndex (0,6,9),true,(168541/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(104231/500000)⟩, ⟨areaIndex (2,7,8),false,(168483/1000000)⟩, ⟨areaIndex (4,7,8),true,(203581/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(57453/500000)⟩, ⟨areaIndex (3,4,7),true,(41741/100000)⟩, ⟨areaIndex (1,2,7),true,(154889/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(21713/50000)⟩, ⟨areaIndex (0,1,7),true,(129577/1000000)⟩, ⟨areaIndex (4,5,6),true,(24969/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[9, 20, 123, 131, 88, 51, 4],⟨areaIndex (2,6,8),false,(208673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[10, 21, 124, 132, 88, 35],⟨areaIndex (3,4,6),false,(119337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,4,8, false⟩,[11, 22, 125, 133, 86, 104, 68],⟨areaIndex (4,6,8),false,(376753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[88, 15, 5, 134, 132, 122],⟨areaIndex (0,6,8),true,(25479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,0,1, false⟩,[42, 23, 0, 127, 14, 46],⟨areaIndex (0,1,6),true,(97333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[43, 24, 1, 128, 62, 140],⟨areaIndex (0,2,6),true,(53739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,1,2, false⟩,[44, 25, 2, 129, 146, 14, 49],⟨areaIndex (1,2,6),true,(191553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[86, 109, 42, 61, 147, 98, 97],⟨areaIndex (0,2,8),false,(145769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,1,3, false⟩,[86, 57, 119, 121, 126, 62],⟨areaIndex (1,3,6),true,(26721/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[85, 16, 116, 64, 115, 30, 20],⟨areaIndex (5,6,7),true,(66117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[86, 112, 42, 61, 37, 113],⟨areaIndex (3,5,8),false,(307227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[85, 16, 115, 118, 102, 144, 140],⟨areaIndex (0,3,7),false,(402169/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(402169/1000000)⟩, ⟨areaIndex (3,5,8),false,(307227/1000000)⟩, ⟨areaIndex (5,6,7),true,(66117/500000)⟩,
   ⟨areaIndex (1,3,6),true,(26721/200000)⟩, ⟨areaIndex (0,2,8),false,(145769/200000)⟩, ⟨areaIndex (1,2,6),true,(191553/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(53739/250000)⟩, ⟨areaIndex (0,1,6),true,(97333/1000000)⟩, ⟨areaIndex (0,6,8),true,(25479/250000)⟩,
   ⟨areaIndex (4,6,8),false,(376753/1000000)⟩, ⟨areaIndex (3,4,6),false,(119337/200000)⟩, ⟨areaIndex (2,6,8),false,(208673/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[86, 17, 116, 119, 4, 56],⟨areaIndex (0,7,8),false,(403867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[87, 18, 117, 120, 123, 64],⟨areaIndex (2,3,7),true,(9787/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[88, 19, 118, 121, 41, 117, 3],⟨areaIndex (3,5,7),false,(153903/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[14, 34, 119, 120, 155, 10, 57],⟨areaIndex (0,1,7),true,(17101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[14, 65, 116, 118, 17, 16],⟨areaIndex (2,6,8),false,(205121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,7, false⟩,[15, 66, 117, 119, 32, 124, 122],⟨areaIndex (2,7,8),false,(2392/15625)⟩⟩,
   .regular ⟨.polynomial 1,[13, 149, 9],⟨areaIndex (0,1,3),true,(161969/500000)⟩⟩, .regular ⟨.polynomial 2,[14, 15, 130],⟨areaIndex (0,1,8),true,(292249/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[112, 16, 131],⟨areaIndex (0,1,6),false,(8393/62500)⟩⟩, .regular ⟨.polynomial 43,[78, 58, 7],⟨areaIndex (0,2,3),true,(359697/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 25, 50],⟨areaIndex (0,2,4),true,(144781/250000)⟩⟩, .regular ⟨.polynomial 45,[154, 146, 43],⟨areaIndex (0,3,7),true,(173689/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(173689/500000)⟩, ⟨areaIndex (0,2,4),true,(144781/250000)⟩, ⟨areaIndex (0,2,3),true,(359697/500000)⟩,
   ⟨areaIndex (0,1,6),false,(8393/62500)⟩, ⟨areaIndex (0,1,8),true,(292249/1000000)⟩, ⟨areaIndex (0,1,3),true,(161969/500000)⟩,
   ⟨areaIndex (2,7,8),false,(2392/15625)⟩, ⟨areaIndex (2,6,8),false,(205121/500000)⟩, ⟨areaIndex (0,1,7),true,(17101/125000)⟩,
   ⟨areaIndex (3,5,7),false,(153903/250000)⟩, ⟨areaIndex (2,3,7),true,(9787/62500)⟩, ⟨areaIndex (0,7,8),false,(403867/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[12, 155, 147],⟨areaIndex (3,6,7),false,(216169/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 138, 53],⟨areaIndex (1,2,4),true,(440259/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[72, 138, 16],⟨areaIndex (1,5,7),true,(330457/1000000)⟩⟩, .regular ⟨.polynomial 5,[134, 131, 32],⟨areaIndex (2,4,8),true,(389581/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 151, 12, 159, 16],⟨areaIndex (0,1,6),true,(21309/200000)⟩⟩, .regular ⟨.polynomial 49,[7, 152, 86, 160, 17],⟨areaIndex (0,2,6),true,(13689/62500)⟩⟩,
   .regular ⟨.polynomial 9,[161, 150, 158, 153, 18],⟨areaIndex (0,6,9),true,(18199/100000)⟩⟩, .regular ⟨.polynomial 10,[162, 150, 160, 0, 116],⟨areaIndex (0,6,8),true,(20701/200000)⟩⟩,
   .regular ⟨.polynomial 11,[155, 151, 0, 152, 19],⟨areaIndex (0,6,9),true,(45911/250000)⟩⟩, .regular ⟨.polynomial 13,[10, 137, 168, 140, 107],⟨areaIndex (0,2,7),true,(231891/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 138, 77, 141, 108],⟨areaIndex (1,2,7),true,(81787/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 132, 162, 7, 119],⟨areaIndex (2,4,5),true,(6297/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(6297/40000)⟩, ⟨areaIndex (1,2,7),true,(81787/500000)⟩, ⟨areaIndex (0,2,7),true,(231891/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(45911/250000)⟩, ⟨areaIndex (0,6,8),true,(20701/200000)⟩, ⟨areaIndex (0,6,9),true,(18199/100000)⟩,
   ⟨areaIndex (0,2,6),true,(13689/62500)⟩, ⟨areaIndex (0,1,6),true,(21309/200000)⟩, ⟨areaIndex (2,4,8),true,(389581/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(330457/1000000)⟩, ⟨areaIndex (1,2,4),true,(440259/1000000)⟩, ⟨areaIndex (3,6,7),false,(216169/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 51,[159, 59, 4, 141, 62],⟨areaIndex (6,7,8),true,(147873/1000000)⟩⟩, .regular ⟨.polynomial 52,[168, 50, 160, 59, 12],⟨areaIndex (0,4,6),true,(6013/25000)⟩⟩,
   .regular ⟨.polynomial 53,[169, 28, 161, 59, 13],⟨areaIndex (0,5,6),true,(3053/12500)⟩⟩, .regular ⟨.polynomial 53,[63, 14, 170, 29, 162],⟨areaIndex (3,5,6),false,(78537/125000)⟩⟩,
   .regular ⟨.polynomial 54,[171, 3, 163, 140, 15],⟨areaIndex (0,6,8),true,(25907/250000)⟩⟩, .regular ⟨.polynomial 55,[176, 152, 0, 84, 133],⟨areaIndex (2,6,8),true,(340161/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[177, 144, 171, 14, 126],⟨areaIndex (2,3,8),true,(88047/500000)⟩⟩, .regular ⟨.polynomial 56,[86, 143, 154, 0, 26],⟨areaIndex (1,3,8),true,(143699/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 144, 2, 146, 41],⟨areaIndex (2,3,8),true,(180133/1000000)⟩⟩, .regular ⟨.polynomial 58,[145, 185, 156, 23, 1, 15, 37],⟨areaIndex (1,3,6),true,(146843/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 22, 153, 27, 11, 179, 137],⟨areaIndex (1,4,7),true,(168621/500000)⟩⟩, .regular ⟨.polynomial 20,[160, 176, 158, 180, 82, 178, 142],⟨areaIndex (4,6,8),true,(246233/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(246233/1000000)⟩, ⟨areaIndex (1,4,7),true,(168621/500000)⟩, ⟨areaIndex (1,3,6),true,(146843/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(180133/1000000)⟩, ⟨areaIndex (1,3,8),true,(143699/1000000)⟩, ⟨areaIndex (2,3,8),true,(88047/500000)⟩,
   ⟨areaIndex (2,6,8),true,(340161/1000000)⟩, ⟨areaIndex (0,6,8),true,(25907/250000)⟩, ⟨areaIndex (3,5,6),false,(78537/125000)⟩,
   ⟨areaIndex (0,5,6),true,(3053/12500)⟩, ⟨areaIndex (0,4,6),true,(6013/25000)⟩, ⟨areaIndex (6,7,8),true,(147873/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 60,[13, 7, 91, 171, 30, 27, 74],⟨areaIndex (1,7,8),true,(70797/500000)⟩⟩, .regular ⟨.polynomial 22,[156, 8, 153, 11, 21, 172, 75],⟨areaIndex (4,7,8),true,(49589/200000)⟩⟩,
   .regular ⟨.polynomial 61,[181, 3, 173, 168, 25, 144, 38],⟨areaIndex (1,4,6),true,(20919/200000)⟩⟩, .regular ⟨.polynomial 62,[182, 24, 174, 168, 26, 144, 39],⟨areaIndex (1,5,6),true,(129733/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[30, 163, 183, 95, 22, 8, 144],⟨areaIndex (2,3,6),true,(1338/3125)⟩⟩, .regular ⟨.polynomial 24,[184, 4, 176, 9, 29, 164, 145],⟨areaIndex (3,6,7),true,(178729/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[185, 95, 21, 10, 182, 165, 146],⟨areaIndex (3,6,9),true,(414587/1000000)⟩⟩, .regular ⟨.polynomial 65,[186, 162, 178, 165, 31, 83, 30],⟨areaIndex (0,2,4),true,(588797/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[174, 160, 158, 21, 12, 163, 134],⟨areaIndex (2,3,7),true,(40463/250000)⟩⟩, .regular ⟨.polynomial 67,[28, 158, 168, 189, 16, 174, 149],⟨areaIndex (3,5,6),true,(437147/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 159, 30, 190, 193, 161, 85],⟨areaIndex (0,4,8),true,(15219/40000)⟩⟩, .regular ⟨.polynomial 68,[1, 166, 165, 66, 6, 65, 86],⟨areaIndex (4,6,7),true,(28373/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(28373/200000)⟩, ⟨areaIndex (0,4,8),true,(15219/40000)⟩, ⟨areaIndex (3,5,6),true,(437147/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(40463/250000)⟩, ⟨areaIndex (0,2,4),true,(588797/1000000)⟩, ⟨areaIndex (3,6,9),true,(414587/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(178729/1000000)⟩, ⟨areaIndex (2,3,6),true,(1338/3125)⟩, ⟨areaIndex (1,5,6),true,(129733/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(20919/200000)⟩, ⟨areaIndex (4,7,8),true,(49589/200000)⟩, ⟨areaIndex (1,7,8),true,(70797/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 69,[200, 23, 103, 183, 40, 165, 52],⟨areaIndex (1,6,7),true,(114573/1000000)⟩⟩, .regular ⟨.polynomial 70,[32, 192, 15],⟨areaIndex (0,1,3),true,(86597/250000)⟩⟩,
   .regular ⟨.polynomial 71,[156, 42, 140],⟨areaIndex (0,4,8),false,(114429/200000)⟩⟩, .regular ⟨.polynomial 27,[34, 22, 174],⟨areaIndex (0,1,8),true,(303173/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[30, 40, 7],⟨areaIndex (0,2,3),true,(741121/1000000)⟩⟩, .regular ⟨.polynomial 73,[35, 27, 93],⟨areaIndex (0,2,4),true,(2461/4000)⟩⟩,
   .regular ⟨.polynomial 29,[36, 27, 172],⟨areaIndex (0,2,5),true,(69533/125000)⟩⟩, .regular ⟨.polynomial 74,[37, 59, 26],⟨areaIndex (2,6,8),false,(406193/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[199, 93, 66],⟨areaIndex (0,3,4),false,(822001/1000000)⟩⟩, .regular ⟨.polynomial 76,[200, 93, 29],⟨areaIndex (0,3,5),false,(86249/100000)⟩⟩,
   .regular ⟨.polynomial 32,[201, 193, 16],⟨areaIndex (0,3,7),true,(364729/1000000)⟩⟩, .regular ⟨.polynomial 77,[33, 194, 11],⟨areaIndex (0,4,7),true,(95077/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(95077/200000)⟩, ⟨areaIndex (0,3,7),true,(364729/1000000)⟩, ⟨areaIndex (0,3,5),false,(86249/100000)⟩,
   ⟨areaIndex (0,3,4),false,(822001/1000000)⟩, ⟨areaIndex (2,6,8),false,(406193/1000000)⟩, ⟨areaIndex (0,2,5),true,(69533/125000)⟩,
   ⟨areaIndex (0,2,4),true,(2461/4000)⟩, ⟨areaIndex (0,2,3),true,(741121/1000000)⟩, ⟨areaIndex (0,1,8),true,(303173/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(114429/200000)⟩, ⟨areaIndex (0,1,3),true,(86597/250000)⟩, ⟨areaIndex (1,6,7),true,(114573/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[195, 31, 35],⟨areaIndex (0,7,8),true,(344501/1000000)⟩⟩, .regular ⟨.polynomial 78,[22, 12, 13],⟨areaIndex (1,4,7),true,(361033/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 185, 26],⟨areaIndex (1,4,8),true,(110957/250000)⟩⟩, .regular ⟨.polynomial 79,[23, 14, 65],⟨areaIndex (1,5,7),true,(18827/50000)⟩⟩,
   .regular ⟨.polynomial 35,[152, 19, 183],⟨areaIndex (3,4,7),false,(292183/500000)⟩⟩, .regular ⟨.polynomial 37,[184, 181, 27],⟨areaIndex (2,4,8),true,(86789/200000)⟩⟩,
   .support 80 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [0, 10] ⟨areaIndex (4,6,8),true,(130821/500000)⟩, .support 41 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [37, 153] ⟨areaIndex (2,4,6),true,(10649/62500)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[172, 191, 39, 51, 220, 72],⟨areaIndex (0,2,6),false,(66061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[173, 192, 40, 52, 175, 18],⟨areaIndex (0,4,6),false,(157103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[174, 193, 41, 53, 175, 164],⟨areaIndex (0,5,6),false,(161049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,5, false⟩,[175, 194, 42, 54, 222, 160],⟨areaIndex (1,5,6),false,(62541/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,6),false,(62541/250000)⟩, ⟨areaIndex (0,5,6),false,(161049/500000)⟩, ⟨areaIndex (0,4,6),false,(157103/500000)⟩,
   ⟨areaIndex (0,2,6),false,(66061/250000)⟩, ⟨areaIndex (2,4,6),true,(10649/62500)⟩, ⟨areaIndex (4,6,8),true,(130821/500000)⟩,
   ⟨areaIndex (2,4,8),true,(86789/200000)⟩, ⟨areaIndex (3,4,7),false,(292183/500000)⟩, ⟨areaIndex (1,5,7),true,(18827/50000)⟩,
   ⟨areaIndex (1,4,8),true,(110957/250000)⟩, ⟨areaIndex (1,4,7),true,(361033/1000000)⟩, ⟨areaIndex (0,7,8),true,(344501/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,3,5, false⟩,[176, 195, 43, 55, 216, 201, 185],⟨areaIndex (3,5,6),true,(444501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[176, 28, 14, 51, 176],⟨areaIndex (2,3,7),false,(230723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[177, 29, 15, 52, 213, 50, 189],⟨areaIndex (4,5,7),true,(121401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[176, 193, 48, 57, 15, 194, 0],⟨areaIndex (4,6,7),true,(147063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[80, 46, 47, 58, 215, 52, 185],⟨areaIndex (4,5,6),true,(1277/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, false⟩,[81, 193, 16, 55, 229, 25],⟨areaIndex (0,1,7),true,(2194/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[82, 194, 17, 56, 223, 200, 192],⟨areaIndex (3,4,7),true,(88011/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[83, 195, 18, 57, 32, 13],⟨areaIndex (4,7,8),true,(253659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[23, 194, 33, 221, 58, 6, 199],⟨areaIndex (2,7,8),false,(70879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[81, 39, 216, 224, 31, 3],⟨areaIndex (0,1,6),true,(112571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,2, false⟩,[82, 40, 217, 225, 29, 60],⟨areaIndex (0,2,6),true,(45001/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,4, true⟩,[83, 41, 218, 226, 228, 23],⟨areaIndex (0,4,6),true,(245579/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(245579/1000000)⟩, ⟨areaIndex (0,2,6),true,(45001/200000)⟩, ⟨areaIndex (0,1,6),true,(112571/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(70879/500000)⟩, ⟨areaIndex (4,7,8),true,(253659/1000000)⟩, ⟨areaIndex (3,4,7),true,(88011/200000)⟩,
   ⟨areaIndex (0,1,7),true,(2194/15625)⟩, ⟨areaIndex (4,5,6),true,(1277/12500)⟩, ⟨areaIndex (4,6,7),true,(147063/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(121401/1000000)⟩, ⟨areaIndex (2,3,7),false,(230723/1000000)⟩, ⟨areaIndex (3,5,6),true,(444501/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,1,4, true⟩,[84, 42, 219, 227, 190, 214, 22],⟨areaIndex (1,4,6),true,(110097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,1,5, true⟩,[85, 43, 220, 228, 190, 214, 21],⟨areaIndex (1,5,6),true,(140389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,3, true⟩,[86, 44, 221, 229, 189, 12],⟨areaIndex (2,3,6),false,(498057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[87, 45, 222, 230, 189, 209, 206],⟨areaIndex (2,4,6),false,(126099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[88, 46, 223, 231, 92, 55, 7],⟨areaIndex (2,6,8),false,(191443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[89, 47, 224, 232, 32, 24],⟨areaIndex (3,4,6),false,(115393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[90, 48, 225, 233, 32, 87],⟨areaIndex (3,5,6),false,(302977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,4,8, false⟩,[91, 49, 226, 234, 40, 205, 169],⟨areaIndex (4,6,8),false,(361087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[189, 49, 71, 235, 233, 223],⟨areaIndex (0,6,8),true,(1037/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,1,2, false⟩,[92, 68, 0, 228, 245, 70, 148],⟨areaIndex (1,2,6),true,(48781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[185, 208, 31, 62, 246, 197, 196],⟨areaIndex (0,2,8),false,(728449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[183, 16, 214, 50, 213, 22, 18],⟨areaIndex (5,6,7),true,(133719/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(133719/1000000)⟩, ⟨areaIndex (0,2,8),false,(728449/1000000)⟩, ⟨areaIndex (1,2,6),true,(48781/250000)⟩,
   ⟨areaIndex (0,6,8),true,(1037/10000)⟩, ⟨areaIndex (4,6,8),false,(361087/1000000)⟩, ⟨areaIndex (3,5,6),false,(302977/500000)⟩,
   ⟨areaIndex (3,4,6),false,(115393/200000)⟩, ⟨areaIndex (2,6,8),false,(191443/500000)⟩, ⟨areaIndex (2,4,6),false,(126099/500000)⟩,
   ⟨areaIndex (2,3,6),false,(498057/1000000)⟩, ⟨areaIndex (1,5,6),true,(140389/1000000)⟩, ⟨areaIndex (1,4,6),true,(110097/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[184, 210, 30, 63, 41, 240, 235],⟨areaIndex (0,5,8),true,(12373/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[185, 211, 31, 64, 136, 212],⟨areaIndex (3,5,8),false,(111681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[186, 212, 32, 65, 216, 25, 21],⟨areaIndex (5,6,8),true,(276721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,3, true⟩,[12, 57, 216, 54, 12],⟨areaIndex (2,3,7),false,(28291/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[186, 20, 216, 219, 46, 247],⟨areaIndex (0,2,7),true,(238471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[187, 21, 217, 220, 140, 216, 3],⟨areaIndex (3,5,7),false,(600337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[13, 77, 218, 219, 254, 20, 50],⟨areaIndex (0,1,7),true,(148803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[13, 36, 215, 217, 16, 15],⟨areaIndex (2,6,8),false,(378147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,7, false⟩,[14, 37, 216, 218, 4, 223, 221],⟨areaIndex (2,7,8),false,(24677/200000)⟩⟩, .regular ⟨.polynomial 1,[23, 248, 71],⟨areaIndex (0,1,3),true,(176207/500000)⟩⟩,
   .regular ⟨.polynomial 2,[210, 13, 229],⟨areaIndex (0,1,6),false,(16563/125000)⟩⟩, .regular ⟨.polynomial 43,[6, 48, 62],⟨areaIndex (0,2,3),true,(191263/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(191263/250000)⟩, ⟨areaIndex (0,1,6),false,(16563/125000)⟩, ⟨areaIndex (0,1,3),true,(176207/500000)⟩,
   ⟨areaIndex (2,7,8),false,(24677/200000)⟩, ⟨areaIndex (2,6,8),false,(378147/1000000)⟩, ⟨areaIndex (0,1,7),true,(148803/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(600337/1000000)⟩, ⟨areaIndex (0,2,7),true,(238471/1000000)⟩, ⟨areaIndex (2,3,7),false,(28291/125000)⟩,
   ⟨areaIndex (5,6,8),true,(276721/1000000)⟩, ⟨areaIndex (3,5,8),false,(111681/500000)⟩, ⟨areaIndex (0,5,8),true,(12373/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[25, 24, 40],⟨areaIndex (0,2,4),true,(80121/125000)⟩⟩, .regular ⟨.polynomial 81,[26, 82, 227],⟨areaIndex (0,2,5),true,(112449/200000)⟩⟩,
   .regular ⟨.polynomial 82,[251, 13, 223],⟨areaIndex (0,3,5),true,(36371/62500)⟩⟩, .regular ⟨.polynomial 83,[27, 246, 35],⟨areaIndex (0,4,7),true,(242821/500000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 27, 44],⟨areaIndex (1,2,4),true,(95121/200000)⟩⟩, .regular ⟨.polynomial 5,[232, 229, 33],⟨areaIndex (2,4,8),true,(439659/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[228, 226, 47],⟨areaIndex (3,4,6),true,(223821/500000)⟩⟩, .regular ⟨.polynomial 85,[228, 227, 16],⟨areaIndex (3,5,6),true,(462721/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 251, 13, 259, 116],⟨areaIndex (0,1,6),true,(1811/15625)⟩⟩, .regular ⟨.polynomial 49,[9, 252, 16, 260, 117],⟨areaIndex (0,2,6),true,(11603/50000)⟩⟩,
   .regular ⟨.polynomial 7,[263, 253, 261, 6, 118],⟨areaIndex (0,4,6),true,(247951/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 235, 266, 238, 205],⟨areaIndex (0,2,7),true,(48631/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(48631/200000)⟩, ⟨areaIndex (0,4,6),true,(247951/1000000)⟩, ⟨areaIndex (0,2,6),true,(11603/50000)⟩,
   ⟨areaIndex (0,1,6),true,(1811/15625)⟩, ⟨areaIndex (3,5,6),true,(462721/1000000)⟩, ⟨areaIndex (3,4,6),true,(223821/500000)⟩,
   ⟨areaIndex (2,4,8),true,(439659/1000000)⟩, ⟨areaIndex (1,2,4),true,(95121/200000)⟩, ⟨areaIndex (0,4,7),true,(242821/500000)⟩,
   ⟨areaIndex (0,3,5),true,(36371/62500)⟩, ⟨areaIndex (0,2,5),true,(112449/200000)⟩, ⟨areaIndex (0,2,4),true,(80121/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[7, 236, 175, 239, 206],⟨areaIndex (1,2,7),true,(42503/250000)⟩⟩, .regular ⟨.polynomial 16,[12, 230, 260, 7, 70],⟨areaIndex (2,4,5),true,(175651/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[15, 109, 265, 73, 257],⟨areaIndex (1,3,6),false,(9671/50000)⟩⟩, .regular ⟨.polynomial 87,[5, 235, 266, 93, 36],⟨areaIndex (0,6,8),true,(3339/31250)⟩⟩,
   .regular ⟨.polynomial 88,[5, 241, 259, 56, 55],⟨areaIndex (4,6,7),true,(147231/1000000)⟩⟩, .regular ⟨.polynomial 51,[260, 95, 1, 242, 56],⟨areaIndex (6,7,8),true,(157323/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[269, 1, 261, 11, 113],⟨areaIndex (0,4,6),true,(10237/40000)⟩⟩, .regular ⟨.polynomial 53,[270, 31, 262, 11, 114],⟨areaIndex (0,5,6),true,(256599/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[271, 2, 263, 240, 115],⟨areaIndex (0,6,8),true,(107693/1000000)⟩⟩, .regular ⟨.polynomial 89,[43, 241, 252, 13, 6],⟨areaIndex (5,6,8),true,(144993/500000)⟩⟩,
   .regular ⟨.polynomial 55,[277, 253, 1, 185, 234],⟨areaIndex (2,6,8),true,(172907/500000)⟩⟩, .regular ⟨.polynomial 18,[278, 245, 272, 17, 80],⟨areaIndex (2,3,8),true,(184271/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(184271/1000000)⟩, ⟨areaIndex (2,6,8),true,(172907/500000)⟩, ⟨areaIndex (5,6,8),true,(144993/500000)⟩,
   ⟨areaIndex (0,6,8),true,(107693/1000000)⟩, ⟨areaIndex (0,5,6),true,(256599/1000000)⟩, ⟨areaIndex (0,4,6),true,(10237/40000)⟩,
   ⟨areaIndex (6,7,8),true,(157323/1000000)⟩, ⟨areaIndex (4,6,7),true,(147231/1000000)⟩, ⟨areaIndex (0,6,8),true,(3339/31250)⟩,
   ⟨areaIndex (1,3,6),false,(9671/50000)⟩, ⟨areaIndex (2,4,5),true,(175651/1000000)⟩, ⟨areaIndex (1,2,7),true,(42503/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 56,[187, 244, 255, 0, 28],⟨areaIndex (1,3,8),true,(157907/1000000)⟩⟩, .regular ⟨.polynomial 90,[1, 242, 19, 246, 218],⟨areaIndex (3,4,8),true,(95759/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 246, 3, 0, 42],⟨areaIndex (2,3,8),true,(40989/200000)⟩⟩, .regular ⟨.polynomial 58,[247, 287, 258, 27, 2, 17, 40],⟨areaIndex (1,3,6),true,(3197/20000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 7, 191, 271, 31, 29, 67],⟨areaIndex (1,7,8),true,(168537/1000000)⟩⟩, .regular ⟨.polynomial 22,[256, 8, 253, 10, 23, 272, 68],⟨areaIndex (4,7,8),true,(282711/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[30, 261, 281, 193, 20, 5, 242],⟨areaIndex (2,3,6),true,(114191/250000)⟩⟩, .regular ⟨.polynomial 24,[282, 2, 274, 6, 80, 262, 243],⟨areaIndex (3,6,7),true,(24407/125000)⟩⟩,
   .regular ⟨.polynomial 66,[270, 256, 6, 19, 7, 259, 230],⟨areaIndex (2,3,7),true,(82923/500000)⟩⟩, .regular ⟨.polynomial 91,[33, 250, 30, 27, 31, 7, 180],⟨areaIndex (0,4,8),true,(419893/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[26, 28, 260, 8, 3, 251, 181],⟨areaIndex (4,6,8),true,(35119/125000)⟩⟩, .regular ⟨.polynomial 70,[26, 286, 7],⟨areaIndex (0,1,3),true,(184377/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(184377/500000)⟩, ⟨areaIndex (4,6,8),true,(35119/125000)⟩, ⟨areaIndex (0,4,8),true,(419893/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(82923/500000)⟩, ⟨areaIndex (3,6,7),true,(24407/125000)⟩, ⟨areaIndex (2,3,6),true,(114191/250000)⟩,
   ⟨areaIndex (4,7,8),true,(282711/1000000)⟩, ⟨areaIndex (1,7,8),true,(168537/1000000)⟩, ⟨areaIndex (1,3,6),true,(3197/20000)⟩,
   ⟨areaIndex (2,3,8),true,(40989/200000)⟩, ⟨areaIndex (3,4,8),true,(95759/1000000)⟩, ⟨areaIndex (1,3,8),true,(157907/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 93,[27, 16, 72],⟨areaIndex (0,1,5),true,(122339/1000000)⟩⟩, .regular ⟨.polynomial 27,[249, 16, 268],⟨areaIndex (0,1,6),false,(128511/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[29, 17, 269],⟨areaIndex (0,1,8),true,(316597/1000000)⟩⟩, .regular ⟨.polynomial 31,[27, 52, 263],⟨areaIndex (0,7,8),false,(196147/500000)⟩⟩,
   .regular ⟨.polynomial 75,[291, 78, 58],⟨areaIndex (0,3,4),false,(798171/1000000)⟩⟩, .regular ⟨.polynomial 94,[290, 7, 15],⟨areaIndex (0,3,4),true,(152163/250000)⟩⟩,
   .regular ⟨.polynomial 76,[293, 79, 59],⟨areaIndex (0,3,5),false,(208763/250000)⟩⟩, .regular ⟨.polynomial 32,[294, 286, 11],⟨areaIndex (0,3,7),true,(47657/125000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 23, 26],⟨areaIndex (0,7,8),true,(5594/15625)⟩⟩, .regular ⟨.polynomial 37,[272, 269, 15],⟨areaIndex (2,4,8),true,(468711/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[20, 266, 11],⟨areaIndex (3,4,6),true,(469711/1000000)⟩⟩, .regular ⟨.polynomial 96,[268, 267, 25],⟨areaIndex (3,5,6),true,(237993/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(237993/500000)⟩, ⟨areaIndex (3,4,6),true,(469711/1000000)⟩, ⟨areaIndex (2,4,8),true,(468711/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(5594/15625)⟩, ⟨areaIndex (0,3,7),true,(47657/125000)⟩, ⟨areaIndex (0,3,5),false,(208763/250000)⟩,
   ⟨areaIndex (0,3,4),true,(152163/250000)⟩, ⟨areaIndex (0,3,4),false,(798171/1000000)⟩, ⟨areaIndex (0,7,8),false,(196147/500000)⟩,
   ⟨areaIndex (0,1,8),true,(316597/1000000)⟩, ⟨areaIndex (0,1,6),false,(128511/1000000)⟩, ⟨areaIndex (0,1,5),true,(122339/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 41 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [25, 242] ⟨areaIndex (2,4,6),true,(34643/200000)⟩, .regular ⟨.polynomial 97,[12],⟨areaIndex (0,4,5),true,(122339/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[36],⟨areaIndex (2,3,4),false,(824349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[263, 282, 30, 42, 311, 64],⟨areaIndex (0,2,6),false,(253941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[263, 19, 8, 40, 263],⟨areaIndex (2,3,7),false,(50733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[66, 30, 32, 43, 3, 39, 270],⟨areaIndex (4,5,6),true,(119147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, false⟩,[67, 278, 9, 42, 314, 15],⟨areaIndex (0,1,7),true,(75693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[68, 279, 10, 43, 21, 9],⟨areaIndex (4,7,8),true,(283967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[15, 30, 22, 305, 267, 266],⟨areaIndex (0,2,8),false,(145161/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[16, 31, 23, 306, 45, 4, 284],⟨areaIndex (2,7,8),false,(114933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[166, 26, 301, 309, 22, 3],⟨areaIndex (0,1,6),true,(3007/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,3, true⟩,[167, 27, 302, 310, 270, 6],⟨areaIndex (2,3,6),false,(491631/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(491631/1000000)⟩, ⟨areaIndex (0,1,6),true,(3007/25000)⟩, ⟨areaIndex (2,7,8),false,(114933/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(145161/200000)⟩, ⟨areaIndex (4,7,8),true,(283967/1000000)⟩, ⟨areaIndex (0,1,7),true,(75693/500000)⟩,
   ⟨areaIndex (4,5,6),true,(119147/1000000)⟩, ⟨areaIndex (2,3,7),false,(50733/250000)⟩, ⟨areaIndex (0,2,6),false,(253941/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(824349/1000000)⟩, ⟨areaIndex (0,4,5),true,(122339/1000000)⟩, ⟨areaIndex (2,4,6),true,(34643/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[168, 28, 303, 311, 3, 33, 2],⟨areaIndex (2,6,8),false,(369311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[169, 29, 304, 312, 18, 67],⟨areaIndex (3,5,6),false,(587673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,1,2, false⟩,[22, 44, 41, 305, 322, 49, 225],⟨areaIndex (1,2,6),true,(100311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[12, 37, 17, 36, 289, 15, 9],⟨areaIndex (5,6,8),true,(317259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[258, 8, 288, 291, 275, 22, 313],⟨areaIndex (0,3,7),false,(49769/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,6, true⟩,[259, 9, 289, 292, 16, 42],⟨areaIndex (2,6,7),true,(94537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,6, true⟩,[260, 10, 290, 293, 6, 19, 286],⟨areaIndex (3,6,7),false,(210043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[6, 49, 291, 1, 327, 8, 28],⟨areaIndex (0,1,7),true,(78553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[6, 4, 288, 289, 17, 54, 19],⟨areaIndex (2,4,8),false,(63529/125000)⟩⟩, .regular ⟨.polynomial 1,[10, 320, 41],⟨areaIndex (0,1,3),true,(37313/100000)⟩⟩,
   .regular ⟨.polynomial 2,[282, 11, 301],⟨areaIndex (0,6,8),false,(28981/250000)⟩⟩, .regular ⟨.polynomial 48,[1, 314, 3, 322, 6],⟨areaIndex (0,1,6),true,(30963/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(30963/250000)⟩, ⟨areaIndex (0,6,8),false,(28981/250000)⟩, ⟨areaIndex (0,1,3),true,(37313/100000)⟩,
   ⟨areaIndex (2,4,8),false,(63529/125000)⟩, ⟨areaIndex (0,1,7),true,(78553/500000)⟩, ⟨areaIndex (3,6,7),false,(210043/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(94537/1000000)⟩, ⟨areaIndex (0,3,7),false,(49769/125000)⟩, ⟨areaIndex (5,6,8),true,(317259/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(100311/500000)⟩, ⟨areaIndex (3,5,6),false,(587673/1000000)⟩, ⟨areaIndex (2,6,8),false,(369311/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 99,[2, 303, 0, 47, 284],⟨areaIndex (1,3,6),true,(10301/62500)⟩⟩, .regular ⟨.polynomial 100,[24, 297, 300, 50, 4],⟨areaIndex (2,6,7),true,(3799/40000)⟩⟩,
   .regular ⟨.polynomial 101,[2, 0, 317, 11, 22],⟨areaIndex (1,6,7),true,(59897/500000)⟩⟩, .regular ⟨.polynomial 86,[326, 0, 318, 2, 8],⟨areaIndex (0,1,6),true,(25203/200000)⟩⟩,
   .regular ⟨.polynomial 86,[38, 9, 327, 1, 319],⟨areaIndex (1,3,6),false,(42613/250000)⟩⟩, .regular ⟨.polynomial 102,[1, 297, 328, 308, 0],⟨areaIndex (0,6,8),true,(14937/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(14937/125000)⟩, ⟨areaIndex (1,3,6),false,(42613/250000)⟩, ⟨areaIndex (0,1,6),true,(25203/200000)⟩,
   ⟨areaIndex (1,6,7),true,(59897/500000)⟩, ⟨areaIndex (2,6,7),true,(3799/40000)⟩, ⟨areaIndex (1,3,6),true,(10301/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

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
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  exact false_of_endpoints (l := 0) (u := 7)
    (index := areaIndex (0,6,8)) (low := (14937/125000))
    (high := (28981/250000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlmStage0
