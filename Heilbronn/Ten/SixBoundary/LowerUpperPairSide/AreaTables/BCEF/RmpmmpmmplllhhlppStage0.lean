module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHLpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1499/12500),(937383/4000000)), ((26521/250000),(16637/62500)), ((1388479/2000000),(881577/1000000)), ((10314/15625),(907/1000)), ((26521/250000),(16637/62500)), ((5087/6250),(498283/500000)), ((49771/250000),(240223/500000)), ((16023/50000),(333011/500000)), ((239207/500000),(363059/500000)), ((110843/500000),(525073/1000000)), ((268983/500000),(352143/500000)), ((568251/1000000),(425517/500000)), ((837201/1000000),(1)), ((1499/12500),(680741/2000000))]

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
   Bracket.fact (6,7,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (3,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,7) false, Bracket.fact (2,4,6) true, Bracket.fact (4,7,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (1,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,6,9),false,(2381949087/6400000000)⟩, ⟨areaIndex (2,6,8),false,(262005036951/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(2164036656711/4000000000000)⟩, ⟨areaIndex (2,5,8),false,(302975654949/500000000000)⟩, ⟨areaIndex (2,4,9),false,(2023805126451/4000000000000)⟩,
   ⟨areaIndex (2,4,8),false,(510586827787/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(12032898717/50000000000)⟩, ⟨areaIndex (2,3,6),false,(348946737153/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(934385744943/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(1678435077/2000000000)⟩, ⟨areaIndex (1,5,9),false,(463477078289/500000000000)⟩,
   ⟨areaIndex (1,4,9),false,(223479/250000)⟩, ⟨areaIndex (1,3,5),false,(123383060057/125000000000)⟩, ⟨areaIndex (1,3,4),false,(223479/250000)⟩,
   ⟨areaIndex (1,2,9),false,(527909880313/2000000000000)⟩, ⟨areaIndex (1,2,5),false,(386414978519/500000000000)⟩, ⟨areaIndex (1,2,4),false,(775493/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,6,9),false,(273051/500000)⟩, ⟨areaIndex (0,5,9),false,(438323/500000)⟩,
   ⟨areaIndex (0,4,9),false,(11001/12500)⟩, ⟨areaIndex (0,4,8),false,(143066819269/250000000000)⟩, ⟨areaIndex (0,3,5),false,(438323/500000)⟩,
   ⟨areaIndex (0,3,4),false,(12855874519/15625000000)⟩, ⟨areaIndex (0,2,9),false,(1311258924123/4000000000000)⟩, ⟨areaIndex (0,2,8),false,(364495631949/500000000000)⟩,
   ⟨areaIndex (0,2,5),false,(386415475371/500000000000)⟩, ⟨areaIndex (0,2,4),false,(2019450077/2500000000)⟩, ⟨areaIndex (0,2,3),false,(3309369063009/4000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(639451/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(108103725987/1000000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(329273068771/2000000000000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(23279135267/62500000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(26521/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1509713441/1953125000)⟩,
   ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(18978427617/200000000000)⟩,
   ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(115383959987/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(47659693419/500000000000)⟩, ⟨areaIndex (0,2,8),true,(572608415283/1600000000000)⟩,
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
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (2381949087/6400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,8) false false
      [((-1),[6, 11]), ((1),[2, 11]), ((1),[7, 10]), ((-1),[2, 7])] (262005036951/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (2164036656711/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (12032898717/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (348946737153/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (527909880313/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (273051/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (438323/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1311258924123/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (639451/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (23279135267/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (18978427617/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (115383959987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (47659693419/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (1,2,8) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,6,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,6,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,2,3,5,6⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 2 4 5 6

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 2 4 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 4 5 6 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 4 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 4 2 5 6 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 9 1 4 5 6

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 9 2 4 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 3 2 5 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 0 5 6 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 4 2 5 6 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 3 4 5 6 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 3 4 6 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 3 5 6 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 4 0 1 3 6

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 0 3 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 4 0 6 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 1 6 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 4 3 6 7 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 7 0 3 4 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 4 0 2 5 6

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 5 0 2 4 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 4 6 0 1 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 9 0 1 3 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 6 0 2 3 4

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 6 0 2 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 6 7 0 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 0 2 4 6

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,4,6,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,6,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,4,6,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,6,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,3,4,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,4,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,5,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[(2,6,9),(0,6,9)]), ((1023/1000),[(2,6,9)]), ((1023/1000),[(0,2,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 6) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(4,6,7)]), ((-1),[(6,7,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(4,6,7)]), ((-1),[(6,7,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (0,2,5) 6

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,2,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,3,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (1,2,4) 6

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,4,8) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 0 9 2 4 5 6

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 8 0 2 3 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 6 7 0 4 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 6 9 2 4 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 7 8 0 1 3 4

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,3,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,7,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,2,4,6)

def clause77 : Clause := [(relation77.index facts true).getD []]

def terms78 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation79 : Relation := .fan (0,4,9) 6

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (0,5,7) 6

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (0,6,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (1,6,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨6,0,1,4,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,0,5,6,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 6 1 2 4 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 2 7 0 3 4 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 7 8 2 3 4 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (0,4,6,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,5,6,7)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (0,5,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (0,2,4,6)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (1,4,9) 6

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 0 4 5 6 7 9

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 4 9 0 1 7 8

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (1,4,6,9)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (2,3,4,9)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,6,7,9)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (3,4,7,8)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (0,2,3) 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (1,2,3) 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (1,4,7) 6

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨6,0,4,5,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨6,0,5,7,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨6,1,4,5,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 5 6 1 2 3 4

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (0,2,5,6)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (1,2,4,9)

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .fan (0,4,9) 7

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 2 4 6 7 8 9

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 5 7 0 4 6 9

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .affine (0,2,4,7)

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (0,4,7,9)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (1,5,6,7)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (2,6,7,8)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .fan (0,5,9) 7

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .fan (1,5,7) 6

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨5,0,6,7,9⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .affine (0,2,5,7)

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .affine (1,5,7,9)

def clause123 : Clause := [(relation123.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   clause78_holds S hs,
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 61, 47],⟨areaIndex (1,2,8),true,(70223/250000)⟩⟩, .regular ⟨.polynomial 1,[6, 53, 47],⟨areaIndex (4,7,9),false,(19997/62500)⟩⟩,
   .regular ⟨.polynomial 2,[89, 76, 87, 80, 23],⟨areaIndex (0,2,6),true,(186463/1000000)⟩⟩, .regular ⟨.polynomial 3,[90, 50, 89, 55, 9],⟨areaIndex (0,2,7),true,(166531/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[76, 51, 3, 56, 10],⟨areaIndex (1,2,7),true,(16141/125000)⟩⟩, .regular ⟨.polynomial 5,[63, 55, 61, 58, 14],⟨areaIndex (2,4,6),true,(101353/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 54, 60, 0, 11],⟨areaIndex (2,3,6),true,(200663/500000)⟩⟩, .regular ⟨.polynomial 6,[65, 55, 61, 1, 15],⟨areaIndex (2,4,9),true,(290949/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 55, 63, 60, 14],⟨areaIndex (2,3,7),true,(78197/500000)⟩⟩, .regular ⟨.polynomial 8,[66, 57, 63, 59, 17],⟨areaIndex (2,5,9),true,(72459/250000)⟩⟩,
   .regular ⟨.polynomial 9,[105, 54, 94, 77, 24],⟨areaIndex (0,3,7),true,(63757/500000)⟩⟩, .regular ⟨.polynomial 10,[106, 54, 92, 80, 35],⟨areaIndex (1,3,8),true,(4119/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(4119/40000)⟩, ⟨areaIndex (0,3,7),true,(63757/500000)⟩, ⟨areaIndex (2,5,9),true,(72459/250000)⟩,
   ⟨areaIndex (2,3,7),true,(78197/500000)⟩, ⟨areaIndex (2,4,9),true,(290949/1000000)⟩, ⟨areaIndex (2,3,6),true,(200663/500000)⟩,
   ⟨areaIndex (2,4,6),true,(101353/1000000)⟩, ⟨areaIndex (1,2,7),true,(16141/125000)⟩, ⟨areaIndex (0,2,7),true,(166531/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(186463/1000000)⟩, ⟨areaIndex (4,7,9),false,(19997/62500)⟩, ⟨areaIndex (1,2,8),true,(70223/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[99, 57, 91, 70, 36],⟨areaIndex (2,4,5),true,(17667/125000)⟩⟩, .regular ⟨.polynomial 12,[92, 46, 90, 47, 35],⟨areaIndex (4,5,9),true,(15987/125000)⟩⟩,
   .regular ⟨.polynomial 13,[90, 4, 89, 64, 41],⟨areaIndex (5,6,9),true,(63393/500000)⟩⟩, .regular ⟨.polynomial 14,[104, 7, 92, 85, 27],⟨areaIndex (0,2,9),true,(52439/500000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 1, 64, 56, 19],⟨areaIndex (3,6,9),true,(93339/500000)⟩⟩, .regular ⟨.polynomial 16,[4, 99, 53, 105, 67, 101, 40],⟨areaIndex (2,4,6),true,(70561/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 99, 52, 106, 69, 101, 42],⟨areaIndex (2,5,8),true,(307251/1000000)⟩⟩, .regular ⟨.polynomial 18,[55, 8, 51, 103, 54, 101, 42],⟨areaIndex (4,6,7),true,(97017/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 100, 53, 103, 6, 101, 44],⟨areaIndex (5,8,9),true,(31109/250000)⟩⟩, .regular ⟨.polynomial 20,[71, 98, 69, 100, 11, 99, 49],⟨areaIndex (5,6,9),true,(14539/100000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 96, 58, 111, 87, 97, 43],⟨areaIndex (1,5,6),true,(14697/125000)⟩⟩, .regular ⟨.polynomial 22,[10, 96, 58, 7, 75, 98, 44],⟨areaIndex (2,5,7),true,(49677/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(49677/500000)⟩, ⟨areaIndex (1,5,6),true,(14697/125000)⟩, ⟨areaIndex (5,6,9),true,(14539/100000)⟩,
   ⟨areaIndex (5,8,9),true,(31109/250000)⟩, ⟨areaIndex (4,6,7),true,(97017/1000000)⟩, ⟨areaIndex (2,5,8),true,(307251/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(70561/500000)⟩, ⟨areaIndex (3,6,9),true,(93339/500000)⟩, ⟨areaIndex (0,2,9),true,(52439/500000)⟩,
   ⟨areaIndex (5,6,9),true,(63393/500000)⟩, ⟨areaIndex (4,5,9),true,(15987/125000)⟩, ⟨areaIndex (2,4,5),true,(17667/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[76, 12, 71, 93, 75, 91, 42],⟨areaIndex (4,7,8),true,(149521/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 13, 72, 93, 6, 92, 43],⟨areaIndex (5,7,8),true,(79749/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 120, 100, 92, 101, 91, 38],⟨areaIndex (0,5,6),true,(24513/200000)⟩⟩, .regular ⟨.polynomial 26,[77, 91, 75, 93, 17, 92, 44],⟨areaIndex (5,6,9),true,(156151/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 82, 0, 86, 14, 21, 37],⟨areaIndex (4,6,9),true,(180167/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 83, 60, 87, 0, 20, 37],⟨areaIndex (4,7,9),true,(145783/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[62, 84, 61, 87, 2, 21, 38],⟨areaIndex (5,7,9),true,(69933/500000)⟩⟩, .regular ⟨.polynomial 30,[126, 13, 113, 103, 123, 89, 59],⟨areaIndex (1,3,6),true,(160143/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 83, 71, 119, 113, 84, 42],⟨areaIndex (0,7,8),true,(57179/500000)⟩⟩, .regular ⟨.polynomial 32,[64, 120, 106, 15, 107, 85, 38],⟨areaIndex (0,6,7),true,(89749/500000)⟩⟩,
   .regular ⟨.polynomial 33,[65, 106, 94, 16, 96, 86, 39],⟨areaIndex (1,6,7),true,(155903/1000000)⟩⟩, .regular ⟨.polynomial 34,[66, 93, 73, 17, 18, 87, 40],⟨areaIndex (3,6,7),true,(187819/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(187819/1000000)⟩, ⟨areaIndex (1,6,7),true,(155903/1000000)⟩, ⟨areaIndex (0,6,7),true,(89749/500000)⟩,
   ⟨areaIndex (0,7,8),true,(57179/500000)⟩, ⟨areaIndex (1,3,6),true,(160143/1000000)⟩, ⟨areaIndex (5,7,9),true,(69933/500000)⟩,
   ⟨areaIndex (4,7,9),true,(145783/1000000)⟩, ⟨areaIndex (4,6,9),true,(180167/1000000)⟩, ⟨areaIndex (5,6,9),true,(156151/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(24513/200000)⟩, ⟨areaIndex (5,7,8),true,(79749/500000)⟩, ⟨areaIndex (4,7,8),true,(149521/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[81, 32, 115, 27, 119, 88, 60],⟨areaIndex (2,5,7),true,(22989/200000)⟩⟩, .regular ⟨.polynomial 36,[87, 121, 10, 95, 34, 82, 64],⟨areaIndex (3,4,6),true,(43203/200000)⟩⟩,
   .regular ⟨.polynomial 37,[125, 79, 89, 121, 124, 83, 47],⟨areaIndex (0,4,8),true,(149111/500000)⟩⟩, .regular ⟨.polynomial 38,[134, 75, 122, 104, 132, 1, 52],⟨areaIndex (0,4,6),true,(51219/500000)⟩⟩,
   .regular ⟨.polynomial 39,[135, 10, 107, 117, 131, 82, 52],⟨areaIndex (0,3,7),true,(130129/1000000)⟩⟩, .regular ⟨.polynomial 40,[129, 77, 99, 14, 125, 91, 69],⟨areaIndex (3,5,6),true,(242183/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[93, 15, 3, 92, 128, 78, 70],⟨areaIndex (5,6,8),true,(11787/100000)⟩⟩, .regular ⟨.polynomial 42,[127, 75, 88, 9, 122, 7, 66],⟨areaIndex (4,6,7),true,(112591/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[131, 75, 26, 117, 4, 90, 42],⟨areaIndex (0,2,6),true,(9301/40000)⟩⟩, .regular ⟨.polynomial 44,[41, 12, 92],⟨areaIndex (0,2,8),true,(373889/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 12, 2],⟨areaIndex (0,4,7),true,(394527/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 120, 78],⟨areaIndex (0,6,9),true,(182749/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(182749/500000)⟩, ⟨areaIndex (0,4,7),true,(394527/1000000)⟩, ⟨areaIndex (0,2,8),true,(373889/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(9301/40000)⟩, ⟨areaIndex (4,6,7),true,(112591/1000000)⟩, ⟨areaIndex (5,6,8),true,(11787/100000)⟩,
   ⟨areaIndex (3,5,6),true,(242183/1000000)⟩, ⟨areaIndex (0,3,7),true,(130129/1000000)⟩, ⟨areaIndex (0,4,6),true,(51219/500000)⟩,
   ⟨areaIndex (0,4,8),true,(149111/500000)⟩, ⟨areaIndex (3,4,6),true,(43203/200000)⟩, ⟨areaIndex (2,5,7),true,(22989/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[43, 109, 95],⟨areaIndex (1,2,8),true,(39391/125000)⟩⟩, .regular ⟨.polynomial 48,[114, 14, 5],⟨areaIndex (1,4,7),true,(180747/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 110, 81],⟨areaIndex (1,6,9),true,(341903/1000000)⟩⟩, .regular ⟨.polynomial 50,[109, 105, 56],⟨areaIndex (3,4,9),true,(35131/125000)⟩⟩,
   .regular ⟨.polynomial 51,[104, 99, 27],⟨areaIndex (2,4,8),true,(335521/1000000)⟩⟩, .regular ⟨.polynomial 52,[105, 99, 23],⟨areaIndex (2,4,9),true,(331783/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 101, 28],⟨areaIndex (2,5,8),true,(367443/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 101, 24],⟨areaIndex (2,5,9),true,(347811/1000000)⟩⟩,
   .support 55 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [104, 75] ⟨areaIndex (0,2,9),true,(130063/1000000)⟩, .support 56 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [4, 59] ⟨areaIndex (4,6,8),true,(163657/1000000)⟩,
   .regular ⟨.polynomial 57,[103],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[88, 50, 18, 55, 138, 46, 104],⟨areaIndex (4,5,7),true,(50301/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(50301/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,6,8),true,(163657/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(130063/1000000)⟩, ⟨areaIndex (2,5,9),true,(347811/1000000)⟩, ⟨areaIndex (2,5,8),true,(367443/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(331783/1000000)⟩, ⟨areaIndex (2,4,8),true,(335521/1000000)⟩, ⟨areaIndex (3,4,9),true,(35131/125000)⟩,
   ⟨areaIndex (1,6,9),true,(341903/1000000)⟩, ⟨areaIndex (1,4,7),true,(180747/500000)⟩, ⟨areaIndex (1,2,8),true,(39391/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[87, 110, 33, 15, 13, 112, 0],⟨areaIndex (4,6,7),true,(32893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[88, 111, 34, 16, 138, 7, 47],⟨areaIndex (4,6,9),true,(114177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[86, 105, 23, 143, 153, 129, 12],⟨areaIndex (1,7,8),true,(30837/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[87, 106, 24, 144, 6, 117, 9],⟨areaIndex (2,8,9),true,(124179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,2, false⟩,[85, 2, 16, 24, 151, 7],⟨areaIndex (0,2,6),true,(49243/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[86, 3, 17, 25, 161, 137, 135],⟨areaIndex (1,2,6),true,(46429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[87, 4, 18, 26, 90, 66],⟨areaIndex (3,4,6),false,(58261/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[86, 98, 140, 33, 144, 5],⟨areaIndex (4,7,9),true,(78537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[86, 59, 135, 63, 158, 22, 149],⟨areaIndex (0,7,8),true,(134939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[85, 119, 46, 3, 138, 127, 114],⟨areaIndex (3,4,6),true,(261547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[86, 120, 47, 4, 129, 6, 49],⟨areaIndex (6,8,9),true,(71443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[85, 1, 136, 39, 164, 154, 150],⟨areaIndex (0,5,6),true,(77763/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(77763/500000)⟩, ⟨areaIndex (6,8,9),true,(71443/500000)⟩, ⟨areaIndex (3,4,6),true,(261547/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(134939/1000000)⟩, ⟨areaIndex (4,7,9),true,(78537/500000)⟩, ⟨areaIndex (3,4,6),false,(58261/125000)⟩,
   ⟨areaIndex (1,2,6),true,(46429/200000)⟩, ⟨areaIndex (0,2,6),true,(49243/200000)⟩, ⟨areaIndex (2,8,9),true,(124179/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(30837/250000)⟩, ⟨areaIndex (4,6,9),true,(114177/500000)⟩, ⟨areaIndex (4,6,7),true,(32893/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[84, 10, 21, 137, 161, 93],⟨areaIndex (0,6,9),false,(269027/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[85, 11, 22, 138, 85],⟨areaIndex (1,6,9),false,(286281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[0, 105, 134, 39, 143, 4, 22],⟨areaIndex (3,4,7),true,(68713/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[1, 106, 135, 40, 138, 32, 54],⟨areaIndex (5,7,8),true,(161011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[86, 1, 128, 67, 172, 171, 170],⟨areaIndex (0,1,7),true,(104771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[87, 2, 129, 68, 18, 122],⟨areaIndex (3,5,7),false,(155033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[88, 3, 130, 69, 128, 36, 114],⟨areaIndex (5,6,7),true,(27383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[89, 122, 26, 134, 175, 174, 173],⟨areaIndex (0,1,8),true,(129239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[90, 123, 27, 135, 130, 38, 116],⟨areaIndex (5,6,8),true,(152643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[87, 56, 128, 133, 168, 35],⟨areaIndex (0,2,7),true,(169447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[88, 57, 129, 134, 154, 33],⟨areaIndex (1,2,7),true,(33841/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[89, 58, 130, 135, 88, 116],⟨areaIndex (4,7,9),false,(304701/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(304701/1000000)⟩, ⟨areaIndex (1,2,7),true,(33841/250000)⟩, ⟨areaIndex (0,2,7),true,(169447/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(152643/1000000)⟩, ⟨areaIndex (0,1,8),true,(129239/1000000)⟩, ⟨areaIndex (5,6,7),true,(27383/250000)⟩,
   ⟨areaIndex (3,5,7),false,(155033/250000)⟩, ⟨areaIndex (0,1,7),true,(104771/1000000)⟩, ⟨areaIndex (5,7,8),true,(161011/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68713/200000)⟩, ⟨areaIndex (1,6,9),false,(286281/500000)⟩, ⟨areaIndex (0,6,9),false,(269027/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[88, 8, 131, 47, 138, 124, 121],⟨areaIndex (3,7,9),true,(127797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[86, 116, 131, 134, 143, 15, 33],⟨areaIndex (3,4,7),true,(4681/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[87, 117, 132, 135, 73, 122, 72],⟨areaIndex (4,5,7),true,(113797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,8, true⟩,[88, 118, 133, 136, 34, 29, 120],⟨areaIndex (4,7,8),true,(21407/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,5,8, true⟩,[89, 119, 134, 137, 33, 7, 67],⟨areaIndex (5,7,8),true,(96103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[11, 0, 128, 130, 143, 33, 135],⟨areaIndex (2,8,9),true,(131213/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 121],⟨areaIndex (0,4,9),true,(365711/500000)⟩⟩, .regular ⟨.polynomial 59,[12, 122],⟨areaIndex (0,5,9),true,(354691/500000)⟩⟩,
   .regular ⟨.polynomial 60,[31, 123],⟨areaIndex (1,4,9),true,(365711/500000)⟩⟩, .regular ⟨.polynomial 61,[28, 21, 143],⟨areaIndex (0,2,5),true,(494741/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 25, 141],⟨areaIndex (0,2,8),true,(198693/500000)⟩⟩, .regular ⟨.polynomial 63,[54, 168, 10],⟨areaIndex (0,3,9),true,(175463/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(175463/500000)⟩, ⟨areaIndex (0,2,8),true,(198693/500000)⟩, ⟨areaIndex (0,2,5),true,(494741/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(365711/500000)⟩, ⟨areaIndex (0,5,9),true,(354691/500000)⟩, ⟨areaIndex (0,4,9),true,(365711/500000)⟩,
   ⟨areaIndex (2,8,9),true,(131213/1000000)⟩, ⟨areaIndex (5,7,8),true,(96103/500000)⟩, ⟨areaIndex (4,7,8),true,(21407/125000)⟩,
   ⟨areaIndex (4,5,7),true,(113797/1000000)⟩, ⟨areaIndex (3,4,7),true,(4681/12500)⟩, ⟨areaIndex (3,7,9),true,(127797/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[30, 161, 78],⟨areaIndex (1,2,4),true,(466267/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 34, 144],⟨areaIndex (1,2,8),true,(10991/31250)⟩⟩,
   .regular ⟨.polynomial 65,[150, 145, 10],⟨areaIndex (2,4,8),true,(44657/125000)⟩⟩, .regular ⟨.polynomial 66,[195, 8, 193, 42, 127],⟨areaIndex (0,1,9),true,(101289/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[187, 147, 5, 152, 106],⟨areaIndex (0,2,7),true,(173727/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 148, 3, 153, 107],⟨areaIndex (1,2,7),true,(148989/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[197, 16, 186, 169, 116],⟨areaIndex (0,3,7),true,(36611/250000)⟩⟩, .regular ⟨.polynomial 12,[182, 136, 12, 137, 125],⟨areaIndex (4,5,9),true,(66989/500000)⟩⟩,
   .regular ⟨.polynomial 67,[162, 140, 86, 149, 37],⟨areaIndex (2,4,5),true,(83317/500000)⟩⟩, .regular ⟨.polynomial 68,[5, 37, 178, 12, 126],⟨areaIndex (1,7,9),true,(11921/125000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 137, 179, 44, 33],⟨areaIndex (4,7,9),true,(41473/250000)⟩⟩, .regular ⟨.polynomial 19,[141, 11, 140, 190, 3, 188, 131],⟨areaIndex (5,8,9),true,(133253/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(133253/1000000)⟩, ⟨areaIndex (4,7,9),true,(41473/250000)⟩, ⟨areaIndex (1,7,9),true,(11921/125000)⟩,
   ⟨areaIndex (2,4,5),true,(83317/500000)⟩, ⟨areaIndex (4,5,9),true,(66989/500000)⟩, ⟨areaIndex (0,3,7),true,(36611/250000)⟩,
   ⟨areaIndex (1,2,7),true,(148989/1000000)⟩, ⟨areaIndex (0,2,7),true,(173727/1000000)⟩, ⟨areaIndex (0,1,9),true,(101289/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(44657/125000)⟩, ⟨areaIndex (1,2,8),true,(10991/31250)⟩, ⟨areaIndex (1,2,4),true,(466267/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[3, 60, 144, 51, 158, 17, 128],⟨areaIndex (2,4,6),true,(32173/200000)⟩⟩, .regular ⟨.polynomial 32,[140, 196, 182, 0, 61, 161, 114],⟨areaIndex (0,6,7),true,(99513/500000)⟩⟩,
   .regular ⟨.polynomial 33,[141, 13, 4, 1, 59, 162, 115],⟨areaIndex (1,6,7),true,(178873/1000000)⟩⟩, .regular ⟨.polynomial 38,[206, 147, 194, 176, 204, 41, 124],⟨areaIndex (0,4,6),true,(13341/125000)⟩⟩,
   .regular ⟨.polynomial 71,[200, 146, 195, 13, 18, 155, 53],⟨areaIndex (0,4,8),true,(187417/500000)⟩⟩, .regular ⟨.polynomial 40,[201, 149, 171, 41, 197, 163, 141],⟨areaIndex (3,5,6),true,(270501/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[193, 145, 10, 4, 23, 35, 134],⟨areaIndex (4,6,7),true,(13167/100000)⟩⟩, .regular ⟨.polynomial 73,[167, 44, 162, 53, 16, 146, 116],⟨areaIndex (4,7,8),true,(45509/250000)⟩⟩,
   .regular ⟨.polynomial 74,[211, 0, 200, 53, 210, 155, 130],⟨areaIndex (0,7,8),true,(17861/125000)⟩⟩, .regular ⟨.polynomial 43,[204, 148, 8, 190, 5, 163, 33],⟨areaIndex (0,2,6),true,(251499/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 1, 165],⟨areaIndex (0,2,8),true,(81923/200000)⟩⟩, .regular ⟨.polynomial 75,[16, 192, 34],⟨areaIndex (0,3,9),true,(367241/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(367241/1000000)⟩, ⟨areaIndex (0,2,8),true,(81923/200000)⟩, ⟨areaIndex (0,2,6),true,(251499/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(17861/125000)⟩, ⟨areaIndex (4,7,8),true,(45509/250000)⟩, ⟨areaIndex (4,6,7),true,(13167/100000)⟩,
   ⟨areaIndex (3,5,6),true,(270501/1000000)⟩, ⟨areaIndex (0,4,8),true,(187417/500000)⟩, ⟨areaIndex (0,4,6),true,(13341/125000)⟩,
   ⟨areaIndex (1,6,7),true,(178873/1000000)⟩, ⟨areaIndex (0,6,7),true,(99513/500000)⟩, ⟨areaIndex (2,4,6),true,(32173/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[8, 10, 5],⟨areaIndex (0,4,7),true,(27339/62500)⟩⟩, .regular ⟨.polynomial 46,[11, 194, 152],⟨areaIndex (0,6,9),true,(192513/500000)⟩⟩,
   .regular ⟨.polynomial 76,[5, 195, 152],⟨areaIndex (0,8,9),true,(41111/125000)⟩⟩, .regular ⟨.polynomial 77,[57, 188, 14],⟨areaIndex (1,2,4),true,(48601/100000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 61, 171],⟨areaIndex (1,2,8),true,(365337/1000000)⟩⟩, .regular ⟨.polynomial 48,[190, 14, 10],⟨areaIndex (1,4,7),true,(403543/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 20, 157],⟨areaIndex (1,6,9),true,(367241/1000000)⟩⟩, .regular ⟨.polynomial 51,[179, 174, 11],⟨areaIndex (2,4,8),true,(92009/250000)⟩⟩,
   .regular ⟨.polynomial 52,[180, 174, 21],⟨areaIndex (2,4,9),true,(87973/250000)⟩⟩, .support 55 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [177, 56] ⟨areaIndex (0,2,9),true,(66129/500000)⟩,
   .regular ⟨.polynomial 78,[25],⟨areaIndex (2,3,4),false,(416683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[158, 181, 59, 13, 215, 189, 176],⟨areaIndex (3,4,6),true,(71567/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(71567/250000)⟩, ⟨areaIndex (2,3,4),false,(416683/500000)⟩, ⟨areaIndex (0,2,9),true,(66129/500000)⟩,
   ⟨areaIndex (2,4,9),true,(87973/250000)⟩, ⟨areaIndex (2,4,8),true,(92009/250000)⟩, ⟨areaIndex (1,6,9),true,(367241/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(403543/1000000)⟩, ⟨areaIndex (1,2,8),true,(365337/1000000)⟩, ⟨areaIndex (1,2,4),true,(48601/100000)⟩,
   ⟨areaIndex (0,8,9),true,(41111/125000)⟩, ⟨areaIndex (0,6,9),true,(192513/500000)⟩, ⟨areaIndex (0,4,7),true,(27339/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[159, 182, 60, 14, 11, 184, 45],⟨areaIndex (4,6,7),true,(70607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[160, 183, 61, 15, 20, 5, 167],⟨areaIndex (4,6,8),true,(182263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[161, 184, 62, 16, 43, 5, 30],⟨areaIndex (4,6,9),true,(9989/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[162, 185, 63, 17, 12, 45, 27],⟨areaIndex (6,8,9),true,(9729/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[162, 183, 19, 35, 16, 190, 173],⟨areaIndex (3,7,9),true,(25597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[161, 180, 24, 218, 60, 204, 11],⟨areaIndex (1,7,8),true,(129431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,2, false⟩,[159, 3, 16, 26, 225, 8],⟨areaIndex (0,2,6),true,(259461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,9, true⟩,[160, 4, 17, 27, 160],⟨areaIndex (0,6,9),false,(523627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[161, 5, 18, 28, 236, 16, 210],⟨areaIndex (1,2,6),true,(264937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[162, 6, 19, 29, 165, 141],⟨areaIndex (3,4,6),false,(111801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[163, 35, 215, 21, 42, 49],⟨areaIndex (1,7,9),true,(96383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[3, 174, 216, 33, 52, 8],⟨areaIndex (4,7,9),true,(87129/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(87129/500000)⟩, ⟨areaIndex (1,7,9),true,(96383/1000000)⟩, ⟨areaIndex (3,4,6),false,(111801/250000)⟩,
   ⟨areaIndex (1,2,6),true,(264937/1000000)⟩, ⟨areaIndex (0,6,9),false,(523627/1000000)⟩, ⟨areaIndex (0,2,6),true,(259461/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(129431/1000000)⟩, ⟨areaIndex (3,7,9),true,(25597/200000)⟩, ⟨areaIndex (6,8,9),true,(9729/62500)⟩,
   ⟨areaIndex (4,6,9),true,(9989/40000)⟩, ⟨areaIndex (4,6,8),true,(182263/1000000)⟩, ⟨areaIndex (4,6,7),true,(70607/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[162, 135, 211, 42, 64, 25, 225],⟨areaIndex (0,7,8),true,(71797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[157, 10, 18, 210, 238, 224, 53],⟨areaIndex (0,5,6),true,(78563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[158, 11, 19, 211, 46, 167],⟨areaIndex (0,6,9),false,(128591/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[159, 12, 20, 212, 159],⟨areaIndex (1,6,9),false,(551191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[17, 62, 200, 139, 244, 243, 242],⟨areaIndex (0,1,7),true,(52427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[18, 63, 201, 140, 18],⟨areaIndex (3,4,7),false,(145993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[19, 64, 202, 141, 200, 36, 186],⟨areaIndex (5,6,7),true,(14101/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[157, 35, 198, 203, 238, 32],⟨areaIndex (0,2,7),true,(87977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[158, 36, 199, 204, 28, 27],⟨areaIndex (1,2,7),true,(155067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[154, 184, 199, 202, 211, 21, 101],⟨areaIndex (3,4,7),true,(19277/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[155, 185, 200, 203, 49, 190, 50],⟨areaIndex (4,5,7),true,(121639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,8, true⟩,[156, 186, 201, 204, 27, 21, 188],⟨areaIndex (4,7,8),true,(18403/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(18403/100000)⟩, ⟨areaIndex (4,5,7),true,(121639/1000000)⟩, ⟨areaIndex (3,4,7),true,(19277/50000)⟩,
   ⟨areaIndex (1,2,7),true,(155067/1000000)⟩, ⟨areaIndex (0,2,7),true,(87977/500000)⟩, ⟨areaIndex (5,6,7),true,(14101/125000)⟩,
   ⟨areaIndex (3,4,7),false,(145993/250000)⟩, ⟨areaIndex (0,1,7),true,(52427/500000)⟩, ⟨areaIndex (1,6,9),false,(551191/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(128591/250000)⟩, ⟨areaIndex (0,5,6),true,(78563/500000)⟩, ⟨areaIndex (0,7,8),true,(71797/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 0, 195, 199, 210, 27, 202],⟨areaIndex (2,8,9),true,(134229/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 188],⟨areaIndex (1,4,9),true,(92633/125000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 12, 208],⟨areaIndex (0,2,5),true,(509587/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 14, 206],⟨areaIndex (0,2,8),true,(103137/250000)⟩⟩,
   .regular ⟨.polynomial 63,[57, 233, 23],⟨areaIndex (0,3,9),true,(367429/1000000)⟩⟩, .regular ⟨.polynomial 79,[49, 39, 26],⟨areaIndex (0,4,9),true,(741479/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[16, 52, 11],⟨areaIndex (0,5,7),true,(2931/6250)⟩⟩, .regular ⟨.polynomial 81,[16, 236, 194],⟨areaIndex (0,6,7),false,(82091/250000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 229, 55],⟨areaIndex (1,2,4),true,(259401/500000)⟩⟩, .regular ⟨.polynomial 0,[12, 27, 212],⟨areaIndex (1,2,8),true,(188749/500000)⟩⟩,
   .regular ⟨.polynomial 82,[55, 23, 197],⟨areaIndex (1,6,9),true,(5754/15625)⟩⟩, .regular ⟨.polynomial 65,[219, 214, 11],⟨areaIndex (2,4,8),true,(37003/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(37003/100000)⟩, ⟨areaIndex (1,6,9),true,(5754/15625)⟩, ⟨areaIndex (1,2,8),true,(188749/500000)⟩,
   ⟨areaIndex (1,2,4),true,(259401/500000)⟩, ⟨areaIndex (0,6,7),false,(82091/250000)⟩, ⟨areaIndex (0,5,7),true,(2931/6250)⟩,
   ⟨areaIndex (0,4,9),true,(741479/1000000)⟩, ⟨areaIndex (0,3,9),true,(367429/1000000)⟩, ⟨areaIndex (0,2,8),true,(103137/250000)⟩,
   ⟨areaIndex (0,2,5),true,(509587/1000000)⟩, ⟨areaIndex (1,4,9),true,(92633/125000)⟩, ⟨areaIndex (2,8,9),true,(134229/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[220, 214, 24],⟨areaIndex (2,4,9),true,(180129/500000)⟩⟩, .regular ⟨.polynomial 66,[265, 7, 263, 39, 197],⟨areaIndex (0,1,9),true,(20547/200000)⟩⟩,
   .regular ⟨.polynomial 3,[257, 217, 10, 222, 176],⟨areaIndex (0,2,7),true,(22061/125000)⟩⟩, .regular ⟨.polynomial 4,[6, 218, 5, 223, 177],⟨areaIndex (1,2,7),true,(32651/200000)⟩⟩,
   .regular ⟨.polynomial 9,[267, 18, 256, 239, 186],⟨areaIndex (0,3,7),true,(37159/250000)⟩⟩, .regular ⟨.polynomial 12,[252, 206, 11, 207, 195],⟨areaIndex (4,5,9),true,(33903/250000)⟩⟩,
   .regular ⟨.polynomial 67,[232, 210, 65, 219, 32],⟨areaIndex (2,4,5),true,(11111/62500)⟩⟩, .regular ⟨.polynomial 83,[267, 40, 53, 240, 27],⟨areaIndex (0,4,6),true,(53549/500000)⟩⟩,
   .regular ⟨.polynomial 84,[13, 207, 249, 25, 12],⟨areaIndex (5,7,9),true,(164769/1000000)⟩⟩, .regular ⟨.polynomial 68,[7, 33, 250, 19, 198],⟨areaIndex (1,7,9),true,(98651/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 209, 251, 43, 31],⟨areaIndex (4,7,9),true,(35843/200000)⟩⟩, .regular ⟨.polynomial 19,[213, 18, 212, 262, 5, 260, 203],⟨areaIndex (5,8,9),true,(135303/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(135303/1000000)⟩, ⟨areaIndex (4,7,9),true,(35843/200000)⟩, ⟨areaIndex (1,7,9),true,(98651/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(164769/1000000)⟩, ⟨areaIndex (0,4,6),true,(53549/500000)⟩, ⟨areaIndex (2,4,5),true,(11111/62500)⟩,
   ⟨areaIndex (4,5,9),true,(33903/250000)⟩, ⟨areaIndex (0,3,7),true,(37159/250000)⟩, ⟨areaIndex (1,2,7),true,(32651/200000)⟩,
   ⟨areaIndex (0,2,7),true,(22061/125000)⟩, ⟨areaIndex (0,1,9),true,(20547/200000)⟩, ⟨areaIndex (2,4,9),true,(180129/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 85,[15, 58, 11, 272, 250, 4, 192],⟨areaIndex (0,2,6),true,(272079/1000000)⟩⟩, .regular ⟨.polynomial 70,[6, 59, 217, 51, 231, 19, 201],⟨areaIndex (2,4,6),true,(170771/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[213, 269, 255, 0, 60, 234, 187],⟨areaIndex (0,6,7),true,(51109/250000)⟩⟩, .regular ⟨.polynomial 33,[214, 18, 5, 1, 16, 235, 188],⟨areaIndex (1,6,7),true,(196349/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[268, 231, 227, 13, 265, 236, 206],⟨areaIndex (2,3,7),true,(156577/1000000)⟩⟩, .regular ⟨.polynomial 38,[280, 221, 268, 250, 278, 53, 198],⟨areaIndex (0,4,6),true,(109057/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[274, 220, 269, 18, 27, 229, 127],⟨areaIndex (0,4,8),true,(386131/1000000)⟩⟩, .regular ⟨.polynomial 40,[275, 223, 245, 41, 271, 237, 215],⟨areaIndex (3,5,6),true,(67969/250000)⟩⟩,
   .regular ⟨.polynomial 73,[240, 52, 235, 53, 20, 219, 189],⟨areaIndex (4,7,8),true,(193761/1000000)⟩⟩, .regular ⟨.polynomial 74,[284, 0, 273, 51, 283, 228, 203],⟨areaIndex (0,7,8),true,(29987/200000)⟩⟩,
   .regular ⟨.polynomial 87,[138, 237, 21, 229, 244, 1, 59],⟨areaIndex (7,8,9),true,(93189/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 1, 238],⟨areaIndex (0,2,8),true,(419423/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(419423/1000000)⟩, ⟨areaIndex (7,8,9),true,(93189/1000000)⟩, ⟨areaIndex (0,7,8),true,(29987/200000)⟩,
   ⟨areaIndex (4,7,8),true,(193761/1000000)⟩, ⟨areaIndex (3,5,6),true,(67969/250000)⟩, ⟨areaIndex (0,4,8),true,(386131/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(109057/1000000)⟩, ⟨areaIndex (2,3,7),true,(156577/1000000)⟩, ⟨areaIndex (1,6,7),true,(196349/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(51109/250000)⟩, ⟨areaIndex (2,4,6),true,(170771/1000000)⟩, ⟨areaIndex (0,2,6),true,(272079/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 75,[19, 265, 55],⟨areaIndex (0,3,9),true,(369621/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 10, 60],⟨areaIndex (0,4,7),true,(454707/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[8, 72, 59],⟨areaIndex (0,4,9),true,(11622/15625)⟩⟩, .regular ⟨.polynomial 89,[49, 12, 44],⟨areaIndex (0,5,7),true,(47437/100000)⟩⟩,
   .regular ⟨.polynomial 90,[216, 269, 19],⟨areaIndex (0,5,7),false,(618877/1000000)⟩⟩, .regular ⟨.polynomial 90,[1, 270, 20],⟨areaIndex (0,5,9),true,(732139/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 271, 229],⟨areaIndex (0,6,9),true,(97609/250000)⟩⟩, .regular ⟨.polynomial 76,[9, 272, 8],⟨areaIndex (0,8,9),true,(84031/250000)⟩⟩,
   .regular ⟨.polynomial 77,[59, 265, 18],⟨areaIndex (1,2,4),true,(132177/250000)⟩⟩, .regular ⟨.polynomial 47,[29, 63, 248],⟨areaIndex (1,2,8),true,(192843/500000)⟩⟩,
   .regular ⟨.polynomial 48,[267, 18, 69],⟨areaIndex (1,4,7),true,(430563/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 25, 234],⟨areaIndex (1,6,9),true,(97/250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(97/250)⟩, ⟨areaIndex (1,4,7),true,(430563/1000000)⟩, ⟨areaIndex (1,2,8),true,(192843/500000)⟩,
   ⟨areaIndex (1,2,4),true,(132177/250000)⟩, ⟨areaIndex (0,8,9),true,(84031/250000)⟩, ⟨areaIndex (0,6,9),true,(97609/250000)⟩,
   ⟨areaIndex (0,5,9),true,(732139/1000000)⟩, ⟨areaIndex (0,5,7),false,(618877/1000000)⟩, ⟨areaIndex (0,5,7),true,(47437/100000)⟩,
   ⟨areaIndex (0,4,9),true,(11622/15625)⟩, ⟨areaIndex (0,4,7),true,(454707/1000000)⟩, ⟨areaIndex (0,3,9),true,(369621/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[256, 251, 15],⟨areaIndex (2,4,8),true,(379761/1000000)⟩⟩, .regular ⟨.polynomial 52,[257, 251, 26],⟨areaIndex (2,4,9),true,(73043/200000)⟩⟩,
   .support 55 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [254, 59] ⟨areaIndex (0,2,9),true,(69359/500000)⟩, .regular ⟨.polynomial 78,[32],⟨areaIndex (2,3,4),false,(51389/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[235, 258, 62, 27, 292, 266, 253],⟨areaIndex (3,4,6),true,(287513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[236, 259, 63, 28, 15, 261, 54],⟨areaIndex (4,6,7),true,(146609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[237, 260, 64, 29, 15, 4, 36],⟨areaIndex (4,6,9),true,(255481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[238, 261, 65, 30, 11, 54, 31],⟨areaIndex (6,8,9),true,(79451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[238, 259, 22, 41, 19, 266, 249],⟨areaIndex (3,7,9),true,(128289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[237, 256, 26, 294, 64, 280, 10],⟨areaIndex (1,7,8),true,(26499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[235, 3, 15, 28, 310, 13, 284],⟨areaIndex (1,2,6),true,(35787/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[236, 4, 16, 29, 239, 215],⟨areaIndex (3,4,6),false,(88361/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(88361/200000)⟩, ⟨areaIndex (1,2,6),true,(35787/125000)⟩, ⟨areaIndex (1,7,8),true,(26499/200000)⟩,
   ⟨areaIndex (3,7,9),true,(128289/1000000)⟩, ⟨areaIndex (6,8,9),true,(79451/500000)⟩, ⟨areaIndex (4,6,9),true,(255481/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(146609/1000000)⟩, ⟨areaIndex (3,4,6),true,(287513/1000000)⟩, ⟨areaIndex (2,3,4),false,(51389/62500)⟩,
   ⟨areaIndex (0,2,9),true,(69359/500000)⟩, ⟨areaIndex (2,4,9),true,(73043/200000)⟩, ⟨areaIndex (2,4,8),true,(379761/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[237, 37, 289, 22, 46, 58],⟨areaIndex (1,7,9),true,(9923/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[20, 66, 34, 71, 22, 43, 38],⟨areaIndex (4,6,9),true,(257543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[71, 249, 291, 35, 23, 0],⟨areaIndex (4,7,9),true,(3621/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[231, 1, 15, 284, 312, 298, 21],⟨areaIndex (0,5,6),true,(159493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[232, 2, 16, 285, 50, 241],⟨areaIndex (0,6,9),false,(101073/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[233, 3, 17, 286, 233],⟨areaIndex (1,6,9),false,(543373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[14, 68, 274, 37, 318, 317, 316],⟨areaIndex (0,1,7),true,(52509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[15, 69, 275, 38, 15],⟨areaIndex (3,4,7),false,(572647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[16, 70, 276, 39, 274, 36, 260],⟨areaIndex (5,6,7),true,(7077/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[231, 36, 272, 277, 312, 33],⟨areaIndex (0,2,7),true,(177741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[232, 37, 273, 278, 25, 24],⟨areaIndex (1,2,7),true,(3331/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[228, 258, 273, 276, 285, 18, 175],⟨areaIndex (3,4,7),true,(385851/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(385851/1000000)⟩, ⟨areaIndex (1,2,7),true,(3331/20000)⟩, ⟨areaIndex (0,2,7),true,(177741/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(7077/62500)⟩, ⟨areaIndex (3,4,7),false,(572647/1000000)⟩, ⟨areaIndex (0,1,7),true,(52509/500000)⟩,
   ⟨areaIndex (1,6,9),false,(543373/1000000)⟩, ⟨areaIndex (0,6,9),false,(101073/200000)⟩, ⟨areaIndex (0,5,6),true,(159493/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3621/20000)⟩, ⟨areaIndex (4,6,9),true,(257543/1000000)⟩, ⟨areaIndex (1,7,9),true,(9923/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[229, 259, 274, 277, 53, 264, 54],⟨areaIndex (4,5,7),true,(124831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 40, 268, 272, 283, 23, 275],⟨areaIndex (2,8,9),true,(17151/125000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 261],⟨areaIndex (1,4,9),true,(746459/1000000)⟩⟩, .regular ⟨.polynomial 61,[50, 11, 281],⟨areaIndex (0,2,5),true,(131143/250000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 42, 279],⟨areaIndex (0,2,8),true,(105169/250000)⟩⟩, .regular ⟨.polynomial 63,[60, 306, 20],⟨areaIndex (0,3,9),true,(14797/40000)⟩⟩,
   .regular ⟨.polynomial 79,[48, 35, 16],⟨areaIndex (0,4,9),true,(189259/250000)⟩⟩, .regular ⟨.polynomial 80,[15, 52, 10],⟨areaIndex (0,5,7),true,(477161/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 309, 267],⟨areaIndex (0,6,7),false,(63873/200000)⟩⟩, .regular ⟨.polynomial 64,[22, 302, 55],⟨areaIndex (1,2,4),true,(550067/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 24, 285],⟨areaIndex (1,2,8),true,(78409/200000)⟩⟩, .regular ⟨.polynomial 82,[55, 22, 270],⟨areaIndex (1,6,9),true,(388579/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(388579/1000000)⟩, ⟨areaIndex (1,2,8),true,(78409/200000)⟩, ⟨areaIndex (1,2,4),true,(550067/1000000)⟩,
   ⟨areaIndex (0,6,7),false,(63873/200000)⟩, ⟨areaIndex (0,5,7),true,(477161/1000000)⟩, ⟨areaIndex (0,4,9),true,(189259/250000)⟩,
   ⟨areaIndex (0,3,9),true,(14797/40000)⟩, ⟨areaIndex (0,2,8),true,(105169/250000)⟩, ⟨areaIndex (0,2,5),true,(131143/250000)⟩,
   ⟨areaIndex (1,4,9),true,(746459/1000000)⟩, ⟨areaIndex (2,8,9),true,(17151/125000)⟩, ⟨areaIndex (4,5,7),true,(124831/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 1,[292, 286, 21],⟨areaIndex (2,4,9),true,(7341/20000)⟩⟩, .regular ⟨.polynomial 66,[337, 6, 335, 34, 269],⟨areaIndex (0,1,9),true,(843/8000)⟩⟩,
   .regular ⟨.polynomial 3,[329, 289, 9, 294, 248],⟨areaIndex (0,2,7),true,(177969/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 290, 4, 295, 249],⟨areaIndex (1,2,7),true,(171599/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[323, 277, 9, 278, 266],⟨areaIndex (4,5,9),true,(6907/50000)⟩⟩, .regular ⟨.polynomial 67,[303, 281, 63, 290, 29],⟨areaIndex (2,4,5),true,(91017/500000)⟩⟩,
   .regular ⟨.polynomial 83,[338, 28, 47, 311, 24],⟨areaIndex (0,4,6),true,(110903/1000000)⟩⟩, .regular ⟨.polynomial 84,[11, 278, 320, 22, 10],⟨areaIndex (5,7,9),true,(42981/250000)⟩⟩,
   .regular ⟨.polynomial 68,[6, 29, 321, 17, 269],⟨areaIndex (1,7,9),true,(100557/1000000)⟩⟩, .regular ⟨.polynomial 69,[14, 280, 322, 31, 28],⟨areaIndex (4,7,9),true,(46677/250000)⟩⟩,
   .regular ⟨.polynomial 19,[284, 16, 283, 333, 5, 331, 274],⟨areaIndex (5,8,9),true,(135871/1000000)⟩⟩, .regular ⟨.polynomial 85,[13, 52, 10, 343, 321, 4, 263],⟨areaIndex (0,2,6),true,(289977/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(289977/1000000)⟩, ⟨areaIndex (5,8,9),true,(135871/1000000)⟩, ⟨areaIndex (4,7,9),true,(46677/250000)⟩,
   ⟨areaIndex (1,7,9),true,(100557/1000000)⟩, ⟨areaIndex (5,7,9),true,(42981/250000)⟩, ⟨areaIndex (0,4,6),true,(110903/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(91017/500000)⟩, ⟨areaIndex (4,5,9),true,(6907/50000)⟩, ⟨areaIndex (1,2,7),true,(171599/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(177969/1000000)⟩, ⟨areaIndex (0,1,9),true,(843/8000)⟩, ⟨areaIndex (2,4,9),true,(7341/20000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 70,[6, 53, 288, 45, 302, 17, 272],⟨areaIndex (2,4,6),true,(1761/10000)⟩⟩, .regular ⟨.polynomial 32,[284, 340, 326, 0, 54, 305, 258],⟨areaIndex (0,6,7),true,(20641/100000)⟩⟩,
   .regular ⟨.polynomial 33,[285, 16, 5, 1, 14, 306, 259],⟨areaIndex (1,6,7),true,(103767/500000)⟩⟩, .regular ⟨.polynomial 86,[339, 302, 298, 12, 336, 307, 277],⟨areaIndex (2,3,7),true,(78409/500000)⟩⟩,
   .regular ⟨.polynomial 71,[344, 290, 339, 51, 24, 299, 197],⟨areaIndex (0,4,8),true,(395113/1000000)⟩⟩, .regular ⟨.polynomial 39,[352, 7, 324, 22, 34, 205, 269],⟨areaIndex (0,3,7),true,(148793/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[346, 294, 316, 38, 342, 308, 286],⟨areaIndex (3,5,6),true,(273909/1000000)⟩⟩, .regular ⟨.polynomial 73,[311, 47, 306, 41, 54, 290, 260],⟨areaIndex (4,7,8),true,(39791/200000)⟩⟩,
   .regular ⟨.polynomial 74,[355, 0, 344, 46, 354, 299, 274],⟨areaIndex (0,7,8),true,(2396/15625)⟩⟩, .regular ⟨.polynomial 87,[209, 308, 20, 300, 315, 1, 53],⟨areaIndex (7,8,9),true,(1497/15625)⟩⟩,
   .regular ⟨.polynomial 91,[10, 15, 9],⟨areaIndex (0,2,4),true,(28849/50000)⟩⟩, .regular ⟨.polynomial 44,[20, 2, 310],⟨areaIndex (0,2,8),true,(424313/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(424313/1000000)⟩, ⟨areaIndex (0,2,4),true,(28849/50000)⟩, ⟨areaIndex (7,8,9),true,(1497/15625)⟩,
   ⟨areaIndex (0,7,8),true,(2396/15625)⟩, ⟨areaIndex (4,7,8),true,(39791/200000)⟩, ⟨areaIndex (3,5,6),true,(273909/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(148793/1000000)⟩, ⟨areaIndex (0,4,8),true,(395113/1000000)⟩, ⟨areaIndex (2,3,7),true,(78409/500000)⟩,
   ⟨areaIndex (1,6,7),true,(103767/500000)⟩, ⟨areaIndex (0,6,7),true,(20641/100000)⟩, ⟨areaIndex (2,4,6),true,(1761/10000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 75,[6, 337, 51],⟨areaIndex (0,3,9),true,(185041/500000)⟩⟩, .regular ⟨.polynomial 45,[18, 11, 55],⟨areaIndex (0,4,7),true,(231961/500000)⟩⟩,
   .regular ⟨.polynomial 88,[19, 67, 48],⟨areaIndex (0,4,9),true,(379441/500000)⟩⟩, .regular ⟨.polynomial 89,[47, 13, 42],⟨areaIndex (0,5,7),true,(95827/200000)⟩⟩,
   .regular ⟨.polynomial 90,[288, 341, 20],⟨areaIndex (0,5,7),false,(305861/500000)⟩⟩, .regular ⟨.polynomial 90,[1, 342, 21],⟨areaIndex (0,5,9),true,(744059/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 343, 301],⟨areaIndex (0,6,9),true,(39241/100000)⟩⟩, .regular ⟨.polynomial 76,[10, 344, 9],⟨areaIndex (0,8,9),true,(42769/125000)⟩⟩,
   .regular ⟨.polynomial 77,[57, 337, 19],⟨areaIndex (1,2,4),true,(138849/250000)⟩⟩, .regular ⟨.polynomial 47,[29, 59, 320],⟨areaIndex (1,2,8),true,(198547/500000)⟩⟩,
   .regular ⟨.polynomial 48,[339, 19, 64],⟨areaIndex (1,4,7),true,(447143/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 26, 306],⟨areaIndex (1,6,9),true,(401091/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(401091/1000000)⟩, ⟨areaIndex (1,4,7),true,(447143/1000000)⟩, ⟨areaIndex (1,2,8),true,(198547/500000)⟩,
   ⟨areaIndex (1,2,4),true,(138849/250000)⟩, ⟨areaIndex (0,8,9),true,(42769/125000)⟩, ⟨areaIndex (0,6,9),true,(39241/100000)⟩,
   ⟨areaIndex (0,5,9),true,(744059/1000000)⟩, ⟨areaIndex (0,5,7),false,(305861/500000)⟩, ⟨areaIndex (0,5,7),true,(95827/200000)⟩,
   ⟨areaIndex (0,4,9),true,(379441/500000)⟩, ⟨areaIndex (0,4,7),true,(231961/500000)⟩, ⟨areaIndex (0,3,9),true,(185041/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[328, 323, 16],⟨areaIndex (2,4,8),true,(76991/200000)⟩⟩, .regular ⟨.polynomial 52,[329, 323, 27],⟨areaIndex (2,4,9),true,(93177/250000)⟩⟩,
   .support 55 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [326, 57] ⟨areaIndex (0,2,9),true,(141173/1000000)⟩, .regular ⟨.polynomial 78,[33],⟨areaIndex (2,3,4),false,(408983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[307, 330, 60, 28, 14, 332, 51],⟨areaIndex (4,6,7),true,(149579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[308, 331, 61, 29, 14, 3, 36],⟨areaIndex (4,6,9),true,(261247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[309, 332, 62, 30, 10, 52, 31],⟨areaIndex (6,8,9),true,(16097/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[309, 330, 22, 40, 18, 337, 320],⟨areaIndex (3,7,9),true,(32087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[308, 327, 27, 365, 61, 351, 9],⟨areaIndex (1,7,8),true,(134387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,4, false⟩,[306, 3, 14, 38, 306],⟨areaIndex (0,4,6),false,(226423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[307, 4, 15, 39, 382, 13, 356],⟨areaIndex (1,2,6),true,(299173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[308, 5, 16, 40, 311, 287],⟨areaIndex (3,4,6),false,(43969/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(43969/100000)⟩, ⟨areaIndex (1,2,6),true,(299173/1000000)⟩, ⟨areaIndex (0,4,6),false,(226423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(134387/1000000)⟩, ⟨areaIndex (3,7,9),true,(32087/250000)⟩, ⟨areaIndex (6,8,9),true,(16097/100000)⟩,
   ⟨areaIndex (4,6,9),true,(261247/1000000)⟩, ⟨areaIndex (4,6,7),true,(149579/1000000)⟩, ⟨areaIndex (2,3,4),false,(408983/500000)⟩,
   ⟨areaIndex (0,2,9),true,(141173/1000000)⟩, ⟨areaIndex (2,4,9),true,(93177/250000)⟩, ⟨areaIndex (2,4,8),true,(76991/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[309, 38, 361, 22, 46, 57],⟨areaIndex (1,7,9),true,(20247/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[20, 64, 35, 69, 22, 44, 39],⟨areaIndex (4,6,9),true,(33213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[69, 321, 363, 36, 4, 311],⟨areaIndex (0,4,7),false,(298917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[70, 322, 364, 37, 24, 1],⟨areaIndex (4,7,9),true,(188549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[304, 2, 16, 357, 385, 371, 22],⟨areaIndex (0,5,6),true,(160733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[305, 3, 17, 358, 51, 314],⟨areaIndex (0,6,9),false,(495607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[306, 4, 18, 359, 306],⟨areaIndex (1,6,9),false,(133803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[15, 67, 347, 39, 391, 390, 389],⟨areaIndex (0,1,7),true,(26271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[16, 68, 348, 40, 16],⟨areaIndex (3,4,7),false,(142037/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[17, 69, 349, 41, 347, 38, 333],⟨areaIndex (5,6,7),true,(3549/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[18, 341, 21, 353, 394, 393, 392],⟨areaIndex (0,1,8),true,(135271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[305, 39, 346, 351, 36, 35],⟨areaIndex (0,2,7),true,(91189/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(91189/500000)⟩, ⟨areaIndex (0,1,8),true,(135271/1000000)⟩, ⟨areaIndex (5,6,7),true,(3549/31250)⟩,
   ⟨areaIndex (3,4,7),false,(142037/250000)⟩, ⟨areaIndex (0,1,7),true,(26271/250000)⟩, ⟨areaIndex (1,6,9),false,(133803/250000)⟩,
   ⟨areaIndex (0,6,9),false,(495607/1000000)⟩, ⟨areaIndex (0,5,6),true,(160733/1000000)⟩, ⟨areaIndex (4,7,9),true,(188549/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(298917/500000)⟩, ⟨areaIndex (4,6,9),true,(33213/125000)⟩, ⟨areaIndex (1,7,9),true,(20247/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[306, 40, 347, 352, 27, 26],⟨areaIndex (1,2,7),true,(173489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[302, 332, 347, 350, 55, 337, 56],⟨areaIndex (4,5,7),true,(126527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 42, 341, 345, 356, 24, 348],⟨areaIndex (2,8,9),true,(27757/200000)⟩⟩, .regular ⟨.polynomial 61,[51, 10, 353],⟨areaIndex (0,2,5),true,(54371/100000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 43, 351],⟨areaIndex (0,2,8),true,(214361/500000)⟩⟩, .regular ⟨.polynomial 63,[47, 378, 21],⟨areaIndex (0,3,9),true,(370141/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[59, 35, 16],⟨areaIndex (0,4,9),true,(769017/1000000)⟩⟩, .regular ⟨.polynomial 80,[14, 53, 9],⟨areaIndex (0,5,7),true,(480711/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[14, 381, 339],⟨areaIndex (0,6,7),false,(309607/1000000)⟩⟩, .regular ⟨.polynomial 64,[22, 374, 56],⟨areaIndex (1,2,4),true,(568273/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 25, 357],⟨areaIndex (1,2,8),true,(100219/250000)⟩⟩, .regular ⟨.polynomial 92,[376, 35, 21],⟨areaIndex (1,4,9),true,(151959/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(151959/200000)⟩, ⟨areaIndex (1,2,8),true,(100219/250000)⟩, ⟨areaIndex (1,2,4),true,(568273/1000000)⟩,
   ⟨areaIndex (0,6,7),false,(309607/1000000)⟩, ⟨areaIndex (0,5,7),true,(480711/1000000)⟩, ⟨areaIndex (0,4,9),true,(769017/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(370141/1000000)⟩, ⟨areaIndex (0,2,8),true,(214361/500000)⟩, ⟨areaIndex (0,2,5),true,(54371/100000)⟩,
   ⟨areaIndex (2,8,9),true,(27757/200000)⟩, ⟨areaIndex (4,5,7),true,(126527/1000000)⟩, ⟨areaIndex (1,2,7),true,(173489/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 82,[57, 23, 343],⟨areaIndex (1,6,9),true,(401769/1000000)⟩⟩, .regular ⟨.polynomial 1,[365, 359, 21],⟨areaIndex (2,4,9),true,(374549/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[410, 7, 408, 35, 342],⟨areaIndex (0,1,9),true,(107077/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 362, 10, 367, 321],⟨areaIndex (0,2,7),true,(183181/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 363, 5, 368, 322],⟨areaIndex (1,2,7),true,(44131/250000)⟩⟩, .regular ⟨.polynomial 93,[369, 14, 3, 364, 323],⟨areaIndex (2,7,9),true,(187/2000)⟩⟩,
   .regular ⟨.polynomial 12,[397, 351, 11, 352, 340],⟨areaIndex (4,5,9),true,(140087/1000000)⟩⟩, .regular ⟨.polynomial 67,[377, 355, 66, 364, 31],⟨areaIndex (2,4,5),true,(184037/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[412, 30, 49, 385, 25],⟨areaIndex (0,4,6),true,(22871/200000)⟩⟩, .regular ⟨.polynomial 84,[13, 352, 394, 23, 12],⟨areaIndex (5,7,9),true,(17851/100000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 30, 395, 10, 343],⟨areaIndex (1,7,9),true,(103229/1000000)⟩⟩, .regular ⟨.polynomial 69,[16, 354, 396, 33, 29],⟨areaIndex (4,7,9),true,(48541/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(48541/250000)⟩, ⟨areaIndex (1,7,9),true,(103229/1000000)⟩, ⟨areaIndex (5,7,9),true,(17851/100000)⟩,
   ⟨areaIndex (0,4,6),true,(22871/200000)⟩, ⟨areaIndex (2,4,5),true,(184037/1000000)⟩, ⟨areaIndex (4,5,9),true,(140087/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(187/2000)⟩, ⟨areaIndex (1,2,7),true,(44131/250000)⟩, ⟨areaIndex (0,2,7),true,(183181/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(107077/1000000)⟩, ⟨areaIndex (2,4,9),true,(374549/1000000)⟩, ⟨areaIndex (1,6,9),true,(401769/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 19,[358, 18, 357, 407, 5, 405, 348],⟨areaIndex (5,8,9),true,(34029/250000)⟩⟩, .regular ⟨.polynomial 94,[27, 18, 356, 404, 3, 4, 34],⟨areaIndex (5,6,9),true,(194699/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 55, 12, 418, 396, 5, 338],⟨areaIndex (0,2,6),true,(300323/1000000)⟩⟩, .regular ⟨.polynomial 70,[7, 56, 363, 48, 377, 20, 347],⟨areaIndex (2,4,6),true,(89469/500000)⟩⟩,
   .regular ⟨.polynomial 32,[359, 65, 401, 0, 57, 380, 333],⟨areaIndex (0,6,7),true,(52769/250000)⟩⟩, .regular ⟨.polynomial 33,[360, 19, 6, 1, 16, 381, 334],⟨areaIndex (1,6,7),true,(107407/500000)⟩⟩,
   .regular ⟨.polynomial 86,[414, 377, 373, 14, 411, 382, 352],⟨areaIndex (2,3,7),true,(31533/200000)⟩⟩, .regular ⟨.polynomial 71,[419, 365, 414, 54, 27, 374, 272],⟨areaIndex (0,4,8),true,(8021/20000)⟩⟩,
   .regular ⟨.polynomial 39,[427, 8, 399, 25, 36, 280, 344],⟨areaIndex (0,3,7),true,(75769/500000)⟩⟩, .regular ⟨.polynomial 95,[37, 366, 48, 26, 34, 9, 345],⟨areaIndex (0,7,8),true,(38981/250000)⟩⟩,
   .regular ⟨.polynomial 40,[422, 370, 392, 41, 418, 384, 362],⟨areaIndex (3,5,6),true,(10999/40000)⟩⟩, .regular ⟨.polynomial 73,[387, 52, 382, 45, 58, 366, 336],⟨areaIndex (4,7,8),true,(202809/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(202809/1000000)⟩, ⟨areaIndex (3,5,6),true,(10999/40000)⟩, ⟨areaIndex (0,7,8),true,(38981/250000)⟩,
   ⟨areaIndex (0,3,7),true,(75769/500000)⟩, ⟨areaIndex (0,4,8),true,(8021/20000)⟩, ⟨areaIndex (2,3,7),true,(31533/200000)⟩,
   ⟨areaIndex (1,6,7),true,(107407/500000)⟩, ⟨areaIndex (0,6,7),true,(52769/250000)⟩, ⟨areaIndex (2,4,6),true,(89469/500000)⟩,
   ⟨areaIndex (0,2,6),true,(300323/1000000)⟩, ⟨areaIndex (5,6,9),true,(194699/1000000)⟩, ⟨areaIndex (5,8,9),true,(34029/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 87,[284, 383, 22, 375, 390, 0, 56],⟨areaIndex (7,8,9),true,(97597/1000000)⟩⟩, .regular ⟨.polynomial 91,[10, 16, 9],⟨areaIndex (0,2,4),true,(37101/62500)⟩⟩,
   .regular ⟨.polynomial 44,[22, 4, 385],⟨areaIndex (0,2,8),true,(86421/200000)⟩⟩, .regular ⟨.polynomial 75,[6, 412, 55],⟨areaIndex (0,3,9),true,(186443/500000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 11, 59],⟨areaIndex (0,4,7),true,(47501/100000)⟩⟩, .regular ⟨.polynomial 88,[20, 70, 51],⟨areaIndex (0,4,9),true,(772469/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[49, 13, 44],⟨areaIndex (0,5,7),true,(485377/1000000)⟩⟩, .regular ⟨.polynomial 90,[363, 416, 21],⟨areaIndex (0,5,7),false,(37821/62500)⟩⟩,
   .regular ⟨.polynomial 90,[1, 417, 22],⟨areaIndex (0,5,9),true,(756887/1000000)⟩⟩, .regular ⟨.polynomial 46,[16, 418, 376],⟨areaIndex (0,6,9),true,(99269/250000)⟩⟩,
   .regular ⟨.polynomial 76,[12, 419, 9],⟨areaIndex (0,8,9),true,(346521/1000000)⟩⟩, .regular ⟨.polynomial 77,[60, 412, 19],⟨areaIndex (1,2,4),true,(571111/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(571111/1000000)⟩, ⟨areaIndex (0,8,9),true,(346521/1000000)⟩, ⟨areaIndex (0,6,9),true,(99269/250000)⟩,
   ⟨areaIndex (0,5,9),true,(756887/1000000)⟩, ⟨areaIndex (0,5,7),false,(37821/62500)⟩, ⟨areaIndex (0,5,7),true,(485377/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(772469/1000000)⟩, ⟨areaIndex (0,4,7),true,(47501/100000)⟩, ⟨areaIndex (0,3,9),true,(186443/500000)⟩,
   ⟨areaIndex (0,2,8),true,(86421/200000)⟩, ⟨areaIndex (0,2,4),true,(37101/62500)⟩, ⟨areaIndex (7,8,9),true,(97597/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[31, 63, 395],⟨areaIndex (1,2,8),true,(403911/1000000)⟩⟩, .regular ⟨.polynomial 48,[414, 19, 68],⟨areaIndex (1,4,7),true,(457393/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[415, 37, 60],⟨areaIndex (1,4,9),true,(760473/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 28, 382],⟨areaIndex (1,6,9),true,(411043/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[72, 359, 38],⟨areaIndex (3,4,9),false,(27363/40000)⟩⟩, .regular ⟨.polynomial 51,[405, 400, 17],⟨areaIndex (2,4,8),true,(388809/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[406, 36, 30],⟨areaIndex (2,4,9),true,(47583/125000)⟩⟩, .regular ⟨.polynomial 98,[404, 37, 386],⟨areaIndex (2,6,9),true,(559/2000)⟩⟩,
   .regular ⟨.polynomial 99,[399, 395, 20],⟨areaIndex (3,4,7),true,(388809/1000000)⟩⟩, .support 55 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 63] ⟨areaIndex (0,2,9),true,(36023/250000)⟩,
   .regular ⟨.polynomial 78,[38],⟨areaIndex (2,3,4),false,(815963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[386, 409, 66, 32, 18, 411, 57],⟨areaIndex (4,6,7),true,(75999/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(75999/500000)⟩, ⟨areaIndex (2,3,4),false,(815963/1000000)⟩, ⟨areaIndex (0,2,9),true,(36023/250000)⟩,
   ⟨areaIndex (3,4,7),true,(388809/1000000)⟩, ⟨areaIndex (2,6,9),true,(559/2000)⟩, ⟨areaIndex (2,4,9),true,(47583/125000)⟩,
   ⟨areaIndex (2,4,8),true,(388809/1000000)⟩, ⟨areaIndex (3,4,9),false,(27363/40000)⟩, ⟨areaIndex (1,6,9),true,(411043/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(760473/1000000)⟩, ⟨areaIndex (1,4,7),true,(457393/1000000)⟩, ⟨areaIndex (1,2,8),true,(403911/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[387, 410, 67, 33, 18, 5, 41],⟨areaIndex (4,6,9),true,(13311/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[388, 411, 68, 34, 14, 58, 36],⟨areaIndex (6,8,9),true,(16199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[388, 409, 28, 46, 22, 416, 399],⟨areaIndex (3,7,9),true,(64353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[387, 406, 31, 444, 67, 430, 13],⟨areaIndex (1,7,8),true,(135553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,4, false⟩,[385, 3, 18, 43, 385],⟨areaIndex (0,4,6),false,(13549/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[386, 4, 19, 44, 461, 17, 435],⟨areaIndex (1,2,6),true,(154357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[387, 5, 20, 45, 390, 13],⟨areaIndex (3,4,6),false,(433533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,4,9, false⟩,[388, 6, 21, 46, 388],⟨areaIndex (4,6,9),false,(368649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[389, 44, 441, 27, 53, 17],⟨areaIndex (1,7,9),true,(6499/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[25, 71, 40, 76, 27, 50, 45],⟨areaIndex (4,6,9),true,(273131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[76, 401, 443, 41, 5, 391],⟨areaIndex (0,4,7),false,(147617/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[77, 402, 444, 42, 29, 1],⟨areaIndex (4,7,9),true,(39241/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(39241/200000)⟩, ⟨areaIndex (0,4,7),false,(147617/250000)⟩, ⟨areaIndex (4,6,9),true,(273131/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(6499/62500)⟩, ⟨areaIndex (4,6,9),false,(368649/1000000)⟩, ⟨areaIndex (3,4,6),false,(433533/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(154357/500000)⟩, ⟨areaIndex (0,4,6),false,(13549/62500)⟩, ⟨areaIndex (1,7,8),true,(135553/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64353/500000)⟩, ⟨areaIndex (6,8,9),true,(16199/100000)⟩, ⟨areaIndex (4,6,9),true,(13311/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[384, 2, 20, 437, 465, 451, 27],⟨areaIndex (0,5,6),true,(40517/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[385, 3, 21, 438, 58, 394],⟨areaIndex (0,6,9),false,(4869/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[386, 4, 22, 439, 386],⟨areaIndex (1,6,9),false,(105557/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[16, 18, 427, 44, 471, 470, 469],⟨areaIndex (0,1,7),true,(105127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[17, 19, 428, 45, 17],⟨areaIndex (3,4,7),false,(282649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[18, 20, 429, 46, 427, 42, 413],⟨areaIndex (5,6,7),true,(5687/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[19, 421, 24, 433, 474, 473, 472],⟨areaIndex (0,1,8),true,(33943/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[385, 43, 426, 431, 41, 40],⟨areaIndex (0,2,7),true,(46707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[386, 44, 427, 432, 32, 31],⟨areaIndex (1,2,7),true,(177593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[387, 45, 428, 433, 26, 78],⟨areaIndex (2,7,9),true,(47307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[383, 413, 0, 431, 62, 418, 63],⟨areaIndex (4,5,7),true,(63757/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 47, 422, 426, 437, 28, 1],⟨areaIndex (2,8,9),true,(14059/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(14059/100000)⟩, ⟨areaIndex (4,5,7),true,(63757/500000)⟩, ⟨areaIndex (2,7,9),true,(47307/500000)⟩,
   ⟨areaIndex (1,2,7),true,(177593/1000000)⟩, ⟨areaIndex (0,2,7),true,(46707/250000)⟩, ⟨areaIndex (0,1,8),true,(33943/250000)⟩,
   ⟨areaIndex (5,6,7),true,(5687/50000)⟩, ⟨areaIndex (3,4,7),false,(282649/500000)⟩, ⟨areaIndex (0,1,7),true,(105127/1000000)⟩,
   ⟨areaIndex (1,6,9),false,(105557/200000)⟩, ⟨areaIndex (0,6,9),false,(4869/10000)⟩, ⟨areaIndex (0,5,6),true,(40517/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 100,[4, 51, 53],⟨areaIndex (0,2,3),true,(496031/1000000)⟩⟩, .regular ⟨.polynomial 61,[58, 12, 435],⟨areaIndex (0,2,5),true,(555391/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 52, 433],⟨areaIndex (0,2,8),true,(54469/125000)⟩⟩, .regular ⟨.polynomial 63,[54, 460, 24],⟨areaIndex (0,3,9),true,(93311/250000)⟩⟩,
   .regular ⟨.polynomial 79,[67, 42, 18],⟨areaIndex (0,4,9),true,(392281/500000)⟩⟩, .regular ⟨.polynomial 80,[16, 60, 11],⟨areaIndex (0,5,7),true,(121721/250000)⟩⟩,
   .regular ⟨.polynomial 81,[16, 463, 421],⟨areaIndex (0,6,7),false,(3009/10000)⟩⟩, .regular ⟨.polynomial 101,[10, 458, 60],⟨areaIndex (1,2,3),true,(214129/500000)⟩⟩,
   .regular ⟨.polynomial 64,[26, 457, 64],⟨areaIndex (1,2,4),true,(145163/250000)⟩⟩, .regular ⟨.polynomial 0,[12, 29, 440],⟨areaIndex (1,2,8),true,(203073/500000)⟩⟩,
   .regular ⟨.polynomial 102,[459, 64, 34],⟨areaIndex (1,4,7),true,(114953/250000)⟩⟩, .regular ⟨.polynomial 82,[65, 26, 426],⟨areaIndex (1,6,9),true,(205899/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(205899/500000)⟩, ⟨areaIndex (1,4,7),true,(114953/250000)⟩, ⟨areaIndex (1,2,8),true,(203073/500000)⟩,
   ⟨areaIndex (1,2,4),true,(145163/250000)⟩, ⟨areaIndex (1,2,3),true,(214129/500000)⟩, ⟨areaIndex (0,6,7),false,(3009/10000)⟩,
   ⟨areaIndex (0,5,7),true,(121721/250000)⟩, ⟨areaIndex (0,4,9),true,(392281/500000)⟩, ⟨areaIndex (0,3,9),true,(93311/250000)⟩,
   ⟨areaIndex (0,2,8),true,(54469/125000)⟩, ⟨areaIndex (0,2,5),true,(555391/1000000)⟩, ⟨areaIndex (0,2,3),true,(496031/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 1,[448, 14, 24],⟨areaIndex (2,4,9),true,(383819/1000000)⟩⟩, .regular ⟨.polynomial 66,[493, 8, 491, 39, 425],⟨areaIndex (0,1,9),true,(437/4000)⟩⟩,
   .regular ⟨.polynomial 3,[60, 445, 11, 450, 404],⟨areaIndex (0,2,7),true,(46873/250000)⟩⟩, .regular ⟨.polynomial 4,[6, 446, 5, 451, 405],⟨areaIndex (1,2,7),true,(89869/500000)⟩⟩,
   .regular ⟨.polynomial 93,[452, 16, 3, 447, 406],⟨areaIndex (2,7,9),true,(95517/1000000)⟩⟩, .regular ⟨.polynomial 12,[480, 434, 12, 435, 423],⟨areaIndex (4,5,9),true,(142613/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[460, 438, 74, 447, 35],⟨areaIndex (2,4,5),true,(187259/1000000)⟩⟩, .regular ⟨.polynomial 83,[495, 33, 57, 468, 28],⟨areaIndex (0,4,6),true,(23619/200000)⟩⟩,
   .regular ⟨.polynomial 103,[0, 78, 58, 440, 36],⟨areaIndex (0,5,6),true,(81271/500000)⟩⟩, .regular ⟨.polynomial 104,[0, 436, 59, 27, 14],⟨areaIndex (5,6,9),true,(200331/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[471, 0, 10, 442, 38],⟨areaIndex (1,5,6),true,(154423/1000000)⟩⟩, .regular ⟨.polynomial 106,[31, 35, 480, 12, 36],⟨areaIndex (1,7,9),true,(107353/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(107353/1000000)⟩, ⟨areaIndex (1,5,6),true,(154423/1000000)⟩, ⟨areaIndex (5,6,9),true,(200331/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(81271/500000)⟩, ⟨areaIndex (0,4,6),true,(23619/200000)⟩, ⟨areaIndex (2,4,5),true,(187259/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(142613/1000000)⟩, ⟨areaIndex (2,7,9),true,(95517/1000000)⟩, ⟨areaIndex (1,2,7),true,(89869/500000)⟩,
   ⟨areaIndex (0,2,7),true,(46873/250000)⟩, ⟨areaIndex (0,1,9),true,(437/4000)⟩, ⟨areaIndex (2,4,9),true,(383819/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 84,[18, 439, 481, 30, 17],⟨areaIndex (5,7,9),true,(46409/250000)⟩⟩, .regular ⟨.polynomial 69,[20, 440, 482, 39, 35],⟨areaIndex (4,7,9),true,(202023/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[444, 22, 443, 493, 8, 491, 434],⟨areaIndex (5,8,9),true,(8547/62500)⟩⟩, .regular ⟨.polynomial 94,[33, 22, 442, 490, 2, 7, 40],⟨areaIndex (5,6,9),true,(202903/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[19, 66, 15, 504, 482, 8, 424],⟨areaIndex (0,2,6),true,(155071/500000)⟩⟩, .regular ⟨.polynomial 70,[10, 67, 449, 55, 463, 24, 433],⟨areaIndex (2,4,6),true,(22917/125000)⟩⟩,
   .regular ⟨.polynomial 32,[445, 76, 487, 0, 68, 466, 419],⟨areaIndex (0,6,7),true,(1079/5000)⟩⟩, .regular ⟨.polynomial 33,[446, 22, 7, 1, 19, 467, 420],⟨areaIndex (1,6,7),true,(55331/250000)⟩⟩,
   .regular ⟨.polynomial 86,[500, 463, 459, 17, 497, 468, 438],⟨areaIndex (2,3,7),true,(79183/500000)⟩⟩, .regular ⟨.polynomial 71,[32, 451, 500, 63, 31, 460, 358],⟨areaIndex (0,4,8),true,(405309/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[42, 451, 54, 29, 39, 8, 430],⟨areaIndex (0,7,8),true,(160591/1000000)⟩⟩, .regular ⟨.polynomial 107,[27, 455, 477, 12, 488, 469, 436],⟨areaIndex (3,5,6),true,(138777/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(138777/500000)⟩, ⟨areaIndex (0,7,8),true,(160591/1000000)⟩, ⟨areaIndex (0,4,8),true,(405309/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(79183/500000)⟩, ⟨areaIndex (1,6,7),true,(55331/250000)⟩, ⟨areaIndex (0,6,7),true,(1079/5000)⟩,
   ⟨areaIndex (2,4,6),true,(22917/125000)⟩, ⟨areaIndex (0,2,6),true,(155071/500000)⟩, ⟨areaIndex (5,6,9),true,(202903/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(8547/62500)⟩, ⟨areaIndex (4,7,9),true,(202023/1000000)⟩, ⟨areaIndex (5,7,9),true,(46409/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 73,[472, 58, 467, 50, 66, 451, 421],⟨areaIndex (4,7,8),true,(205883/1000000)⟩⟩, .regular ⟨.polynomial 87,[369, 468, 24, 460, 475, 0, 62],⟨areaIndex (7,8,9),true,(24811/250000)⟩⟩,
   .regular ⟨.polynomial 91,[9, 18, 8],⟨areaIndex (0,2,4),true,(611573/1000000)⟩⟩, .regular ⟨.polynomial 108,[10, 18, 473],⟨areaIndex (0,2,5),true,(141421/250000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 5, 471],⟨areaIndex (0,2,8),true,(441083/1000000)⟩⟩, .regular ⟨.polynomial 45,[21, 10, 65],⟨areaIndex (0,4,7),true,(485893/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[22, 80, 56],⟨areaIndex (0,4,9),true,(394151/500000)⟩⟩, .regular ⟨.polynomial 89,[22, 12, 49],⟨areaIndex (0,5,7),true,(246041/500000)⟩⟩,
   .regular ⟨.polynomial 90,[448, 501, 19],⟨areaIndex (0,5,7),false,(59801/100000)⟩⟩, .regular ⟨.polynomial 90,[1, 502, 20],⟨areaIndex (0,5,9),true,(385359/500000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 503, 461],⟨areaIndex (0,6,9),true,(2009/5000)⟩⟩, .regular ⟨.polynomial 76,[12, 504, 9],⟨areaIndex (0,8,9),true,(70567/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(70567/200000)⟩, ⟨areaIndex (0,6,9),true,(2009/5000)⟩, ⟨areaIndex (0,5,9),true,(385359/500000)⟩,
   ⟨areaIndex (0,5,7),false,(59801/100000)⟩, ⟨areaIndex (0,5,7),true,(246041/500000)⟩, ⟨areaIndex (0,4,9),true,(394151/500000)⟩,
   ⟨areaIndex (0,4,7),true,(485893/1000000)⟩, ⟨areaIndex (0,2,8),true,(441083/1000000)⟩, ⟨areaIndex (0,2,5),true,(141421/250000)⟩,
   ⟨areaIndex (0,2,4),true,(611573/1000000)⟩, ⟨areaIndex (7,8,9),true,(24811/250000)⟩, ⟨areaIndex (4,7,8),true,(205883/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 77,[66, 497, 18],⟨areaIndex (1,2,4),true,(11701/20000)⟩⟩, .regular ⟨.polynomial 109,[448, 445, 36],⟨areaIndex (1,2,4),false,(193513/250000)⟩⟩,
   .regular ⟨.polynomial 47,[34, 70, 481],⟨areaIndex (1,2,8),true,(408291/1000000)⟩⟩, .regular ⟨.polynomial 48,[500, 19, 75],⟨areaIndex (1,4,7),true,(233161/500000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 28, 467],⟨areaIndex (1,6,9),true,(421677/1000000)⟩⟩, .regular ⟨.polynomial 97,[78, 444, 40],⟨areaIndex (3,4,9),false,(336401/500000)⟩⟩,
   .regular ⟨.polynomial 51,[490, 485, 17],⟨areaIndex (2,4,8),true,(391883/1000000)⟩⟩, .regular ⟨.polynomial 52,[491, 38, 29],⟨areaIndex (2,4,9),true,(19527/50000)⟩⟩,
   .regular ⟨.polynomial 98,[489, 39, 471],⟨areaIndex (2,6,9),true,(281517/1000000)⟩⟩, .regular ⟨.polynomial 99,[484, 480, 20],⟨areaIndex (3,4,7),true,(391883/1000000)⟩⟩,
   .support 55 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 68] ⟨areaIndex (0,2,9),true,(18441/125000)⟩, .regular ⟨.polynomial 78,[40],⟨areaIndex (2,3,4),false,(812741/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(812741/1000000)⟩, ⟨areaIndex (0,2,9),true,(18441/125000)⟩, ⟨areaIndex (3,4,7),true,(391883/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(281517/1000000)⟩, ⟨areaIndex (2,4,9),true,(19527/50000)⟩, ⟨areaIndex (2,4,8),true,(391883/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(336401/500000)⟩, ⟨areaIndex (1,6,9),true,(421677/1000000)⟩, ⟨areaIndex (1,4,7),true,(233161/500000)⟩,
   ⟨areaIndex (1,2,8),true,(408291/1000000)⟩, ⟨areaIndex (1,2,4),false,(193513/250000)⟩, ⟨areaIndex (1,2,4),true,(11701/20000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[471, 494, 39, 31, 18, 496, 61],⟨areaIndex (4,6,7),true,(15413/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[472, 495, 40, 32, 13, 61, 34],⟨areaIndex (6,8,9),true,(163561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[470, 489, 28, 527, 70, 513, 10],⟨areaIndex (1,7,8),true,(17071/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[468, 77, 16, 43, 543, 14, 517],⟨areaIndex (1,2,6),true,(63529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[469, 78, 17, 44, 472, 10],⟨areaIndex (3,4,6),false,(213507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,4,9, false⟩,[470, 79, 18, 45, 470],⟨areaIndex (4,6,9),false,(72037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,0,5, false⟩,[21, 72, 35, 45, 21],⟨areaIndex (0,5,6),false,(26847/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[22, 73, 36, 46, 24, 49, 41],⟨areaIndex (4,6,9),true,(281569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[78, 483, 525, 37, 1, 472],⟨areaIndex (0,5,7),false,(593039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[79, 484, 526, 38, 26, 1],⟨areaIndex (4,7,9),true,(204349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,2, true⟩,[466, 2, 17, 519, 550, 482, 479],⟨areaIndex (0,2,6),false,(118529/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[467, 3, 18, 520, 548, 534, 25],⟨areaIndex (0,5,6),true,(163507/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(163507/1000000)⟩, ⟨areaIndex (0,2,6),false,(118529/250000)⟩, ⟨areaIndex (4,7,9),true,(204349/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(593039/1000000)⟩, ⟨areaIndex (4,6,9),true,(281569/1000000)⟩, ⟨areaIndex (0,5,6),false,(26847/100000)⟩,
   ⟨areaIndex (4,6,9),false,(72037/200000)⟩, ⟨areaIndex (3,4,6),false,(213507/500000)⟩, ⟨areaIndex (1,2,6),true,(63529/200000)⟩,
   ⟨areaIndex (1,7,8),true,(17071/125000)⟩, ⟨areaIndex (6,8,9),true,(163561/1000000)⟩, ⟨areaIndex (4,6,7),true,(15413/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[468, 4, 19, 521, 58, 477],⟨areaIndex (0,6,9),false,(476897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[469, 5, 20, 522, 469],⟨areaIndex (1,6,9),false,(519347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,0,2, true⟩,[0, 489, 50, 42, 554, 3, 483],⟨areaIndex (0,2,7),false,(62043/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[15, 17, 511, 42, 555, 554, 553],⟨areaIndex (0,1,7),true,(105187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[16, 18, 512, 43, 16],⟨areaIndex (3,4,7),false,(4491/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[17, 19, 513, 44, 511, 41, 497],⟨areaIndex (5,6,7),true,(57059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[18, 505, 23, 517, 558, 557, 556],⟨areaIndex (0,1,8),true,(136261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[19, 506, 24, 518, 39, 546, 542],⟨areaIndex (0,5,8),true,(218437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[470, 43, 511, 516, 41, 39],⟨areaIndex (0,2,7),true,(95867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[471, 44, 512, 517, 32, 30],⟨areaIndex (1,2,7),true,(18093/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[472, 45, 513, 518, 26, 82],⟨areaIndex (2,7,9),true,(96741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[468, 498, 0, 516, 64, 503, 65],⟨areaIndex (4,5,7),true,(2579/20000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2579/20000)⟩, ⟨areaIndex (2,7,9),true,(96741/1000000)⟩, ⟨areaIndex (1,2,7),true,(18093/100000)⟩,
   ⟨areaIndex (0,2,7),true,(95867/500000)⟩, ⟨areaIndex (0,5,8),true,(218437/500000)⟩, ⟨areaIndex (0,1,8),true,(136261/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(57059/500000)⟩, ⟨areaIndex (3,4,7),false,(4491/8000)⟩, ⟨areaIndex (0,1,7),true,(105187/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(62043/200000)⟩, ⟨areaIndex (1,6,9),false,(519347/1000000)⟩, ⟨areaIndex (0,6,9),false,(476897/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[7, 47, 507, 511, 522, 28, 1],⟨areaIndex (2,8,9),true,(142911/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 50, 516],⟨areaIndex (0,2,8),true,(17813/40000)⟩⟩,
   .regular ⟨.polynomial 79,[66, 39, 18],⟨areaIndex (0,4,9),true,(100183/125000)⟩⟩, .regular ⟨.polynomial 110,[492, 544, 17],⟨areaIndex (0,4,7),false,(582731/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[16, 57, 10],⟨areaIndex (0,5,7),true,(19737/40000)⟩⟩, .regular ⟨.polynomial 81,[16, 546, 504],⟨areaIndex (0,6,7),false,(290897/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[8, 541, 57],⟨areaIndex (1,2,3),true,(54037/125000)⟩⟩, .regular ⟨.polynomial 64,[27, 540, 61],⟨areaIndex (1,2,4),true,(593981/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 29, 523],⟨areaIndex (1,2,8),true,(205249/500000)⟩⟩, .regular ⟨.polynomial 102,[542, 61, 32],⟨areaIndex (1,4,7),true,(234227/500000)⟩⟩,
   .regular ⟨.polynomial 1,[530, 11, 24],⟨areaIndex (2,4,9),true,(39409/100000)⟩⟩, .regular ⟨.polynomial 66,[575, 8, 573, 36, 507],⟨areaIndex (0,1,9),true,(111647/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(111647/1000000)⟩, ⟨areaIndex (2,4,9),true,(39409/100000)⟩, ⟨areaIndex (1,4,7),true,(234227/500000)⟩,
   ⟨areaIndex (1,2,8),true,(205249/500000)⟩, ⟨areaIndex (1,2,4),true,(593981/1000000)⟩, ⟨areaIndex (1,2,3),true,(54037/125000)⟩,
   ⟨areaIndex (0,6,7),false,(290897/1000000)⟩, ⟨areaIndex (0,5,7),true,(19737/40000)⟩, ⟨areaIndex (0,4,7),false,(582731/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(100183/125000)⟩, ⟨areaIndex (0,2,8),true,(17813/40000)⟩, ⟨areaIndex (2,8,9),true,(142911/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 3,[57, 527, 10, 532, 486],⟨areaIndex (0,2,7),true,(96253/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 528, 4, 533, 487],⟨areaIndex (1,2,7),true,(182959/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[534, 13, 3, 529, 488],⟨areaIndex (2,7,9),true,(97811/1000000)⟩⟩, .regular ⟨.polynomial 12,[562, 516, 12, 517, 505],⟨areaIndex (4,5,9),true,(1817/12500)⟩⟩,
   .regular ⟨.polynomial 67,[542, 520, 70, 529, 35],⟨areaIndex (2,4,5),true,(47769/250000)⟩⟩, .regular ⟨.polynomial 83,[577, 33, 54, 550, 27],⟨areaIndex (0,4,6),true,(122371/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[0, 74, 55, 522, 36],⟨areaIndex (0,5,6),true,(4317/25000)⟩⟩, .regular ⟨.polynomial 104,[0, 518, 56, 25, 13],⟨areaIndex (5,6,9),true,(21283/100000)⟩⟩,
   .regular ⟨.polynomial 105,[553, 0, 51, 524, 38],⟨areaIndex (1,5,6),true,(16383/100000)⟩⟩, .regular ⟨.polynomial 106,[29, 35, 562, 11, 17],⟨areaIndex (1,7,9),true,(3489/31250)⟩⟩,
   .regular ⟨.polynomial 84,[17, 521, 563, 28, 16],⟨areaIndex (5,7,9),true,(194231/1000000)⟩⟩, .regular ⟨.polynomial 69,[20, 522, 564, 39, 34],⟨areaIndex (4,7,9),true,(105601/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(105601/500000)⟩, ⟨areaIndex (5,7,9),true,(194231/1000000)⟩, ⟨areaIndex (1,7,9),true,(3489/31250)⟩,
   ⟨areaIndex (1,5,6),true,(16383/100000)⟩, ⟨areaIndex (5,6,9),true,(21283/100000)⟩, ⟨areaIndex (0,5,6),true,(4317/25000)⟩,
   ⟨areaIndex (0,4,6),true,(122371/1000000)⟩, ⟨areaIndex (2,4,5),true,(47769/250000)⟩, ⟨areaIndex (4,5,9),true,(1817/12500)⟩,
   ⟨areaIndex (2,7,9),true,(97811/1000000)⟩, ⟨areaIndex (1,2,7),true,(182959/1000000)⟩, ⟨areaIndex (0,2,7),true,(96253/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 111,[565, 46, 60, 523, 35],⟨areaIndex (7,8,9),true,(50351/500000)⟩⟩, .regular ⟨.polynomial 85,[17, 62, 14, 585, 563, 7, 505],⟨areaIndex (0,2,6),true,(64143/200000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 63, 530, 51, 544, 23, 514],⟨areaIndex (2,4,6),true,(47063/250000)⟩⟩, .regular ⟨.polynomial 32,[526, 72, 568, 0, 64, 547, 500],⟨areaIndex (0,6,7),true,(220873/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[527, 20, 6, 1, 59, 548, 501],⟨areaIndex (1,6,7),true,(228231/1000000)⟩⟩, .regular ⟨.polynomial 112,[4, 2, 51, 549, 528, 58, 502],⟨areaIndex (6,7,8),true,(69783/500000)⟩⟩,
   .regular ⟨.polynomial 86,[582, 545, 541, 17, 579, 550, 520],⟨areaIndex (2,3,7),true,(7959/50000)⟩⟩, .regular ⟨.polynomial 95,[39, 532, 52, 28, 36, 7, 511],⟨areaIndex (0,7,8),true,(8279/50000)⟩⟩,
   .regular ⟨.polynomial 107,[25, 536, 558, 11, 569, 550, 66],⟨areaIndex (3,5,6),true,(28699/100000)⟩⟩, .regular ⟨.polynomial 113,[15, 10, 70, 33, 30, 39, 48],⟨areaIndex (4,6,9),true,(28167/100000)⟩⟩,
   .regular ⟨.polynomial 73,[554, 56, 549, 0, 63, 533, 503],⟨areaIndex (4,7,8),true,(209177/1000000)⟩⟩, .regular ⟨.polynomial 87,[451, 550, 24, 542, 557, 0, 59],⟨areaIndex (7,8,9),true,(10119/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(10119/100000)⟩, ⟨areaIndex (4,7,8),true,(209177/1000000)⟩, ⟨areaIndex (4,6,9),true,(28167/100000)⟩,
   ⟨areaIndex (3,5,6),true,(28699/100000)⟩, ⟨areaIndex (0,7,8),true,(8279/50000)⟩, ⟨areaIndex (2,3,7),true,(7959/50000)⟩,
   ⟨areaIndex (6,7,8),true,(69783/500000)⟩, ⟨areaIndex (1,6,7),true,(228231/1000000)⟩, ⟨areaIndex (0,6,7),true,(220873/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(47063/250000)⟩, ⟨areaIndex (0,2,6),true,(64143/200000)⟩, ⟨areaIndex (7,8,9),true,(50351/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 114,[45, 32, 556],⟨areaIndex (0,2,4),false,(399973/500000)⟩⟩, .regular ⟨.polynomial 45,[19, 9, 60],⟨areaIndex (0,4,7),true,(248687/500000)⟩⟩,
   .regular ⟨.polynomial 88,[20, 527, 4],⟨areaIndex (0,6,9),false,(476039/1000000)⟩⟩, .regular ⟨.polynomial 88,[21, 76, 5],⟨areaIndex (0,4,9),true,(805841/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[529, 581, 16],⟨areaIndex (0,4,7),false,(287939/500000)⟩⟩, .regular ⟨.polynomial 89,[22, 13, 47],⟨areaIndex (0,5,7),true,(507671/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[530, 583, 19],⟨areaIndex (0,5,7),false,(117883/200000)⟩⟩, .regular ⟨.polynomial 90,[1, 584, 20],⟨areaIndex (0,5,9),true,(397451/500000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 585, 543],⟨areaIndex (0,6,9),true,(406873/1000000)⟩⟩, .regular ⟨.polynomial 76,[13, 586, 9],⟨areaIndex (0,8,9),true,(35977/100000)⟩⟩,
   .regular ⟨.polynomial 77,[66, 579, 19],⟨areaIndex (1,2,4),true,(598897/1000000)⟩⟩, .regular ⟨.polynomial 109,[0, 527, 36],⟨areaIndex (1,2,9),true,(99071/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(99071/1000000)⟩, ⟨areaIndex (1,2,4),true,(598897/1000000)⟩, ⟨areaIndex (0,8,9),true,(35977/100000)⟩,
   ⟨areaIndex (0,6,9),true,(406873/1000000)⟩, ⟨areaIndex (0,5,9),true,(397451/500000)⟩, ⟨areaIndex (0,5,7),false,(117883/200000)⟩,
   ⟨areaIndex (0,5,7),true,(507671/1000000)⟩, ⟨areaIndex (0,4,7),false,(287939/500000)⟩, ⟨areaIndex (0,4,9),true,(805841/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(476039/1000000)⟩, ⟨areaIndex (0,4,7),true,(248687/500000)⟩, ⟨areaIndex (0,2,4),false,(399973/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 47,[34, 69, 563],⟨areaIndex (1,2,8),true,(412527/1000000)⟩⟩, .regular ⟨.polynomial 116,[28, 20, 55],⟨areaIndex (1,5,7),true,(506179/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 28, 549],⟨areaIndex (1,6,9),true,(432879/1000000)⟩⟩, .regular ⟨.polynomial 97,[75, 526, 40],⟨areaIndex (3,4,9),false,(659309/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[572, 567, 17],⟨areaIndex (2,4,8),true,(395177/1000000)⟩⟩, .regular ⟨.polynomial 52,[573, 38, 29],⟨areaIndex (2,4,9),true,(402013/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[571, 569, 24],⟨areaIndex (2,6,8),true,(162783/500000)⟩⟩, .regular ⟨.polynomial 98,[572, 40, 554],⟨areaIndex (2,6,9),true,(283811/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[567, 563, 21],⟨areaIndex (3,4,7),true,(395177/1000000)⟩⟩, .support 55 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 18] ⟨areaIndex (0,2,9),true,(151743/1000000)⟩,
   .regular ⟨.polynomial 78,[41],⟨areaIndex (2,3,4),false,(202231/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[554, 577, 40, 33, 21, 579, 59],⟨areaIndex (4,6,7),true,(156579/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(156579/1000000)⟩, ⟨areaIndex (2,3,4),false,(202231/250000)⟩, ⟨areaIndex (0,2,9),true,(151743/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(395177/1000000)⟩, ⟨areaIndex (2,6,9),true,(283811/1000000)⟩, ⟨areaIndex (2,6,8),true,(162783/500000)⟩,
   ⟨areaIndex (2,4,9),true,(402013/1000000)⟩, ⟨areaIndex (2,4,8),true,(395177/1000000)⟩, ⟨areaIndex (3,4,9),false,(659309/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(432879/1000000)⟩, ⟨areaIndex (1,5,7),true,(506179/1000000)⟩, ⟨areaIndex (1,2,8),true,(412527/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[555, 578, 41, 34, 20, 6, 44],⟨areaIndex (4,6,9),true,(141093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[552, 570, 65, 610, 69, 596, 11],⟨areaIndex (1,7,8),true,(221/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,8,9, true⟩,[21, 2, 34, 44, 16, 563, 26],⟨areaIndex (6,8,9),true,(83637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,9, true⟩,[552, 2, 18, 45, 552],⟨areaIndex (0,6,9),false,(475523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[553, 3, 19, 46, 628, 17, 16],⟨areaIndex (1,2,6),true,(327727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,4, false⟩,[554, 4, 20, 47, 627, 545],⟨areaIndex (1,4,6),false,(16001/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[555, 5, 21, 48, 558, 14],⟨areaIndex (3,4,6),false,(419667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,4,9, false⟩,[556, 6, 22, 49, 556],⟨areaIndex (4,6,9),false,(87709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,5,9, false⟩,[557, 7, 23, 50, 556, 52],⟨areaIndex (5,6,9),false,(141133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,0,5, false⟩,[26, 75, 41, 50, 26],⟨areaIndex (0,5,6),false,(31803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[27, 76, 42, 51, 30, 54, 46],⟨areaIndex (4,6,9),true,(146263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[7, 570, 612, 43, 1, 559],⟨areaIndex (0,5,7),false,(583507/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(583507/1000000)⟩, ⟨areaIndex (4,6,9),true,(146263/500000)⟩, ⟨areaIndex (0,5,6),false,(31803/125000)⟩,
   ⟨areaIndex (5,6,9),false,(141133/500000)⟩, ⟨areaIndex (4,6,9),false,(87709/250000)⟩, ⟨areaIndex (3,4,6),false,(419667/1000000)⟩,
   ⟨areaIndex (1,4,6),false,(16001/100000)⟩, ⟨areaIndex (1,2,6),true,(327727/1000000)⟩, ⟨areaIndex (0,6,9),false,(475523/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(83637/500000)⟩, ⟨areaIndex (1,7,8),true,(221/1600)⟩, ⟨areaIndex (4,6,9),true,(141093/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[8, 571, 613, 44, 634, 6, 552],⟨areaIndex (1,4,7),false,(554809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[9, 572, 614, 45, 33, 2],⟨areaIndex (4,7,9),true,(53703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[10, 573, 615, 46, 30, 54],⟨areaIndex (5,7,9),true,(98543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,2, true⟩,[555, 4, 24, 608, 639, 38, 568],⟨areaIndex (0,2,6),false,(458619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[556, 5, 25, 609, 64, 565],⟨areaIndex (0,6,9),false,(231993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[557, 6, 26, 610, 557],⟨areaIndex (1,6,9),false,(50839/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,0,2, true⟩,[0, 577, 56, 49, 642, 2, 571],⟨areaIndex (0,2,7),false,(29899/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[20, 22, 599, 48, 643, 642, 641],⟨areaIndex (0,1,7),true,(105257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[21, 23, 600, 49, 21],⟨areaIndex (3,4,7),false,(69593/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[22, 24, 601, 50, 599, 48, 585],⟨areaIndex (5,6,7),true,(57651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[556, 47, 597, 602, 35, 33],⟨areaIndex (1,2,7),true,(5757/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,6, true⟩,[557, 48, 598, 603, 56, 28],⟨areaIndex (2,6,7),true,(23397/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(23397/250000)⟩, ⟨areaIndex (1,2,7),true,(5757/31250)⟩, ⟨areaIndex (5,6,7),true,(57651/500000)⟩,
   ⟨areaIndex (3,4,7),false,(69593/125000)⟩, ⟨areaIndex (0,1,7),true,(105257/1000000)⟩, ⟨areaIndex (0,2,7),false,(29899/100000)⟩,
   ⟨areaIndex (1,6,9),false,(50839/100000)⟩, ⟨areaIndex (0,6,9),false,(231993/500000)⟩, ⟨areaIndex (0,2,6),false,(458619/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(98543/500000)⟩, ⟨areaIndex (4,7,9),true,(53703/250000)⟩, ⟨areaIndex (1,4,7),false,(554809/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[558, 49, 599, 604, 30, 83],⟨areaIndex (2,7,9),true,(49627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[554, 584, 0, 1, 68, 589, 69],⟨areaIndex (4,5,7),true,(130673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 51, 593, 597, 608, 32, 1],⟨areaIndex (2,8,9),true,(145663/1000000)⟩⟩, .regular ⟨.polynomial 79,[69, 42, 16],⟨areaIndex (0,4,9),true,(82177/100000)⟩⟩,
   .regular ⟨.polynomial 110,[577, 629, 14],⟨areaIndex (0,4,7),false,(143067/250000)⟩⟩, .regular ⟨.polynomial 80,[70, 61, 7],⟨areaIndex (0,5,7),true,(101771/200000)⟩⟩,
   .regular ⟨.polynomial 118,[0, 631, 15],⟨areaIndex (0,5,9),true,(798941/1000000)⟩⟩, .regular ⟨.polynomial 81,[14, 632, 590],⟨areaIndex (0,6,7),false,(138993/500000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 625, 65],⟨areaIndex (1,2,4),true,(608979/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 31, 608],⟨areaIndex (1,2,8),true,(415349/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[627, 65, 34],⟨areaIndex (1,4,7),true,(47781/100000)⟩⟩, .regular ⟨.polynomial 119,[74, 66, 13],⟨areaIndex (1,5,7),true,(507363/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(507363/1000000)⟩, ⟨areaIndex (1,4,7),true,(47781/100000)⟩, ⟨areaIndex (1,2,8),true,(415349/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(608979/1000000)⟩, ⟨areaIndex (0,6,7),false,(138993/500000)⟩, ⟨areaIndex (0,5,9),true,(798941/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(101771/200000)⟩, ⟨areaIndex (0,4,7),false,(143067/250000)⟩, ⟨areaIndex (0,4,9),true,(82177/100000)⟩,
   ⟨areaIndex (2,8,9),true,(145663/1000000)⟩, ⟨areaIndex (4,5,7),true,(130673/1000000)⟩, ⟨areaIndex (2,7,9),true,(49627/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 1,[616, 11, 22],⟨areaIndex (2,4,9),true,(203533/500000)⟩⟩, .regular ⟨.polynomial 66,[661, 9, 659, 39, 60],⟨areaIndex (0,1,9),true,(5783/50000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 613, 4, 618, 572],⟨areaIndex (1,2,7),true,(93287/500000)⟩⟩, .regular ⟨.polynomial 93,[619, 12, 2, 614, 573],⟨areaIndex (2,7,9),true,(4027/40000)⟩⟩,
   .regular ⟨.polynomial 12,[647, 601, 12, 602, 590],⟨areaIndex (4,5,9),true,(7433/50000)⟩⟩, .regular ⟨.polynomial 67,[627, 605, 74, 614, 34],⟨areaIndex (2,4,5),true,(19551/100000)⟩⟩,
   .regular ⟨.polynomial 120,[83, 27, 11, 20, 30],⟨areaIndex (5,6,9),true,(54049/250000)⟩⟩, .regular ⟨.polynomial 83,[663, 32, 58, 636, 25],⟨areaIndex (0,4,6),true,(127941/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[0, 1, 59, 608, 36],⟨areaIndex (0,5,6),true,(37339/200000)⟩⟩, .regular ⟨.polynomial 104,[0, 604, 60, 23, 36],⟨areaIndex (0,6,7),true,(227713/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[1, 605, 61, 24, 14],⟨areaIndex (5,6,9),true,(231219/1000000)⟩⟩, .regular ⟨.polynomial 105,[640, 0, 56, 611, 39],⟨areaIndex (1,5,6),true,(176039/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(176039/1000000)⟩, ⟨areaIndex (5,6,9),true,(231219/1000000)⟩, ⟨areaIndex (0,6,7),true,(227713/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(37339/200000)⟩, ⟨areaIndex (0,4,6),true,(127941/1000000)⟩, ⟨areaIndex (5,6,9),true,(54049/250000)⟩,
   ⟨areaIndex (2,4,5),true,(19551/100000)⟩, ⟨areaIndex (4,5,9),true,(7433/50000)⟩, ⟨areaIndex (2,7,9),true,(4027/40000)⟩,
   ⟨areaIndex (1,2,7),true,(93287/500000)⟩, ⟨areaIndex (0,1,9),true,(5783/50000)⟩, ⟨areaIndex (2,4,9),true,(203533/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 106,[28, 34, 649, 13, 19],⟨areaIndex (1,7,9),true,(117159/1000000)⟩⟩, .regular ⟨.polynomial 84,[19, 608, 650, 27, 17],⟨areaIndex (5,7,9),true,(208811/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[11, 24, 14, 630, 37],⟨areaIndex (2,5,7),true,(12899/100000)⟩⟩, .regular ⟨.polynomial 69,[23, 610, 652, 40, 34],⟨areaIndex (4,7,9),true,(111673/500000)⟩⟩,
   .regular ⟨.polynomial 85,[19, 67, 15, 672, 64, 8, 592],⟨areaIndex (0,2,6),true,(33371/100000)⟩⟩, .regular ⟨.polynomial 70,[11, 68, 617, 55, 631, 25, 601],⟨areaIndex (2,4,6),true,(194017/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[613, 21, 5, 0, 63, 634, 587],⟨areaIndex (1,6,7),true,(236433/1000000)⟩⟩, .regular ⟨.polynomial 113,[11, 5, 70, 29, 27, 33, 43],⟨areaIndex (4,6,9),true,(74821/250000)⟩⟩,
   .regular ⟨.polynomial 73,[636, 53, 631, 0, 63, 615, 585],⟨areaIndex (4,7,8),true,(215329/1000000)⟩⟩, .regular ⟨.polynomial 122,[38, 45, 6],⟨areaIndex (0,2,5),false,(753507/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[14, 73, 2],⟨areaIndex (0,4,9),true,(417049/500000)⟩⟩, .regular ⟨.polynomial 89,[14, 13, 37],⟨areaIndex (0,5,7),true,(52971/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(52971/100000)⟩, ⟨areaIndex (0,4,9),true,(417049/500000)⟩, ⟨areaIndex (0,2,5),false,(753507/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(215329/1000000)⟩, ⟨areaIndex (4,6,9),true,(74821/250000)⟩, ⟨areaIndex (1,6,7),true,(236433/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(194017/1000000)⟩, ⟨areaIndex (0,2,6),true,(33371/100000)⟩, ⟨areaIndex (4,7,9),true,(111673/500000)⟩,
   ⟨areaIndex (2,5,7),true,(12899/100000)⟩, ⟨areaIndex (5,7,9),true,(208811/1000000)⟩, ⟨areaIndex (1,7,9),true,(117159/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 90,[608, 661, 10],⟨areaIndex (0,5,7),false,(114967/200000)⟩⟩, .regular ⟨.polynomial 90,[1, 662, 11],⟨areaIndex (0,5,9),true,(831521/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 663, 621],⟨areaIndex (0,6,9),true,(413713/1000000)⟩⟩, .regular ⟨.polynomial 116,[15, 8, 41],⟨areaIndex (1,5,7),true,(263887/500000)⟩⟩,
   .regular ⟨.polynomial 123,[0, 15, 14],⟨areaIndex (1,5,9),true,(53359/62500)⟩⟩, .regular ⟨.polynomial 49,[10, 16, 624],⟨areaIndex (1,6,9),true,(6978/15625)⟩⟩,
   .regular ⟨.polynomial 52,[646, 26, 14],⟨areaIndex (2,4,9),true,(417021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[9, 645, 22, 14, 8, 0, 26],⟨areaIndex (4,6,9),true,(1199/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,9, true⟩,[617, 0, 5, 24, 617],⟨areaIndex (0,6,9),false,(452389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,5,9, false⟩,[618, 1, 6, 25, 617, 28],⟨areaIndex (5,6,9),false,(267223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[9, 48, 24, 25, 11, 29, 18],⟨areaIndex (4,6,9),true,(310403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,5,9, true⟩,[10, 49, 25, 26, 9, 21],⟨areaIndex (5,6,9),true,(117303/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(117303/500000)⟩, ⟨areaIndex (4,6,9),true,(310403/1000000)⟩, ⟨areaIndex (5,6,9),false,(267223/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(452389/1000000)⟩, ⟨areaIndex (4,6,9),true,(1199/4000)⟩, ⟨areaIndex (2,4,9),true,(417021/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(6978/15625)⟩, ⟨areaIndex (1,5,9),true,(53359/62500)⟩, ⟨areaIndex (1,5,7),true,(263887/500000)⟩,
   ⟨areaIndex (0,6,9),true,(413713/1000000)⟩, ⟨areaIndex (0,5,9),true,(831521/1000000)⟩, ⟨areaIndex (0,5,7),false,(114967/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,1,5, false⟩,[620, 0, 9, 27, 693, 611],⟨areaIndex (1,5,6),false,(108271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[621, 23, 674, 13, 35, 8],⟨areaIndex (1,7,9),true,(118119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[5, 633, 675, 28, 695, 1, 613],⟨areaIndex (1,5,7),false,(285617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[6, 634, 676, 29, 16, 4],⟨areaIndex (4,7,9),true,(235281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[7, 635, 677, 30, 14, 4],⟨areaIndex (5,7,9),true,(219169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[617, 6, 11, 670, 617],⟨areaIndex (1,6,9),false,(490513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,5,9, true⟩,[3, 56, 23, 30, 13, 1],⟨areaIndex (5,6,9),true,(239867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,6, true⟩,[1, 638, 5, 24, 31, 9],⟨areaIndex (5,6,7),false,(118833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[614, 23, 655, 660, 13, 53],⟨areaIndex (2,7,9),true,(102489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,6, false⟩,[614, 5, 0, 661, 659, 645, 2],⟨areaIndex (5,6,7),true,(23999/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(23999/200000)⟩, ⟨areaIndex (2,7,9),true,(102489/1000000)⟩, ⟨areaIndex (5,6,7),false,(118833/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(239867/1000000)⟩, ⟨areaIndex (1,6,9),false,(490513/1000000)⟩, ⟨areaIndex (5,7,9),true,(219169/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(235281/1000000)⟩, ⟨areaIndex (1,5,7),false,(285617/500000)⟩, ⟨areaIndex (1,7,9),true,(118119/1000000)⟩,
   ⟨areaIndex (1,5,6),false,(108271/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (5,6,7)) (low := (23999/200000))
    (high := (118833/1000000)) hb51
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlppStage0
