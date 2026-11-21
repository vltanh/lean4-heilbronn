module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHLpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlpmStage0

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
   Bracket.fact (6,7,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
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
   Bracket.fact (1,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(272733987539/500000000000)⟩, ⟨areaIndex (4,6,9),false,(108928183/195312500)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,6),false,(7485033483/12500000000)⟩, ⟨areaIndex (2,6,8),false,(262005036951/500000000000)⟩, ⟨areaIndex (2,5,8),false,(302975654949/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(2023805126451/4000000000000)⟩, ⟨areaIndex (2,4,8),false,(510586827787/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(934385744943/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(1678435077/2000000000)⟩, ⟨areaIndex (1,5,9),false,(463477078289/500000000000)⟩, ⟨areaIndex (1,4,9),false,(223479/250000)⟩,
   ⟨areaIndex (1,4,8),false,(299101/500000)⟩, ⟨areaIndex (1,4,7),false,(310017/500000)⟩, ⟨areaIndex (1,3,9),false,(4397396283/6250000000)⟩,
   ⟨areaIndex (1,3,4),false,(223479/250000)⟩, ⟨areaIndex (1,2,8),false,(329985454881/500000000000)⟩, ⟨areaIndex (1,2,4),false,(775493/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(438323/500000)⟩, ⟨areaIndex (0,5,8),false,(154352376189/250000000000)⟩,
   ⟨areaIndex (0,5,7),false,(159137110057/250000000000)⟩, ⟨areaIndex (0,4,9),false,(11001/12500)⟩, ⟨areaIndex (0,4,8),false,(143066819269/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(438323/500000)⟩, ⟨areaIndex (0,3,4),false,(12855874519/15625000000)⟩, ⟨areaIndex (0,2,5),false,(386415475371/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(279/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(639451/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(329273068771/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(26521/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(1509713441/1953125000)⟩, ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(18978427617/200000000000)⟩, ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (1,2,3),true,(882976383/3125000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(115383959987/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,8),true,(572608415283/1600000000000)⟩, ⟨areaIndex (0,2,5),true,(3218906700263/8000000000000)⟩, ⟨areaIndex (0,2,4),true,(4451262065887/8000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(61866439519/125000000000)⟩, ⟨areaIndex (0,1,9),true,(1254964299/12500000000)⟩, ⟨areaIndex (0,1,8),true,(28018407131/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(26521/250000)⟩, ⟨areaIndex (0,1,3),true,(2769125481/15625000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (272733987539/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (108928183/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (7485033483/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (310017/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (4397396283/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (438323/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (159137110057/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (386415475371/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (639451/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (882976383/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (115383959987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (572608415283/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3218906700263/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 4 5 6

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 2 4 5 6

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 4 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 6 1 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 1 3 4 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 2 4 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 0 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 2 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 3 2 5 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 3 4 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 3 4 6 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 3 5 6 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 4 0 3 6 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 4 0 5 6 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 4 0 6 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 4 3 5 6 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 4 5 6 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 3 4 5 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 4 0 3 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 0 3 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 7 0 3 4 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 0 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 5 0 2 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 5 2 4 6 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 9 0 1 3 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 9 0 1 4 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 6 7 0 1 4 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 6 7 0 2 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 0 3 4 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 1 3 4 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,2,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,4,6,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,4,6,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,5,6,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,4,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,4,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,5,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,6,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,4,6,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (3,4,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,5,6,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,6,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (5,6,7,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (0,2,8) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,3,5) 6

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,3,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (0,8,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (1,2,3) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,3,6) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (3,4,6) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,5,6) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (3,6,9) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨3,2,4,6,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨3,5,6,8,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 3 4 5 8 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 4 8 2 3 5 6

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 5 6 0 4 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 7 8 0 1 3 4

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (1,4,6,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (3,5,8,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def terms85 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms86 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation87 : Relation := .fan (1,2,4) 6

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (3,5,9) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 1 6 0 4 5 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (1,4,8) 6

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (2,3,6,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (6,8,9) 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,5,6,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   clause85_holds S hs,
   clause86_holds S hs,
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 59, 50],⟨areaIndex (1,2,8),true,(70223/250000)⟩⟩, .regular ⟨.polynomial 1,[76, 73, 75, 74, 22],⟨areaIndex (0,6,9),true,(118251/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[85, 52, 83, 57, 9],⟨areaIndex (0,2,7),true,(166531/1000000)⟩⟩, .regular ⟨.polynomial 3,[73, 53, 2, 58, 10],⟨areaIndex (1,2,7),true,(16141/125000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 54, 61, 59, 11],⟨areaIndex (2,3,7),true,(78197/500000)⟩⟩, .regular ⟨.polynomial 5,[96, 52, 83, 72, 30],⟨areaIndex (1,3,6),true,(143039/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[97, 52, 86, 71, 21],⟨areaIndex (0,3,7),true,(63757/500000)⟩⟩, .regular ⟨.polynomial 7,[87, 49, 85, 52, 10],⟨areaIndex (0,3,8),true,(30557/250000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 50, 2, 53, 11],⟨areaIndex (1,3,8),true,(136183/1000000)⟩⟩, .regular ⟨.polynomial 9,[99, 56, 89, 72, 24],⟨areaIndex (0,4,6),true,(105311/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[93, 58, 87, 68, 35],⟨areaIndex (2,4,5),true,(17667/125000)⟩⟩, .regular ⟨.polynomial 11,[88, 44, 87, 47, 34],⟨areaIndex (4,5,9),true,(15987/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(15987/125000)⟩, ⟨areaIndex (2,4,5),true,(17667/125000)⟩, ⟨areaIndex (0,4,6),true,(105311/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(136183/1000000)⟩, ⟨areaIndex (0,3,8),true,(30557/250000)⟩, ⟨areaIndex (0,3,7),true,(63757/500000)⟩,
   ⟨areaIndex (1,3,6),true,(143039/1000000)⟩, ⟨areaIndex (2,3,7),true,(78197/500000)⟩, ⟨areaIndex (1,2,7),true,(16141/125000)⟩,
   ⟨areaIndex (0,2,7),true,(166531/1000000)⟩, ⟨areaIndex (0,6,9),true,(118251/1000000)⟩, ⟨areaIndex (1,2,8),true,(70223/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[82, 57, 79, 66, 21],⟨areaIndex (1,4,8),true,(291391/1000000)⟩⟩, .regular ⟨.polynomial 13,[98, 66, 89, 81, 24],⟨areaIndex (0,2,9),true,(6471/62500)⟩⟩,
   .regular ⟨.polynomial 14,[88, 43, 12, 45, 14],⟨areaIndex (0,7,9),true,(27697/200000)⟩⟩, .regular ⟨.polynomial 15,[58, 44, 56, 46, 15],⟨areaIndex (3,7,9),true,(319/3125)⟩⟩,
   .regular ⟨.polynomial 16,[80, 94, 54, 107, 79, 95, 41],⟨areaIndex (1,5,6),true,(110467/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 95, 55, 101, 69, 97, 41],⟨areaIndex (2,4,6),true,(70561/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 54, 102, 72, 97, 43],⟨areaIndex (2,5,8),true,(312271/1000000)⟩⟩, .regular ⟨.polynomial 19,[90, 9, 77, 107, 89, 97, 34],⟨areaIndex (0,2,6),true,(150021/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[87, 5, 66, 105, 85, 96, 33],⟨areaIndex (0,3,9),true,(313167/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 6, 58, 7, 76, 95, 43],⟨areaIndex (2,5,7),true,(106517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 113, 7, 88, 96, 87, 43],⟨areaIndex (1,3,9),true,(295451/1000000)⟩⟩, .regular ⟨.polynomial 23,[78, 14, 73, 90, 77, 88, 41],⟨areaIndex (4,7,8),true,(153971/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(153971/1000000)⟩, ⟨areaIndex (1,3,9),true,(295451/1000000)⟩, ⟨areaIndex (2,5,7),true,(106517/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(313167/1000000)⟩, ⟨areaIndex (0,2,6),true,(150021/1000000)⟩, ⟨areaIndex (2,5,8),true,(312271/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(70561/500000)⟩, ⟨areaIndex (1,5,6),true,(110467/1000000)⟩, ⟨areaIndex (3,7,9),true,(319/3125)⟩,
   ⟨areaIndex (0,7,9),true,(27697/200000)⟩, ⟨areaIndex (0,2,9),true,(6471/62500)⟩, ⟨areaIndex (1,4,8),true,(291391/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2, 15, 74, 90, 5, 89, 42],⟨areaIndex (5,7,8),true,(16633/100000)⟩⟩, .regular ⟨.polynomial 25,[61, 2, 58, 91, 13, 16, 40],⟨areaIndex (5,8,9),true,(130639/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 93, 60, 20, 61, 91, 40],⟨areaIndex (4,6,7),true,(7639/50000)⟩⟩, .regular ⟨.polynomial 27,[56, 93, 58, 21, 59, 92, 41],⟨areaIndex (5,6,7),true,(157957/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 90, 69, 118, 7, 91, 43],⟨areaIndex (0,6,9),true,(34473/250000)⟩⟩, .regular ⟨.polynomial 29,[61, 119, 0, 93, 103, 92, 40],⟨areaIndex (0,5,6),true,(4867/40000)⟩⟩,
   .regular ⟨.polynomial 30,[103, 92, 59, 120, 15, 93, 43],⟨areaIndex (0,6,9),true,(140777/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 98, 72, 95, 74, 94, 42],⟨areaIndex (3,5,6),true,(295401/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[60, 96, 6, 95, 64, 19, 43],⟨areaIndex (5,6,8),true,(137647/1000000)⟩⟩, .regular ⟨.polynomial 33,[70, 89, 64, 91, 21, 28, 41],⟨areaIndex (4,7,9),true,(99737/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[113, 88, 78, 117, 26, 23, 43],⟨areaIndex (0,5,8),true,(156483/500000)⟩⟩, .regular ⟨.polynomial 35,[28, 89, 75, 118, 27, 90, 44],⟨areaIndex (0,7,8),true,(117597/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(117597/1000000)⟩, ⟨areaIndex (0,5,8),true,(156483/500000)⟩, ⟨areaIndex (4,7,9),true,(99737/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(137647/1000000)⟩, ⟨areaIndex (3,5,6),true,(295401/1000000)⟩, ⟨areaIndex (0,6,9),true,(140777/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(4867/40000)⟩, ⟨areaIndex (0,6,9),true,(34473/250000)⟩, ⟨areaIndex (5,6,7),true,(157957/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(7639/50000)⟩, ⟨areaIndex (5,8,9),true,(130639/1000000)⟩, ⟨areaIndex (5,7,8),true,(16633/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[84, 33, 113, 31, 115, 91, 61],⟨areaIndex (2,5,7),true,(22989/200000)⟩⟩, .regular ⟨.polynomial 37,[117, 87, 82, 34, 29, 92, 60],⟨areaIndex (2,3,7),true,(159709/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[121, 82, 92, 117, 119, 86, 46],⟨areaIndex (0,4,8),true,(149111/500000)⟩⟩, .regular ⟨.polynomial 39,[21, 83, 90, 87, 93, 7, 47],⟨areaIndex (4,6,8),true,(130019/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[131, 72, 118, 101, 128, 83, 59],⟨areaIndex (1,3,6),true,(32789/200000)⟩⟩, .regular ⟨.polynomial 41,[131, 73, 104, 115, 129, 29, 51],⟨areaIndex (0,4,6),true,(114389/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[132, 71, 104, 115, 127, 15, 64],⟨areaIndex (1,6,7),true,(4079/40000)⟩⟩, .regular ⟨.polynomial 43,[126, 72, 96, 116, 29, 16, 65],⟨areaIndex (2,6,7),true,(106253/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[124, 73, 2, 28, 122, 10, 47],⟨areaIndex (0,7,9),true,(5711/40000)⟩⟩, .regular ⟨.polynomial 45,[112, 74, 108, 29, 4, 11, 48],⟨areaIndex (1,7,9),true,(19641/125000)⟩⟩,
   .regular ⟨.polynomial 46,[43, 10, 96],⟨areaIndex (0,2,8),true,(47141/125000)⟩⟩, .regular ⟨.polynomial 47,[5, 120, 20],⟨areaIndex (0,4,7),true,(360169/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(360169/1000000)⟩, ⟨areaIndex (0,2,8),true,(47141/125000)⟩, ⟨areaIndex (1,7,9),true,(19641/125000)⟩,
   ⟨areaIndex (0,7,9),true,(5711/40000)⟩, ⟨areaIndex (2,6,7),true,(106253/1000000)⟩, ⟨areaIndex (1,6,7),true,(4079/40000)⟩,
   ⟨areaIndex (0,4,6),true,(114389/1000000)⟩, ⟨areaIndex (1,3,6),true,(32789/200000)⟩, ⟨areaIndex (4,6,8),true,(130019/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(149111/500000)⟩, ⟨areaIndex (2,3,7),true,(159709/1000000)⟩, ⟨areaIndex (2,5,7),true,(22989/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[44, 113, 10],⟨areaIndex (1,2,3),true,(381837/1000000)⟩⟩, .regular ⟨.polynomial 49,[114, 3, 33],⟨areaIndex (1,3,9),true,(22013/62500)⟩⟩,
   .regular ⟨.polynomial 50,[113, 110, 10],⟨areaIndex (1,4,8),true,(316019/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 8, 23],⟨areaIndex (1,5,7),true,(370399/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[110, 108, 58],⟨areaIndex (3,4,9),true,(35131/125000)⟩⟩, .regular ⟨.polynomial 53,[108, 103, 29],⟨areaIndex (2,4,8),true,(339971/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[109, 103, 20],⟨areaIndex (2,4,9),true,(285737/1000000)⟩⟩, .regular ⟨.polynomial 55,[18, 105, 30],⟨areaIndex (2,5,8),true,(14971/40000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 106, 86],⟨areaIndex (2,6,8),true,(292253/1000000)⟩⟩, .regular ⟨.polynomial 57,[102, 99, 17],⟨areaIndex (3,4,6),true,(316019/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[103, 98, 34],⟨areaIndex (3,4,7),true,(339971/1000000)⟩⟩, .regular ⟨.polynomial 59,[103, 101, 26],⟨areaIndex (3,5,6),true,(323647/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(323647/1000000)⟩, ⟨areaIndex (3,4,7),true,(339971/1000000)⟩, ⟨areaIndex (3,4,6),true,(316019/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(292253/1000000)⟩, ⟨areaIndex (2,5,8),true,(14971/40000)⟩, ⟨areaIndex (2,4,9),true,(285737/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(339971/1000000)⟩, ⟨areaIndex (3,4,9),true,(35131/125000)⟩, ⟨areaIndex (1,5,7),true,(370399/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(316019/1000000)⟩, ⟨areaIndex (1,3,9),true,(22013/62500)⟩, ⟨areaIndex (1,2,3),true,(381837/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 60,[33, 26, 89],⟨areaIndex (4,6,9),true,(345517/1000000)⟩⟩, .regular ⟨.polynomial 61,[33, 92, 90],⟨areaIndex (5,6,9),true,(343957/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[110],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[88, 5, 21, 141, 155, 14, 133],⟨areaIndex (1,2,6),true,(171027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,9, false⟩,[89, 6, 22, 142, 149, 14, 126],⟨areaIndex (1,6,9),true,(101251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[90, 7, 23, 143, 89, 113],⟨areaIndex (3,5,6),false,(645167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[90, 6, 36, 144, 153, 131, 14],⟨areaIndex (1,6,7),true,(30607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 111, 32, 59, 154, 132, 15],⟨areaIndex (1,7,8),true,(32919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[90, 34, 23, 20, 160, 138, 136],⟨areaIndex (1,2,7),true,(73677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[88, 7, 38, 39, 149, 117, 16],⟨areaIndex (3,4,6),true,(177453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[89, 8, 39, 40, 31, 106, 103],⟨areaIndex (4,6,8),true,(2169/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[89, 33, 136, 2, 159, 51, 149],⟨areaIndex (0,6,7),true,(100641/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(100641/1000000)⟩, ⟨areaIndex (4,6,8),true,(2169/12500)⟩, ⟨areaIndex (3,4,6),true,(177453/500000)⟩,
   ⟨areaIndex (1,2,7),true,(73677/500000)⟩, ⟨areaIndex (1,7,8),true,(32919/250000)⟩, ⟨areaIndex (1,6,7),true,(30607/250000)⟩,
   ⟨areaIndex (3,5,6),false,(645167/1000000)⟩, ⟨areaIndex (1,6,9),true,(101251/500000)⟩, ⟨areaIndex (1,2,6),true,(171027/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (5,6,9),true,(343957/1000000)⟩, ⟨areaIndex (4,6,9),true,(345517/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[90, 34, 137, 3, 158, 25, 64],⟨areaIndex (0,7,8),true,(37437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[91, 35, 138, 4, 133, 16, 115],⟨areaIndex (6,7,8),true,(119701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[90, 124, 6, 5, 24, 130, 113],⟨areaIndex (3,7,9),true,(64763/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[91, 125, 7, 6, 139, 64, 111],⟨areaIndex (4,5,7),true,(104487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[91, 6, 139, 35, 165, 155, 153],⟨areaIndex (0,5,6),true,(77763/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[89, 6, 137, 140, 142, 18, 117],⟨areaIndex (3,6,7),true,(26279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[89, 17, 13, 141, 92, 80],⟨areaIndex (3,6,9),false,(125643/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,3,5, false⟩,[89, 17, 14, 62, 145, 122],⟨areaIndex (3,5,6),true,(162461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[90, 18, 15, 63, 29, 116, 113],⟨areaIndex (4,6,8),true,(175753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[90, 126, 27, 138, 173, 172, 171],⟨areaIndex (0,1,8),true,(64843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[91, 127, 28, 139, 164, 161, 159],⟨areaIndex (0,5,8),true,(1483/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[92, 128, 29, 140, 101, 100],⟨areaIndex (1,2,8),false,(328271/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(328271/500000)⟩, ⟨areaIndex (0,5,8),true,(1483/4000)⟩, ⟨areaIndex (0,1,8),true,(64843/500000)⟩,
   ⟨areaIndex (4,6,8),true,(175753/1000000)⟩, ⟨areaIndex (3,5,6),true,(162461/500000)⟩, ⟨areaIndex (3,6,9),false,(125643/200000)⟩,
   ⟨areaIndex (3,6,7),true,(26279/200000)⟩, ⟨areaIndex (0,5,6),true,(77763/500000)⟩, ⟨areaIndex (4,5,7),true,(104487/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64763/500000)⟩, ⟨areaIndex (6,7,8),true,(119701/1000000)⟩, ⟨areaIndex (0,7,8),true,(37437/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[93, 129, 30, 141, 136, 4, 122],⟨areaIndex (5,6,8),true,(23369/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,4, false⟩,[92, 61, 135, 140, 102, 97],⟨areaIndex (1,4,7),false,(12039/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[91, 61, 136, 49, 112, 106],⟨areaIndex (0,5,7),false,(624737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[90, 6, 129, 132, 154, 46],⟨areaIndex (1,3,8),true,(139429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[22, 3, 130, 132, 153, 36, 21],⟨areaIndex (1,7,8),true,(34307/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[10, 118, 14, 11, 180, 177, 174],⟨areaIndex (0,1,7),true,(21403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[91, 119, 56, 63, 173, 70, 76],⟨areaIndex (0,2,7),true,(93683/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[92, 120, 57, 64, 161, 27, 159],⟨areaIndex (1,2,7),true,(162823/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 121],⟨areaIndex (0,4,9),true,(700491/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 122],⟨areaIndex (0,5,9),true,(700491/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 123],⟨areaIndex (1,4,9),true,(361139/500000)⟩⟩, .regular ⟨.polynomial 66,[28, 124],⟨areaIndex (1,5,9),true,(361139/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(361139/500000)⟩, ⟨areaIndex (1,4,9),true,(361139/500000)⟩, ⟨areaIndex (0,5,9),true,(700491/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(700491/1000000)⟩, ⟨areaIndex (1,2,7),true,(162823/1000000)⟩, ⟨areaIndex (0,2,7),true,(93683/500000)⟩,
   ⟨areaIndex (0,1,7),true,(21403/200000)⟩, ⟨areaIndex (1,7,8),true,(34307/250000)⟩, ⟨areaIndex (1,3,8),true,(139429/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(624737/1000000)⟩, ⟨areaIndex (1,4,7),false,(12039/20000)⟩, ⟨areaIndex (5,6,8),true,(23369/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 67,[5, 23, 146],⟨areaIndex (0,2,8),true,(215057/500000)⟩⟩, .regular ⟨.polynomial 68,[121, 175, 20],⟨areaIndex (3,5,6),false,(15703/25000)⟩⟩,
   .regular ⟨.polynomial 69,[91, 53, 23],⟨areaIndex (0,3,9),true,(79963/200000)⟩⟩, .regular ⟨.polynomial 70,[26, 54, 126],⟨areaIndex (0,8,9),true,(385523/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 165, 62],⟨areaIndex (1,2,3),true,(103883/250000)⟩⟩, .regular ⟨.polynomial 72,[63, 57, 23],⟨areaIndex (2,3,6),true,(397357/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[147, 144, 21],⟨areaIndex (3,4,6),true,(361753/1000000)⟩⟩, .regular ⟨.polynomial 74,[147, 145, 18],⟨areaIndex (3,5,6),true,(46619/125000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 29, 133],⟨areaIndex (3,6,9),true,(353921/1000000)⟩⟩, .regular ⟨.polynomial 1,[28, 60, 11, 33, 18],⟨areaIndex (0,6,9),true,(148387/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[197, 47, 186, 171, 121],⟨areaIndex (0,3,7),true,(69801/500000)⟩⟩, .regular ⟨.polynomial 76,[165, 149, 5, 152, 110],⟨areaIndex (2,3,8),true,(84749/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(84749/500000)⟩, ⟨areaIndex (0,3,7),true,(69801/500000)⟩, ⟨areaIndex (0,6,9),true,(148387/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(353921/1000000)⟩, ⟨areaIndex (3,5,6),true,(46619/125000)⟩, ⟨areaIndex (3,4,6),true,(361753/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(397357/1000000)⟩, ⟨areaIndex (1,2,3),true,(103883/250000)⟩, ⟨areaIndex (0,8,9),true,(385523/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(79963/200000)⟩, ⟨areaIndex (3,5,6),false,(15703/25000)⟩, ⟨areaIndex (0,2,8),true,(215057/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 77,[152, 3, 151, 150, 10],⟨areaIndex (3,8,9),true,(4987/50000)⟩⟩, .regular ⟨.polynomial 9,[199, 6, 189, 172, 124],⟨areaIndex (0,4,6),true,(115131/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[193, 146, 187, 56, 133],⟨areaIndex (2,4,5),true,(145671/1000000)⟩⟩, .regular ⟨.polynomial 11,[188, 144, 18, 147, 134],⟨areaIndex (4,5,9),true,(128951/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[197, 57, 19, 180, 123],⟨areaIndex (0,2,9),true,(13121/125000)⟩⟩, .regular ⟨.polynomial 14,[19, 142, 7, 144, 113],⟨areaIndex (0,7,9),true,(14473/100000)⟩⟩,
   .regular ⟨.polynomial 79,[150, 15, 147, 193, 2, 106, 139],⟨areaIndex (5,8,9),true,(17849/125000)⟩⟩, .regular ⟨.polynomial 19,[14, 5, 173, 203, 185, 193, 130],⟨areaIndex (0,2,6),true,(42563/250000)⟩⟩,
   .regular ⟨.polynomial 23,[171, 28, 166, 183, 62, 181, 134],⟨areaIndex (4,7,8),true,(10161/62500)⟩⟩, .regular ⟨.polynomial 24,[80, 29, 167, 183, 61, 182, 135],⟨areaIndex (5,7,8),true,(176831/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[147, 185, 84, 77, 57, 183, 132],⟨areaIndex (4,6,7),true,(33181/200000)⟩⟩, .regular ⟨.polynomial 27,[148, 185, 150, 78, 57, 184, 133],⟨areaIndex (5,6,7),true,(84653/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(84653/500000)⟩, ⟨areaIndex (4,6,7),true,(33181/200000)⟩, ⟨areaIndex (5,7,8),true,(176831/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(10161/62500)⟩, ⟨areaIndex (0,2,6),true,(42563/250000)⟩, ⟨areaIndex (5,8,9),true,(17849/125000)⟩,
   ⟨areaIndex (0,7,9),true,(14473/100000)⟩, ⟨areaIndex (0,2,9),true,(13121/125000)⟩, ⟨areaIndex (4,5,9),true,(128951/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(145671/1000000)⟩, ⟨areaIndex (0,4,6),true,(115131/1000000)⟩, ⟨areaIndex (3,8,9),true,(4987/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[48, 25, 149, 210, 6, 183, 34],⟨areaIndex (0,6,9),true,(159509/1000000)⟩⟩, .regular ⟨.polynomial 33,[45, 177, 152, 179, 9, 83, 58],⟨areaIndex (4,7,9),true,(104579/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[170, 31, 199, 84, 201, 177, 147],⟨areaIndex (2,5,7),true,(58837/500000)⟩⟩, .regular ⟨.polynomial 37,[203, 173, 168, 32, 115, 178, 146],⟨areaIndex (2,3,7),true,(32619/200000)⟩⟩,
   .regular ⟨.polynomial 38,[207, 168, 70, 203, 27, 172, 61],⟨areaIndex (0,4,8),true,(72257/200000)⟩⟩, .regular ⟨.polynomial 80,[21, 71, 177, 170, 23, 161, 62],⟨areaIndex (4,6,8),true,(23759/125000)⟩⟩,
   .regular ⟨.polynomial 81,[1, 64, 159, 49, 26, 164, 148],⟨areaIndex (5,6,8),true,(49593/250000)⟩⟩, .regular ⟨.polynomial 40,[218, 65, 205, 31, 215, 170, 146],⟨areaIndex (1,3,6),true,(45019/250000)⟩⟩,
   .regular ⟨.polynomial 41,[218, 66, 191, 34, 216, 16, 138],⟨areaIndex (0,4,6),true,(6129/50000)⟩⟩, .regular ⟨.polynomial 43,[212, 158, 74, 57, 16, 10, 151],⟨areaIndex (2,6,7),true,(111259/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[221, 13, 210, 41, 220, 170, 145],⟨areaIndex (0,7,8),true,(74903/500000)⟩⟩, .regular ⟨.polynomial 44,[211, 160, 2, 56, 209, 9, 134],⟨areaIndex (0,7,9),true,(75271/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(75271/500000)⟩, ⟨areaIndex (0,7,8),true,(74903/500000)⟩, ⟨areaIndex (2,6,7),true,(111259/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(6129/50000)⟩, ⟨areaIndex (1,3,6),true,(45019/250000)⟩, ⟨areaIndex (5,6,8),true,(49593/250000)⟩,
   ⟨areaIndex (4,6,8),true,(23759/125000)⟩, ⟨areaIndex (0,4,8),true,(72257/200000)⟩, ⟨areaIndex (2,3,7),true,(32619/200000)⟩,
   ⟨areaIndex (2,5,7),true,(58837/500000)⟩, ⟨areaIndex (4,7,9),true,(104579/1000000)⟩, ⟨areaIndex (0,6,9),true,(159509/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[199, 161, 195, 57, 4, 10, 135],⟨areaIndex (1,7,9),true,(82767/500000)⟩⟩, .regular ⟨.polynomial 46,[42, 2, 183],⟨areaIndex (0,2,8),true,(107543/250000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 199, 10],⟨areaIndex (1,2,3),true,(209459/500000)⟩⟩, .regular ⟨.polynomial 49,[200, 2, 60],⟨areaIndex (1,3,9),true,(19403/50000)⟩⟩,
   .regular ⟨.polynomial 83,[199, 69, 17],⟨areaIndex (1,4,7),true,(381333/1000000)⟩⟩, .regular ⟨.polynomial 51,[120, 70, 17],⟨areaIndex (1,5,7),true,(402201/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[193, 188, 21],⟨areaIndex (2,4,8),true,(10893/31250)⟩⟩, .regular ⟨.polynomial 54,[194, 188, 17],⟨areaIndex (2,4,9),true,(290579/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 190, 22],⟨areaIndex (2,5,8),true,(77501/200000)⟩⟩, .regular ⟨.polynomial 56,[11, 191, 67],⟨areaIndex (2,6,8),true,(8099/25000)⟩⟩,
   .regular ⟨.polynomial 57,[187, 184, 16],⟨areaIndex (3,4,6),true,(47009/125000)⟩⟩, .regular ⟨.polynomial 58,[188, 183, 26],⟨areaIndex (3,4,7),true,(10893/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(10893/31250)⟩, ⟨areaIndex (3,4,6),true,(47009/125000)⟩, ⟨areaIndex (2,6,8),true,(8099/25000)⟩,
   ⟨areaIndex (2,5,8),true,(77501/200000)⟩, ⟨areaIndex (2,4,9),true,(290579/1000000)⟩, ⟨areaIndex (2,4,8),true,(10893/31250)⟩,
   ⟨areaIndex (1,5,7),true,(402201/1000000)⟩, ⟨areaIndex (1,4,7),true,(381333/1000000)⟩, ⟨areaIndex (1,3,9),true,(19403/50000)⟩,
   ⟨areaIndex (1,2,3),true,(209459/500000)⟩, ⟨areaIndex (0,2,8),true,(107543/250000)⟩, ⟨areaIndex (1,7,9),true,(82767/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[188, 186, 17],⟨areaIndex (3,5,6),true,(96093/250000)⟩⟩, .regular ⟨.polynomial 84,[189, 36, 30],⟨areaIndex (3,5,9),true,(83883/250000)⟩⟩,
   .regular ⟨.polynomial 60,[27, 24, 175],⟨areaIndex (4,6,9),true,(90871/250000)⟩⟩, .regular ⟨.polynomial 61,[27, 178, 176],⟨areaIndex (5,6,9),true,(177653/500000)⟩⟩,
   .support 85 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 155] ⟨areaIndex (2,4,6),true,(162269/1000000)⟩, .regular ⟨.polynomial 86,[14],⟨areaIndex (1,2,5),true,(209459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[175, 7, 21, 228, 60, 215, 13],⟨areaIndex (1,6,7),true,(32999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[175, 6, 74, 229, 243, 16, 1],⟨areaIndex (1,2,6),true,(46349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[176, 7, 75, 230, 237, 16, 56],⟨areaIndex (1,6,9),true,(54351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[177, 197, 70, 145, 63, 218, 15],⟨areaIndex (1,7,8),true,(137597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[173, 6, 33, 77, 29, 190, 187],⟨areaIndex (4,6,8),true,(25217/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[173, 31, 220, 63, 243, 39, 233],⟨areaIndex (0,6,7),true,(12919/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(12919/125000)⟩, ⟨areaIndex (4,6,8),true,(25217/125000)⟩, ⟨areaIndex (1,7,8),true,(137597/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(54351/250000)⟩, ⟨areaIndex (1,2,6),true,(46349/250000)⟩, ⟨areaIndex (1,6,7),true,(32999/250000)⟩,
   ⟨areaIndex (1,2,5),true,(209459/500000)⟩, ⟨areaIndex (2,4,6),true,(162269/1000000)⟩, ⟨areaIndex (5,6,9),true,(177653/500000)⟩,
   ⟨areaIndex (4,6,9),true,(90871/250000)⟩, ⟨areaIndex (3,5,9),true,(83883/250000)⟩, ⟨areaIndex (3,5,6),true,(96093/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[174, 32, 221, 64, 74, 22, 148],⟨areaIndex (0,7,8),true,(82623/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[175, 33, 222, 65, 217, 15, 199],⟨areaIndex (6,7,8),true,(123949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[74, 208, 4, 66, 222, 47, 194],⟨areaIndex (4,5,7),true,(26473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[171, 4, 219, 222, 224, 15, 199],⟨areaIndex (3,6,7),true,(132733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[171, 13, 7, 223, 249, 237, 66],⟨areaIndex (0,5,6),true,(156201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[172, 14, 8, 224, 175, 163],⟨areaIndex (3,6,9),false,(125611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[171, 207, 23, 54, 180, 179],⟨areaIndex (1,2,8),false,(327853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[172, 208, 24, 55, 215, 18, 201],⟨areaIndex (5,6,8),true,(214023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[169, 46, 214, 41, 190, 184],⟨areaIndex (0,5,7),false,(624037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[169, 7, 215, 35, 221, 60, 56],⟨areaIndex (3,7,9),true,(70369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[169, 11, 208, 211, 233, 38],⟨areaIndex (1,3,8),true,(28387/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[69, 3, 209, 211, 232, 29, 16],⟨areaIndex (1,7,8),true,(72277/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(72277/500000)⟩, ⟨areaIndex (1,3,8),true,(28387/200000)⟩, ⟨areaIndex (3,7,9),true,(70369/500000)⟩,
   ⟨areaIndex (0,5,7),false,(624037/1000000)⟩, ⟨areaIndex (5,6,8),true,(214023/1000000)⟩, ⟨areaIndex (1,2,8),false,(327853/500000)⟩,
   ⟨areaIndex (3,6,9),false,(125611/200000)⟩, ⟨areaIndex (0,5,6),true,(156201/1000000)⟩, ⟨areaIndex (3,6,7),true,(132733/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(26473/250000)⟩, ⟨areaIndex (6,7,8),true,(123949/1000000)⟩, ⟨areaIndex (0,7,8),true,(82623/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[70, 4, 210, 212, 22, 63],⟨areaIndex (3,8,9),true,(102081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[7, 198, 3, 9, 260, 257, 254],⟨areaIndex (0,1,7),true,(53517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[171, 199, 48, 51, 253, 54, 57],⟨areaIndex (0,2,7),true,(24061/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[172, 200, 49, 52, 241, 19, 239],⟨areaIndex (1,2,7),true,(33239/200000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 201],⟨areaIndex (0,4,9),true,(351601/500000)⟩⟩, .regular ⟨.polynomial 64,[17, 202],⟨areaIndex (0,5,9),true,(351601/500000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 203],⟨areaIndex (1,4,9),true,(365923/500000)⟩⟩, .regular ⟨.polynomial 66,[24, 204],⟨areaIndex (1,5,9),true,(365923/500000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 19, 226],⟨areaIndex (0,2,8),true,(225367/500000)⟩⟩, .regular ⟨.polynomial 68,[201, 255, 16],⟨areaIndex (3,5,6),false,(125489/200000)⟩⟩,
   .regular ⟨.polynomial 69,[71, 46, 12],⟨areaIndex (0,3,9),true,(215441/500000)⟩⟩, .regular ⟨.polynomial 71,[7, 244, 55],⟨areaIndex (1,2,3),true,(42229/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(42229/100000)⟩, ⟨areaIndex (0,3,9),true,(215441/500000)⟩, ⟨areaIndex (3,5,6),false,(125489/200000)⟩,
   ⟨areaIndex (0,2,8),true,(225367/500000)⟩, ⟨areaIndex (1,5,9),true,(365923/500000)⟩, ⟨areaIndex (1,4,9),true,(365923/500000)⟩,
   ⟨areaIndex (0,5,9),true,(351601/500000)⟩, ⟨areaIndex (0,4,9),true,(351601/500000)⟩, ⟨areaIndex (1,2,7),true,(33239/200000)⟩,
   ⟨areaIndex (0,2,7),true,(24061/125000)⟩, ⟨areaIndex (0,1,7),true,(53517/500000)⟩, ⟨areaIndex (3,8,9),true,(102081/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 87,[28, 243, 31],⟨areaIndex (1,2,4),true,(88133/200000)⟩⟩, .regular ⟨.polynomial 72,[57, 51, 21],⟨areaIndex (2,3,6),true,(407087/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[226, 224, 18],⟨areaIndex (3,5,6),true,(400023/1000000)⟩⟩, .regular ⟨.polynomial 88,[227, 14, 68],⟨areaIndex (3,5,9),true,(337873/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[24, 18, 213],⟨areaIndex (3,6,9),true,(366471/1000000)⟩⟩, .regular ⟨.polynomial 89,[277, 10, 275, 253, 202],⟨areaIndex (0,1,9),true,(100487/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[277, 42, 266, 251, 201],⟨areaIndex (0,3,7),true,(35327/250000)⟩⟩, .regular ⟨.polynomial 76,[245, 229, 5, 232, 190],⟨areaIndex (2,3,8),true,(171009/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[232, 3, 4, 230, 10],⟨areaIndex (3,8,9),true,(104397/1000000)⟩⟩, .regular ⟨.polynomial 78,[272, 225, 266, 50, 212],⟨areaIndex (2,4,5),true,(14707/100000)⟩⟩,
   .regular ⟨.polynomial 90,[254, 223, 15, 226, 202],⟨areaIndex (4,5,9),true,(130269/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 51, 18, 259, 202],⟨areaIndex (0,2,9),true,(105823/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(105823/1000000)⟩, ⟨areaIndex (4,5,9),true,(130269/1000000)⟩, ⟨areaIndex (2,4,5),true,(14707/100000)⟩,
   ⟨areaIndex (3,8,9),true,(104397/1000000)⟩, ⟨areaIndex (2,3,8),true,(171009/1000000)⟩, ⟨areaIndex (0,3,7),true,(35327/250000)⟩,
   ⟨areaIndex (0,1,9),true,(100487/1000000)⟩, ⟨areaIndex (3,6,9),true,(366471/1000000)⟩, ⟨areaIndex (3,5,9),true,(337873/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(400023/1000000)⟩, ⟨areaIndex (2,3,6),true,(407087/1000000)⟩, ⟨areaIndex (1,2,4),true,(88133/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 79,[228, 13, 225, 271, 1, 184, 217],⟨areaIndex (5,8,9),true,(146499/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 64, 251, 281, 12, 271, 208],⟨areaIndex (0,2,6),true,(87977/500000)⟩⟩,
   .regular ⟨.polynomial 23,[249, 27, 244, 261, 55, 259, 212],⟨areaIndex (4,7,8),true,(32813/200000)⟩⟩, .regular ⟨.polynomial 24,[72, 28, 245, 261, 54, 260, 213],⟨areaIndex (5,7,8),true,(179577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[225, 263, 74, 68, 49, 261, 210],⟨areaIndex (4,6,7),true,(85903/500000)⟩⟩, .regular ⟨.polynomial 27,[226, 263, 228, 69, 49, 262, 211],⟨areaIndex (5,6,7),true,(172939/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[42, 23, 227, 288, 66, 261, 112],⟨areaIndex (0,6,9),true,(82651/500000)⟩⟩, .regular ⟨.polynomial 91,[276, 46, 8, 287, 25, 262, 221],⟨areaIndex (1,5,6),true,(13881/125000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 256, 231, 258, 9, 76, 137],⟨areaIndex (4,7,9),true,(52721/500000)⟩⟩, .regular ⟨.polynomial 36,[249, 30, 278, 77, 280, 256, 226],⟨areaIndex (2,5,7),true,(29659/250000)⟩⟩,
   .regular ⟨.polynomial 37,[282, 252, 247, 31, 194, 257, 225],⟨areaIndex (2,3,7),true,(163927/1000000)⟩⟩, .regular ⟨.polynomial 38,[286, 247, 64, 282, 26, 251, 140],⟨areaIndex (0,4,8),true,(5781/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(5781/15625)⟩, ⟨areaIndex (2,3,7),true,(163927/1000000)⟩, ⟨areaIndex (2,5,7),true,(29659/250000)⟩,
   ⟨areaIndex (4,7,9),true,(52721/500000)⟩, ⟨areaIndex (1,5,6),true,(13881/125000)⟩, ⟨areaIndex (0,6,9),true,(82651/500000)⟩,
   ⟨areaIndex (5,6,7),true,(172939/1000000)⟩, ⟨areaIndex (4,6,7),true,(85903/500000)⟩, ⟨areaIndex (5,7,8),true,(179577/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(32813/200000)⟩, ⟨areaIndex (0,2,6),true,(87977/500000)⟩, ⟨areaIndex (5,8,9),true,(146499/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 80,[21, 65, 256, 249, 22, 240, 141],⟨areaIndex (4,6,8),true,(51253/250000)⟩⟩, .regular ⟨.polynomial 40,[296, 57, 283, 29, 293, 21, 224],⟨areaIndex (1,3,6),true,(185311/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[296, 58, 269, 32, 294, 15, 216],⟨areaIndex (0,4,6),true,(124283/1000000)⟩⟩, .regular ⟨.polynomial 43,[290, 236, 67, 51, 15, 10, 229],⟨areaIndex (2,6,7),true,(113579/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[288, 237, 1, 42, 286, 7, 211],⟨areaIndex (0,7,9),true,(153371/1000000)⟩⟩, .regular ⟨.polynomial 45,[276, 238, 272, 43, 3, 8, 212],⟨areaIndex (1,7,9),true,(21057/125000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 275, 7],⟨areaIndex (1,2,3),true,(211561/500000)⟩⟩, .regular ⟨.polynomial 83,[274, 60, 14],⟨areaIndex (1,4,7),true,(198401/500000)⟩⟩,
   .regular ⟨.polynomial 50,[275, 272, 7],⟨areaIndex (1,4,8),true,(97753/250000)⟩⟩, .regular ⟨.polynomial 51,[13, 62, 15],⟨areaIndex (1,5,7),true,(415983/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[269, 264, 19],⟨areaIndex (2,4,8),true,(70013/200000)⟩⟩, .regular ⟨.polynomial 54,[270, 264, 14],⟨areaIndex (2,4,9),true,(145721/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(145721/500000)⟩, ⟨areaIndex (2,4,8),true,(70013/200000)⟩, ⟨areaIndex (1,5,7),true,(415983/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(97753/250000)⟩, ⟨areaIndex (1,4,7),true,(198401/500000)⟩, ⟨areaIndex (1,2,3),true,(211561/500000)⟩,
   ⟨areaIndex (1,7,9),true,(21057/125000)⟩, ⟨areaIndex (0,7,9),true,(153371/1000000)⟩, ⟨areaIndex (2,6,7),true,(113579/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(124283/1000000)⟩, ⟨areaIndex (1,3,6),true,(185311/1000000)⟩, ⟨areaIndex (4,6,8),true,(51253/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[14, 266, 20],⟨areaIndex (2,5,8),true,(391213/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 267, 59],⟨areaIndex (2,6,8),true,(10329/31250)⟩⟩,
   .regular ⟨.polynomial 57,[263, 260, 13],⟨areaIndex (3,4,6),true,(97753/250000)⟩⟩, .regular ⟨.polynomial 58,[264, 259, 24],⟨areaIndex (3,4,7),true,(70013/200000)⟩⟩,
   .regular ⟨.polynomial 84,[264, 31, 27],⟨areaIndex (3,5,9),true,(42987/125000)⟩⟩, .regular ⟨.polynomial 60,[24, 20, 250],⟨areaIndex (4,6,9),true,(46281/125000)⟩⟩,
   .regular ⟨.polynomial 61,[24, 253, 251],⟨areaIndex (5,6,9),true,(358939/1000000)⟩⟩, .support 85 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [5, 230] ⟨areaIndex (2,4,6),true,(165559/1000000)⟩,
   .regular ⟨.polynomial 86,[13],⟨areaIndex (1,2,5),true,(211561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[250, 6, 18, 303, 55, 290, 13],⟨areaIndex (1,6,7),true,(16751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[250, 43, 65, 304, 318, 15, 1],⟨areaIndex (1,2,6),true,(93421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[62, 29, 71, 66, 41, 51, 17],⟨areaIndex (1,6,9),true,(13879/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(13879/62500)⟩, ⟨areaIndex (1,2,6),true,(93421/500000)⟩, ⟨areaIndex (1,6,7),true,(16751/125000)⟩,
   ⟨areaIndex (1,2,5),true,(211561/500000)⟩, ⟨areaIndex (2,4,6),true,(165559/1000000)⟩, ⟨areaIndex (5,6,9),true,(358939/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(46281/125000)⟩, ⟨areaIndex (3,5,9),true,(42987/125000)⟩, ⟨areaIndex (3,4,7),true,(70013/200000)⟩,
   ⟨areaIndex (3,4,6),true,(97753/250000)⟩, ⟨areaIndex (2,6,8),true,(10329/31250)⟩, ⟨areaIndex (2,5,8),true,(391213/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[247, 5, 29, 67, 24, 264, 261],⟨areaIndex (4,6,8),true,(206409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[247, 26, 294, 57, 317, 35, 307],⟨areaIndex (0,6,7),true,(26029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[248, 27, 295, 58, 290, 12, 272],⟨areaIndex (6,7,8),true,(12483/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[68, 281, 63, 59, 295, 41, 267],⟨areaIndex (4,5,7),true,(4271/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[244, 3, 292, 295, 297, 12, 272],⟨areaIndex (3,6,7),true,(33241/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[244, 11, 5, 296, 322, 310, 59],⟨areaIndex (0,5,6),true,(156483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[245, 12, 6, 297, 248, 236],⟨areaIndex (3,6,9),false,(125601/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[245, 12, 7, 35, 22, 271, 268],⟨areaIndex (4,6,8),true,(208397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[245, 281, 21, 48, 254, 253],⟨areaIndex (1,2,8),false,(327781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[246, 282, 22, 49, 289, 54, 275],⟨areaIndex (5,6,8),true,(221069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[243, 42, 288, 36, 264, 258],⟨areaIndex (0,5,7),false,(62379/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[243, 8, 289, 31, 295, 54, 50],⟨areaIndex (3,7,9),true,(28801/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28801/200000)⟩, ⟨areaIndex (0,5,7),false,(62379/100000)⟩, ⟨areaIndex (5,6,8),true,(221069/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(327781/500000)⟩, ⟨areaIndex (4,6,8),true,(208397/1000000)⟩, ⟨areaIndex (3,6,9),false,(125601/200000)⟩,
   ⟨areaIndex (0,5,6),true,(156483/1000000)⟩, ⟨areaIndex (3,6,7),true,(33241/250000)⟩, ⟨areaIndex (4,5,7),true,(4271/40000)⟩,
   ⟨areaIndex (6,7,8),true,(12483/100000)⟩, ⟨areaIndex (0,6,7),true,(26029/250000)⟩, ⟨areaIndex (4,6,8),true,(206409/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[243, 4, 282, 285, 307, 34],⟨areaIndex (1,3,8),true,(35687/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[63, 3, 283, 285, 306, 27, 15],⟨areaIndex (1,7,8),true,(2939/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[64, 4, 284, 286, 21, 57],⟨areaIndex (3,8,9),true,(10529/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[8, 272, 3, 10, 334, 331, 57],⟨areaIndex (0,1,7),true,(107057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[245, 273, 43, 47, 327, 50, 52],⟨areaIndex (0,2,7),true,(97109/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[246, 274, 44, 48, 64, 18, 313],⟨areaIndex (1,2,7),true,(33743/200000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 275],⟨areaIndex (0,4,9),true,(351983/500000)⟩⟩, .regular ⟨.polynomial 64,[17, 276],⟨areaIndex (0,5,9),true,(351983/500000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 277],⟨areaIndex (1,4,9),true,(366929/500000)⟩⟩, .regular ⟨.polynomial 66,[23, 278],⟨areaIndex (1,5,9),true,(366929/500000)⟩⟩,
   .regular ⟨.polynomial 68,[274, 328, 16],⟨areaIndex (3,5,6),false,(627163/1000000)⟩⟩, .regular ⟨.polynomial 69,[64, 42, 11],⟨areaIndex (0,3,9),true,(109671/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(109671/250000)⟩, ⟨areaIndex (3,5,6),false,(627163/1000000)⟩, ⟨areaIndex (1,5,9),true,(366929/500000)⟩,
   ⟨areaIndex (1,4,9),true,(366929/500000)⟩, ⟨areaIndex (0,5,9),true,(351983/500000)⟩, ⟨areaIndex (0,4,9),true,(351983/500000)⟩,
   ⟨areaIndex (1,2,7),true,(33743/200000)⟩, ⟨areaIndex (0,2,7),true,(97109/500000)⟩, ⟨areaIndex (0,1,7),true,(107057/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(10529/100000)⟩, ⟨areaIndex (1,7,8),true,(2939/20000)⟩, ⟨areaIndex (1,3,8),true,(35687/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 71,[6, 317, 49],⟨areaIndex (1,2,3),true,(212821/500000)⟩⟩, .regular ⟨.polynomial 87,[26, 316, 29],⟨areaIndex (1,2,4),true,(445401/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[51, 46, 21],⟨areaIndex (2,3,6),true,(41047/100000)⟩⟩, .regular ⟨.polynomial 74,[299, 297, 17],⟨areaIndex (3,5,6),true,(407069/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[300, 13, 63],⟨areaIndex (3,5,9),true,(344789/1000000)⟩⟩, .regular ⟨.polynomial 75,[24, 17, 286],⟨areaIndex (3,6,9),true,(369969/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[350, 9, 348, 326, 275],⟨areaIndex (0,1,9),true,(12591/125000)⟩⟩, .regular ⟨.polynomial 6,[350, 39, 339, 324, 274],⟨areaIndex (0,3,7),true,(141603/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[318, 302, 5, 305, 263],⟨areaIndex (2,3,8),true,(34307/200000)⟩⟩, .regular ⟨.polynomial 77,[305, 3, 4, 303, 10],⟨areaIndex (3,8,9),true,(105989/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[345, 298, 339, 47, 285],⟨areaIndex (2,4,5),true,(9207/62500)⟩⟩, .regular ⟨.polynomial 90,[327, 296, 14, 299, 275],⟨areaIndex (4,5,9),true,(65291/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(65291/500000)⟩, ⟨areaIndex (2,4,5),true,(9207/62500)⟩, ⟨areaIndex (3,8,9),true,(105989/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(34307/200000)⟩, ⟨areaIndex (0,3,7),true,(141603/1000000)⟩, ⟨areaIndex (0,1,9),true,(12591/125000)⟩,
   ⟨areaIndex (3,6,9),true,(369969/1000000)⟩, ⟨areaIndex (3,5,9),true,(344789/1000000)⟩, ⟨areaIndex (3,5,6),true,(407069/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(41047/100000)⟩, ⟨areaIndex (1,2,4),true,(445401/1000000)⟩, ⟨areaIndex (1,2,3),true,(212821/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[5, 48, 17, 332, 275],⟨areaIndex (0,2,9),true,(53039/500000)⟩⟩, .regular ⟨.polynomial 79,[301, 13, 298, 344, 1, 257, 290],⟨areaIndex (5,8,9),true,(36857/250000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 59, 324, 354, 12, 344, 281],⟨areaIndex (0,2,6),true,(177717/1000000)⟩⟩, .regular ⟨.polynomial 23,[322, 26, 317, 334, 52, 332, 285],⟨areaIndex (4,7,8),true,(82187/500000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 27, 318, 334, 51, 333, 286],⟨areaIndex (5,7,8),true,(180409/1000000)⟩⟩, .regular ⟨.polynomial 26,[298, 336, 68, 63, 47, 334, 283],⟨areaIndex (4,6,7),true,(86853/500000)⟩⟩,
   .regular ⟨.polynomial 27,[299, 336, 301, 64, 47, 335, 284],⟨areaIndex (5,6,7),true,(174111/1000000)⟩⟩, .regular ⟨.polynomial 91,[348, 43, 7, 359, 23, 334, 293],⟨areaIndex (1,5,6),true,(55827/500000)⟩⟩,
   .regular ⟨.polynomial 33,[40, 328, 303, 330, 8, 69, 209],⟨areaIndex (4,7,9),true,(26427/250000)⟩⟩, .regular ⟨.polynomial 36,[321, 28, 350, 70, 352, 328, 298],⟨areaIndex (2,5,7),true,(59463/500000)⟩⟩,
   .regular ⟨.polynomial 37,[354, 324, 319, 29, 266, 329, 297],⟨areaIndex (2,3,7),true,(164209/1000000)⟩⟩, .regular ⟨.polynomial 80,[19, 60, 327, 320, 20, 311, 212],⟨areaIndex (4,6,8),true,(41747/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(41747/200000)⟩, ⟨areaIndex (2,3,7),true,(164209/1000000)⟩, ⟨areaIndex (2,5,7),true,(59463/500000)⟩,
   ⟨areaIndex (4,7,9),true,(26427/250000)⟩, ⟨areaIndex (1,5,6),true,(55827/500000)⟩, ⟨areaIndex (5,6,7),true,(174111/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(86853/500000)⟩, ⟨areaIndex (5,7,8),true,(180409/1000000)⟩, ⟨areaIndex (4,7,8),true,(82187/500000)⟩,
   ⟨areaIndex (0,2,6),true,(177717/1000000)⟩, ⟨areaIndex (5,8,9),true,(36857/250000)⟩, ⟨areaIndex (0,2,9),true,(53039/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[367, 53, 354, 26, 364, 19, 295],⟨areaIndex (1,3,6),true,(186993/1000000)⟩⟩, .regular ⟨.polynomial 41,[367, 54, 340, 29, 365, 13, 287],⟨areaIndex (0,4,6),true,(124807/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[361, 307, 62, 48, 13, 8, 300],⟨areaIndex (2,6,7),true,(28553/250000)⟩⟩, .regular ⟨.polynomial 44,[359, 308, 1, 39, 357, 6, 282],⟨areaIndex (0,7,9),true,(154217/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[347, 309, 343, 40, 3, 7, 283],⟨areaIndex (1,7,9),true,(169343/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 346, 6],⟨areaIndex (1,2,3),true,(106481/250000)⟩⟩,
   .regular ⟨.polynomial 83,[345, 56, 12],⟨areaIndex (1,4,7),true,(200357/500000)⟩⟩, .regular ⟨.polynomial 50,[346, 343, 7],⟨areaIndex (1,4,8),true,(78947/200000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 58, 13],⟨areaIndex (1,5,7),true,(419773/1000000)⟩⟩, .regular ⟨.polynomial 53,[340, 335, 17],⟨areaIndex (2,4,8),true,(175187/500000)⟩⟩,
   .regular ⟨.polynomial 54,[341, 335, 13],⟨areaIndex (2,4,9),true,(72927/250000)⟩⟩, .regular ⟨.polynomial 55,[13, 337, 18],⟨areaIndex (2,5,8),true,(78467/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78467/200000)⟩, ⟨areaIndex (2,4,9),true,(72927/250000)⟩, ⟨areaIndex (2,4,8),true,(175187/500000)⟩,
   ⟨areaIndex (1,5,7),true,(419773/1000000)⟩, ⟨areaIndex (1,4,8),true,(78947/200000)⟩, ⟨areaIndex (1,4,7),true,(200357/500000)⟩,
   ⟨areaIndex (1,2,3),true,(106481/250000)⟩, ⟨areaIndex (1,7,9),true,(169343/1000000)⟩, ⟨areaIndex (0,7,9),true,(154217/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(28553/250000)⟩, ⟨areaIndex (0,4,6),true,(124807/1000000)⟩, ⟨areaIndex (1,3,6),true,(186993/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[9, 338, 57],⟨areaIndex (2,6,8),true,(166021/500000)⟩⟩, .regular ⟨.polynomial 57,[334, 331, 13],⟨areaIndex (3,4,6),true,(78947/200000)⟩⟩,
   .regular ⟨.polynomial 58,[335, 330, 22],⟨areaIndex (3,4,7),true,(175187/500000)⟩⟩, .regular ⟨.polynomial 84,[335, 29, 25],⟨areaIndex (3,5,9),true,(346417/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[22, 19, 321],⟨areaIndex (4,6,9),true,(186207/500000)⟩⟩, .regular ⟨.polynomial 61,[22, 324, 322],⟨areaIndex (5,6,9),true,(360111/1000000)⟩⟩,
   .support 85 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [5, 301] ⟨areaIndex (2,4,6),true,(166317/1000000)⟩, .regular ⟨.polynomial 86,[13],⟨areaIndex (1,2,5),true,(106481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[321, 6, 18, 374, 52, 361, 13],⟨areaIndex (1,6,7),true,(5381/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[321, 41, 63, 375, 389, 15, 1],⟨areaIndex (1,2,6),true,(93873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[59, 27, 68, 64, 39, 48, 17],⟨areaIndex (1,6,9),true,(44723/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[317, 24, 364, 53, 387, 32, 377],⟨areaIndex (0,6,7),true,(3261/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(3261/31250)⟩, ⟨areaIndex (1,6,9),true,(44723/200000)⟩, ⟨areaIndex (1,2,6),true,(93873/500000)⟩,
   ⟨areaIndex (1,6,7),true,(5381/40000)⟩, ⟨areaIndex (1,2,5),true,(106481/250000)⟩, ⟨areaIndex (2,4,6),true,(166317/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(360111/1000000)⟩, ⟨areaIndex (4,6,9),true,(186207/500000)⟩, ⟨areaIndex (3,5,9),true,(346417/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(175187/500000)⟩, ⟨areaIndex (3,4,6),true,(78947/200000)⟩, ⟨areaIndex (2,6,8),true,(166021/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[318, 25, 365, 54, 360, 11, 342],⟨areaIndex (6,7,8),true,(125033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[64, 351, 59, 55, 365, 38, 337],⟨areaIndex (4,5,7),true,(10703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[314, 26, 362, 365, 367, 11, 342],⟨areaIndex (3,6,7),true,(33253/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[314, 10, 4, 366, 392, 380, 55],⟨areaIndex (0,5,6),true,(78281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[315, 11, 5, 367, 322, 313, 360],⟨areaIndex (2,3,6),false,(340867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[315, 11, 6, 33, 21, 341, 338],⟨areaIndex (4,6,8),true,(10511/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[315, 351, 20, 45, 324, 323],⟨areaIndex (1,2,8),false,(163883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[316, 352, 21, 46, 359, 51, 345],⟨areaIndex (5,6,8),true,(56031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 5, 29, 33, 400, 399, 396],⟨areaIndex (0,1,7),true,(10711/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[314, 40, 359, 35, 335, 329],⟨areaIndex (0,5,7),false,(155929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[314, 9, 360, 31, 366, 52, 48],⟨areaIndex (3,7,9),true,(72493/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[314, 5, 353, 356, 378, 34],⟨areaIndex (1,3,8),true,(143009/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(143009/1000000)⟩, ⟨areaIndex (3,7,9),true,(72493/500000)⟩, ⟨areaIndex (0,5,7),false,(155929/250000)⟩,
   ⟨areaIndex (0,1,7),true,(10711/100000)⟩, ⟨areaIndex (5,6,8),true,(56031/250000)⟩, ⟨areaIndex (1,2,8),false,(163883/250000)⟩,
   ⟨areaIndex (4,6,8),true,(10511/50000)⟩, ⟨areaIndex (2,3,6),false,(340867/500000)⟩, ⟨areaIndex (0,5,6),true,(78281/500000)⟩,
   ⟨areaIndex (3,6,7),true,(33253/250000)⟩, ⟨areaIndex (4,5,7),true,(10703/100000)⟩, ⟨areaIndex (6,7,8),true,(125033/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[61, 4, 354, 356, 377, 27, 15],⟨areaIndex (1,7,8),true,(147613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[62, 5, 355, 357, 21, 55],⟨areaIndex (3,8,9),true,(10623/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[315, 343, 41, 44, 397, 47, 49],⟨areaIndex (0,2,7),true,(779/4000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[316, 344, 42, 45, 61, 17, 383],⟨areaIndex (1,2,7),true,(169721/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 345],⟨areaIndex (0,4,9),true,(352101/500000)⟩⟩, .regular ⟨.polynomial 64,[17, 346],⟨areaIndex (0,5,9),true,(352101/500000)⟩⟩,
   .regular ⟨.polynomial 65,[21, 347],⟨areaIndex (1,4,9),true,(47/64)⟩⟩, .regular ⟨.polynomial 66,[22, 348],⟨areaIndex (1,5,9),true,(47/64)⟩⟩,
   .regular ⟨.polynomial 68,[344, 398, 16],⟨areaIndex (3,5,6),false,(156771/250000)⟩⟩, .regular ⟨.polynomial 69,[61, 41, 10],⟨areaIndex (0,3,9),true,(220403/500000)⟩⟩,
   .regular ⟨.polynomial 71,[6, 387, 47],⟨areaIndex (1,2,3),true,(42693/100000)⟩⟩, .regular ⟨.polynomial 87,[25, 386, 28],⟨areaIndex (1,2,4),true,(447063/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(447063/1000000)⟩, ⟨areaIndex (1,2,3),true,(42693/100000)⟩, ⟨areaIndex (0,3,9),true,(220403/500000)⟩,
   ⟨areaIndex (3,5,6),false,(156771/250000)⟩, ⟨areaIndex (1,5,9),true,(47/64)⟩, ⟨areaIndex (1,4,9),true,(47/64)⟩,
   ⟨areaIndex (0,5,9),true,(352101/500000)⟩, ⟨areaIndex (0,4,9),true,(352101/500000)⟩, ⟨areaIndex (1,2,7),true,(169721/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(779/4000)⟩, ⟨areaIndex (3,8,9),true,(10623/100000)⟩, ⟨areaIndex (1,7,8),true,(147613/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 92,[387, 384, 18],⟨areaIndex (1,4,8),true,(19811/50000)⟩⟩, .regular ⟨.polynomial 72,[50, 46, 22],⟨areaIndex (2,3,6),true,(411433/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[371, 368, 20],⟨areaIndex (3,4,6),true,(19811/50000)⟩⟩, .regular ⟨.polynomial 74,[371, 369, 19],⟨areaIndex (3,5,6),true,(102531/250000)⟩⟩,
   .regular ⟨.polynomial 88,[372, 14, 62],⟨areaIndex (3,5,9),true,(173329/500000)⟩⟩, .regular ⟨.polynomial 75,[26, 18, 358],⟨areaIndex (3,6,9),true,(185499/500000)⟩⟩,
   .regular ⟨.polynomial 89,[422, 11, 420, 398, 347],⟨areaIndex (0,1,9),true,(10079/100000)⟩⟩, .regular ⟨.polynomial 6,[422, 40, 411, 396, 346],⟨areaIndex (0,3,7),true,(28333/200000)⟩⟩,
   .regular ⟨.polynomial 76,[390, 374, 6, 377, 335],⟨areaIndex (2,3,8),true,(42921/250000)⟩⟩, .regular ⟨.polynomial 77,[377, 3, 4, 375, 12],⟨areaIndex (3,8,9),true,(1663/15625)⟩⟩,
   .regular ⟨.polynomial 78,[417, 370, 411, 48, 357],⟨areaIndex (2,4,5),true,(73681/500000)⟩⟩, .regular ⟨.polynomial 90,[399, 368, 16, 371, 347],⟨areaIndex (4,5,9),true,(65331/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(65331/500000)⟩, ⟨areaIndex (2,4,5),true,(73681/500000)⟩, ⟨areaIndex (3,8,9),true,(1663/15625)⟩,
   ⟨areaIndex (2,3,8),true,(42921/250000)⟩, ⟨areaIndex (0,3,7),true,(28333/200000)⟩, ⟨areaIndex (0,1,9),true,(10079/100000)⟩,
   ⟨areaIndex (3,6,9),true,(185499/500000)⟩, ⟨areaIndex (3,5,9),true,(173329/500000)⟩, ⟨areaIndex (3,5,6),true,(102531/250000)⟩,
   ⟨areaIndex (3,4,6),true,(19811/50000)⟩, ⟨areaIndex (2,3,6),true,(411433/1000000)⟩, ⟨areaIndex (1,4,8),true,(19811/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[5, 49, 19, 404, 347],⟨areaIndex (0,2,9),true,(106153/1000000)⟩⟩, .regular ⟨.polynomial 79,[373, 15, 370, 416, 1, 329, 362],⟨areaIndex (5,8,9),true,(147679/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 60, 396, 426, 14, 416, 353],⟨areaIndex (0,2,6),true,(178319/1000000)⟩⟩, .regular ⟨.polynomial 23,[394, 27, 389, 406, 53, 404, 357],⟨areaIndex (4,7,8),true,(3289/20000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 28, 390, 406, 52, 405, 358],⟨areaIndex (5,7,8),true,(22583/125000)⟩⟩, .regular ⟨.polynomial 26,[370, 408, 68, 64, 48, 406, 355],⟨areaIndex (4,6,7),true,(34863/200000)⟩⟩,
   .regular ⟨.polynomial 27,[371, 408, 373, 65, 48, 407, 356],⟨areaIndex (5,6,7),true,(21811/125000)⟩⟩, .regular ⟨.polynomial 91,[420, 44, 7, 431, 25, 406, 365],⟨areaIndex (1,5,6),true,(111851/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 400, 375, 402, 8, 69, 281],⟨areaIndex (4,7,9),true,(10579/100000)⟩⟩, .regular ⟨.polynomial 36,[393, 30, 422, 70, 424, 400, 370],⟨areaIndex (2,5,7),true,(59509/500000)⟩⟩,
   .regular ⟨.polynomial 37,[426, 396, 391, 31, 338, 401, 369],⟨areaIndex (2,3,7),true,(32859/200000)⟩⟩, .regular ⟨.polynomial 40,[438, 53, 425, 27, 435, 18, 366],⟨areaIndex (1,3,6),true,(187483/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(187483/1000000)⟩, ⟨areaIndex (2,3,7),true,(32859/200000)⟩, ⟨areaIndex (2,5,7),true,(59509/500000)⟩,
   ⟨areaIndex (4,7,9),true,(10579/100000)⟩, ⟨areaIndex (1,5,6),true,(111851/1000000)⟩, ⟨areaIndex (5,6,7),true,(21811/125000)⟩,
   ⟨areaIndex (4,6,7),true,(34863/200000)⟩, ⟨areaIndex (5,7,8),true,(22583/125000)⟩, ⟨areaIndex (4,7,8),true,(3289/20000)⟩,
   ⟨areaIndex (0,2,6),true,(178319/1000000)⟩, ⟨areaIndex (5,8,9),true,(147679/1000000)⟩, ⟨areaIndex (0,2,9),true,(106153/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[438, 54, 411, 30, 436, 12, 358],⟨areaIndex (0,4,6),true,(124973/1000000)⟩⟩, .regular ⟨.polynomial 43,[432, 378, 62, 49, 12, 7, 371],⟨areaIndex (2,6,7),true,(11441/100000)⟩⟩,
   .regular ⟨.polynomial 44,[430, 379, 1, 39, 428, 5, 353],⟨areaIndex (0,7,9),true,(77237/500000)⟩⟩, .regular ⟨.polynomial 45,[418, 380, 414, 40, 3, 6, 354],⟨areaIndex (1,7,9),true,(169607/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 417, 5],⟨areaIndex (1,2,3),true,(53377/125000)⟩⟩, .regular ⟨.polynomial 83,[416, 56, 11],⟨areaIndex (1,4,7),true,(5023/12500)⟩⟩,
   .regular ⟨.polynomial 51,[10, 57, 11],⟨areaIndex (1,5,7),true,(6576/15625)⟩⟩, .regular ⟨.polynomial 53,[410, 405, 15],⟨areaIndex (2,4,8),true,(7009/20000)⟩⟩,
   .regular ⟨.polynomial 54,[411, 405, 11],⟨areaIndex (2,4,9),true,(29179/100000)⟩⟩, .regular ⟨.polynomial 55,[11, 407, 16],⟨areaIndex (2,5,8),true,(196341/500000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 408, 57],⟨areaIndex (2,6,8),true,(332443/1000000)⟩⟩, .regular ⟨.polynomial 58,[404, 399, 19],⟨areaIndex (3,4,7),true,(7009/20000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(7009/20000)⟩, ⟨areaIndex (2,6,8),true,(332443/1000000)⟩, ⟨areaIndex (2,5,8),true,(196341/500000)⟩,
   ⟨areaIndex (2,4,9),true,(29179/100000)⟩, ⟨areaIndex (2,4,8),true,(7009/20000)⟩, ⟨areaIndex (1,5,7),true,(6576/15625)⟩,
   ⟨areaIndex (1,4,7),true,(5023/12500)⟩, ⟨areaIndex (1,2,3),true,(53377/125000)⟩, ⟨areaIndex (1,7,9),true,(169607/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(77237/500000)⟩, ⟨areaIndex (2,6,7),true,(11441/100000)⟩, ⟨areaIndex (0,4,6),true,(124973/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 84,[404, 26, 22],⟨areaIndex (3,5,9),true,(347111/1000000)⟩⟩, .regular ⟨.polynomial 60,[19, 16, 390],⟨areaIndex (4,6,9),true,(74621/200000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 393, 391],⟨areaIndex (5,6,9),true,(45061/125000)⟩⟩, .support 85 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [4, 370] ⟨areaIndex (2,4,6),true,(83259/500000)⟩,
   .regular ⟨.polynomial 86,[11],⟨areaIndex (1,2,5),true,(53377/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[390, 38, 16, 443, 56, 430, 11],⟨areaIndex (1,6,7),true,(134703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[390, 38, 62, 444, 458, 13, 1],⟨areaIndex (1,2,6),true,(188087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[57, 24, 67, 63, 36, 47, 15],⟨areaIndex (1,6,9),true,(224067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[386, 21, 433, 52, 456, 29, 446],⟨areaIndex (0,6,7),true,(104433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[387, 22, 434, 53, 429, 10, 411],⟨areaIndex (6,7,8),true,(62543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[63, 420, 57, 54, 434, 35, 406],⟨areaIndex (4,5,7),true,(107097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[383, 65, 431, 434, 436, 11, 411],⟨areaIndex (3,6,7),true,(4157/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(4157/31250)⟩, ⟨areaIndex (4,5,7),true,(107097/1000000)⟩, ⟨areaIndex (6,7,8),true,(62543/500000)⟩,
   ⟨areaIndex (0,6,7),true,(104433/1000000)⟩, ⟨areaIndex (1,6,9),true,(224067/1000000)⟩, ⟨areaIndex (1,2,6),true,(188087/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(134703/1000000)⟩, ⟨areaIndex (1,2,5),true,(53377/125000)⟩, ⟨areaIndex (2,4,6),true,(83259/500000)⟩,
   ⟨areaIndex (5,6,9),true,(45061/125000)⟩, ⟨areaIndex (4,6,9),true,(74621/200000)⟩, ⟨areaIndex (3,5,9),true,(347111/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[383, 10, 4, 435, 461, 449, 54],⟨areaIndex (0,5,6),true,(156587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[384, 11, 5, 436, 391, 382, 429],⟨areaIndex (2,3,6),false,(340811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[384, 11, 6, 30, 49, 410, 407],⟨areaIndex (4,6,8),true,(5273/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[384, 420, 19, 42, 393, 392],⟨areaIndex (1,2,8),false,(26221/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[385, 421, 20, 43, 428, 48, 414],⟨areaIndex (5,6,8),true,(56357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 5, 27, 30, 469, 468, 465],⟨areaIndex (0,1,7),true,(1674/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[383, 37, 428, 32, 404, 398],⟨areaIndex (0,5,7),false,(155923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[383, 9, 429, 29, 435, 49, 45],⟨areaIndex (3,7,9),true,(145271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[383, 5, 422, 425, 447, 32],⟨areaIndex (1,3,8),true,(28617/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[60, 4, 423, 425, 446, 26, 15],⟨areaIndex (1,7,8),true,(4619/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[61, 5, 424, 426, 21, 52],⟨areaIndex (3,8,9),true,(106499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[384, 412, 38, 41, 466, 44, 46],⟨areaIndex (0,2,7),true,(194923/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(194923/1000000)⟩, ⟨areaIndex (3,8,9),true,(106499/1000000)⟩, ⟨areaIndex (1,7,8),true,(4619/31250)⟩,
   ⟨areaIndex (1,3,8),true,(28617/200000)⟩, ⟨areaIndex (3,7,9),true,(145271/1000000)⟩, ⟨areaIndex (0,5,7),false,(155923/250000)⟩,
   ⟨areaIndex (0,1,7),true,(1674/15625)⟩, ⟨areaIndex (5,6,8),true,(56357/250000)⟩, ⟨areaIndex (1,2,8),false,(26221/40000)⟩,
   ⟨areaIndex (4,6,8),true,(5273/25000)⟩, ⟨areaIndex (2,3,6),false,(340811/500000)⟩, ⟨areaIndex (0,5,6),true,(156587/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[385, 413, 39, 42, 60, 17, 452],⟨areaIndex (1,2,7),true,(170077/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 414],⟨areaIndex (0,4,9),true,(704283/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 415],⟨areaIndex (0,5,9),true,(704283/1000000)⟩⟩, .regular ⟨.polynomial 65,[21, 416],⟨areaIndex (1,4,9),true,(734553/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[22, 417],⟨areaIndex (1,5,9),true,(734553/1000000)⟩⟩, .regular ⟨.polynomial 68,[413, 467, 16],⟨areaIndex (3,5,6),false,(627059/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[58, 39, 10],⟨areaIndex (0,3,9),true,(44141/100000)⟩⟩, .regular ⟨.polynomial 71,[6, 456, 44],⟨areaIndex (1,2,3),true,(106843/250000)⟩⟩,
   .regular ⟨.polynomial 87,[25, 455, 28],⟨areaIndex (1,2,4),true,(89521/200000)⟩⟩, .regular ⟨.polynomial 92,[456, 453, 18],⟨areaIndex (1,4,8),true,(9923/25000)⟩⟩,
   .regular ⟨.polynomial 72,[47, 44, 22],⟨areaIndex (2,3,6),true,(411729/1000000)⟩⟩, .regular ⟨.polynomial 73,[440, 437, 20],⟨areaIndex (3,4,6),true,(9923/25000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(9923/25000)⟩, ⟨areaIndex (2,3,6),true,(411729/1000000)⟩, ⟨areaIndex (1,4,8),true,(9923/25000)⟩,
   ⟨areaIndex (1,2,4),true,(89521/200000)⟩, ⟨areaIndex (1,2,3),true,(106843/250000)⟩, ⟨areaIndex (0,3,9),true,(44141/100000)⟩,
   ⟨areaIndex (3,5,6),false,(627059/1000000)⟩, ⟨areaIndex (1,5,9),true,(734553/1000000)⟩, ⟨areaIndex (1,4,9),true,(734553/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(704283/1000000)⟩, ⟨areaIndex (0,4,9),true,(704283/1000000)⟩, ⟨areaIndex (1,2,7),true,(170077/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 74,[440, 438, 19],⟨areaIndex (3,5,6),true,(102857/250000)⟩⟩, .regular ⟨.polynomial 88,[441, 14, 59],⟨areaIndex (3,5,9),true,(173589/500000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 18, 427],⟨areaIndex (3,6,9),true,(74259/200000)⟩⟩, .regular ⟨.polynomial 89,[491, 11, 489, 467, 416],⟨areaIndex (0,1,9),true,(25203/250000)⟩⟩,
   .regular ⟨.polynomial 6,[491, 40, 480, 465, 415],⟨areaIndex (0,3,7),true,(1771/12500)⟩⟩, .regular ⟨.polynomial 76,[459, 443, 6, 446, 404],⟨areaIndex (2,3,8),true,(17173/100000)⟩⟩,
   .regular ⟨.polynomial 77,[446, 3, 4, 444, 12],⟨areaIndex (3,8,9),true,(106557/1000000)⟩⟩, .regular ⟨.polynomial 78,[486, 439, 480, 47, 426],⟨areaIndex (2,4,5),true,(73687/500000)⟩⟩,
   .regular ⟨.polynomial 90,[468, 437, 16, 440, 416],⟨areaIndex (4,5,9),true,(13069/100000)⟩⟩, .regular ⟨.polynomial 13,[5, 48, 19, 473, 416],⟨areaIndex (0,2,9),true,(53089/500000)⟩⟩,
   .regular ⟨.polynomial 79,[442, 15, 439, 485, 1, 398, 431],⟨areaIndex (5,8,9),true,(18469/125000)⟩⟩, .regular ⟨.polynomial 19,[15, 58, 465, 495, 14, 485, 422],⟨areaIndex (0,2,6),true,(178517/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(178517/1000000)⟩, ⟨areaIndex (5,8,9),true,(18469/125000)⟩, ⟨areaIndex (0,2,9),true,(53089/500000)⟩,
   ⟨areaIndex (4,5,9),true,(13069/100000)⟩, ⟨areaIndex (2,4,5),true,(73687/500000)⟩, ⟨areaIndex (3,8,9),true,(106557/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(17173/100000)⟩, ⟨areaIndex (0,3,7),true,(1771/12500)⟩, ⟨areaIndex (0,1,9),true,(25203/250000)⟩,
   ⟨areaIndex (3,6,9),true,(74259/200000)⟩, ⟨areaIndex (3,5,9),true,(173589/500000)⟩, ⟨areaIndex (3,5,6),true,(102857/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[463, 27, 458, 475, 52, 473, 426],⟨areaIndex (4,7,8),true,(164471/1000000)⟩⟩, .regular ⟨.polynomial 24,[63, 28, 459, 475, 51, 474, 427],⟨areaIndex (5,7,8),true,(90371/500000)⟩⟩,
   .regular ⟨.polynomial 26,[439, 477, 65, 62, 48, 475, 424],⟨areaIndex (4,6,7),true,(87251/500000)⟩⟩, .regular ⟨.polynomial 27,[440, 477, 442, 63, 48, 476, 425],⟨areaIndex (5,6,7),true,(174603/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[489, 44, 7, 500, 25, 475, 434],⟨areaIndex (1,5,6),true,(111911/1000000)⟩⟩, .regular ⟨.polynomial 33,[42, 469, 444, 471, 8, 66, 350],⟨areaIndex (4,7,9),true,(52907/500000)⟩⟩,
   .regular ⟨.polynomial 36,[462, 30, 491, 67, 493, 469, 439],⟨areaIndex (2,5,7),true,(119047/1000000)⟩⟩, .regular ⟨.polynomial 37,[495, 465, 460, 31, 407, 470, 438],⟨areaIndex (2,3,7),true,(164323/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[507, 53, 494, 27, 504, 18, 435],⟨areaIndex (1,3,6),true,(187633/1000000)⟩⟩, .regular ⟨.polynomial 41,[507, 54, 480, 30, 505, 12, 427],⟨areaIndex (0,4,6),true,(125027/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[501, 447, 61, 49, 12, 7, 440],⟨areaIndex (2,6,7),true,(57237/500000)⟩⟩, .regular ⟨.polynomial 44,[499, 448, 1, 39, 497, 5, 422],⟨areaIndex (0,7,9),true,(3091/20000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(3091/20000)⟩, ⟨areaIndex (2,6,7),true,(57237/500000)⟩, ⟨areaIndex (0,4,6),true,(125027/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(187633/1000000)⟩, ⟨areaIndex (2,3,7),true,(164323/1000000)⟩, ⟨areaIndex (2,5,7),true,(119047/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(52907/500000)⟩, ⟨areaIndex (1,5,6),true,(111911/1000000)⟩, ⟨areaIndex (5,6,7),true,(174603/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(87251/500000)⟩, ⟨areaIndex (5,7,8),true,(90371/500000)⟩, ⟨areaIndex (4,7,8),true,(164471/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 45,[487, 449, 483, 40, 3, 6, 423],⟨areaIndex (1,7,9),true,(84843/500000)⟩⟩, .regular ⟨.polynomial 48,[36, 486, 5],⟨areaIndex (1,2,3),true,(2137/5000)⟩⟩,
   .regular ⟨.polynomial 83,[485, 56, 11],⟨areaIndex (1,4,7),true,(80441/200000)⟩⟩, .regular ⟨.polynomial 51,[10, 57, 11],⟨areaIndex (1,5,7),true,(421217/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[479, 474, 15],⟨areaIndex (2,4,8),true,(350471/1000000)⟩⟩, .regular ⟨.polynomial 54,[480, 474, 11],⟨areaIndex (2,4,9),true,(145907/500000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 476, 16],⟨areaIndex (2,5,8),true,(392789/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 477, 57],⟨areaIndex (2,6,8),true,(4157/12500)⟩⟩,
   .regular ⟨.polynomial 58,[473, 468, 19],⟨areaIndex (3,4,7),true,(350471/1000000)⟩⟩, .regular ⟨.polynomial 84,[473, 26, 22],⟨areaIndex (3,5,9),true,(347309/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 16, 459],⟨areaIndex (4,6,9),true,(93329/250000)⟩⟩, .regular ⟨.polynomial 61,[19, 462, 460],⟨areaIndex (5,6,9),true,(360603/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(360603/1000000)⟩, ⟨areaIndex (4,6,9),true,(93329/250000)⟩, ⟨areaIndex (3,5,9),true,(347309/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(350471/1000000)⟩, ⟨areaIndex (2,6,8),true,(4157/12500)⟩, ⟨areaIndex (2,5,8),true,(392789/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(145907/500000)⟩, ⟨areaIndex (2,4,8),true,(350471/1000000)⟩, ⟨areaIndex (1,5,7),true,(421217/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(80441/200000)⟩, ⟨areaIndex (1,2,3),true,(2137/5000)⟩, ⟨areaIndex (1,7,9),true,(84843/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.support 85 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [4, 439] ⟨areaIndex (2,4,6),true,(10411/62500)⟩, .regular ⟨.polynomial 86,[11],⟨areaIndex (1,2,5),true,(2137/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[459, 38, 16, 512, 56, 499, 11],⟨areaIndex (1,6,7),true,(134769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[459, 38, 62, 513, 527, 13, 1],⟨areaIndex (1,2,6),true,(37641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[57, 24, 67, 63, 36, 47, 15],⟨areaIndex (1,6,9),true,(224219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[455, 21, 502, 52, 525, 29, 515],⟨areaIndex (0,6,7),true,(104459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[456, 22, 503, 53, 498, 10, 480],⟨areaIndex (6,7,8),true,(62551/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[63, 489, 57, 54, 503, 35, 475],⟨areaIndex (4,5,7),true,(26779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[452, 65, 500, 503, 505, 11, 480],⟨areaIndex (3,6,7),true,(133027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[452, 10, 4, 504, 530, 518, 54],⟨areaIndex (0,5,6),true,(31319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[453, 11, 5, 505, 460, 451, 498],⟨areaIndex (2,3,6),false,(170397/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[453, 11, 6, 30, 49, 479, 476],⟨areaIndex (4,6,8),true,(21123/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(21123/100000)⟩, ⟨areaIndex (2,3,6),false,(170397/250000)⟩, ⟨areaIndex (0,5,6),true,(31319/200000)⟩,
   ⟨areaIndex (3,6,7),true,(133027/1000000)⟩, ⟨areaIndex (4,5,7),true,(26779/250000)⟩, ⟨areaIndex (6,7,8),true,(62551/500000)⟩,
   ⟨areaIndex (0,6,7),true,(104459/1000000)⟩, ⟨areaIndex (1,6,9),true,(224219/1000000)⟩, ⟨areaIndex (1,2,6),true,(37641/200000)⟩,
   ⟨areaIndex (1,6,7),true,(134769/1000000)⟩, ⟨areaIndex (1,2,5),true,(2137/5000)⟩, ⟨areaIndex (2,4,6),true,(10411/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[453, 489, 19, 42, 462, 461],⟨areaIndex (1,2,8),false,(327761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[454, 490, 20, 43, 497, 48, 483],⟨areaIndex (5,6,8),true,(11299/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 5, 27, 30, 538, 537, 534],⟨areaIndex (0,1,7),true,(21429/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[452, 37, 497, 32, 473, 467],⟨areaIndex (0,5,7),false,(124737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[452, 9, 498, 29, 504, 49, 45],⟨areaIndex (3,7,9),true,(18169/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[452, 5, 491, 494, 516, 32],⟨areaIndex (1,3,8),true,(35777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[60, 4, 492, 494, 515, 26, 15],⟨areaIndex (1,7,8),true,(147873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[61, 5, 493, 495, 21, 52],⟨areaIndex (3,8,9),true,(106577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[453, 481, 38, 41, 535, 44, 46],⟨areaIndex (0,2,7),true,(194979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[454, 482, 39, 42, 60, 17, 521],⟨areaIndex (1,2,7),true,(85097/500000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 483],⟨areaIndex (0,4,9),true,(704309/1000000)⟩⟩, .regular ⟨.polynomial 64,[17, 484],⟨areaIndex (0,5,9),true,(704309/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(704309/1000000)⟩, ⟨areaIndex (0,4,9),true,(704309/1000000)⟩, ⟨areaIndex (1,2,7),true,(85097/500000)⟩,
   ⟨areaIndex (0,2,7),true,(194979/1000000)⟩, ⟨areaIndex (3,8,9),true,(106577/1000000)⟩, ⟨areaIndex (1,7,8),true,(147873/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(35777/250000)⟩, ⟨areaIndex (3,7,9),true,(18169/125000)⟩, ⟨areaIndex (0,5,7),false,(124737/200000)⟩,
   ⟨areaIndex (0,1,7),true,(21429/200000)⟩, ⟨areaIndex (5,6,8),true,(11299/50000)⟩, ⟨areaIndex (1,2,8),false,(327761/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 65,[21, 485],⟨areaIndex (1,4,9),true,(734619/1000000)⟩⟩, .regular ⟨.polynomial 66,[22, 486],⟨areaIndex (1,5,9),true,(734619/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[482, 536, 16],⟨areaIndex (3,5,6),false,(627051/1000000)⟩⟩, .regular ⟨.polynomial 69,[58, 39, 10],⟨areaIndex (0,3,9),true,(220791/500000)⟩⟩,
   .regular ⟨.polynomial 71,[6, 525, 44],⟨areaIndex (1,2,3),true,(427517/1000000)⟩⟩, .regular ⟨.polynomial 87,[25, 524, 28],⟨areaIndex (1,2,4),true,(447781/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[525, 522, 18],⟨areaIndex (1,4,8),true,(39723/100000)⟩⟩, .regular ⟨.polynomial 72,[47, 44, 22],⟨areaIndex (2,3,6),true,(25739/62500)⟩⟩,
   .regular ⟨.polynomial 73,[509, 506, 20],⟨areaIndex (3,4,6),true,(39723/100000)⟩⟩, .regular ⟨.polynomial 74,[509, 507, 19],⟨areaIndex (3,5,6),true,(20599/50000)⟩⟩,
   .regular ⟨.polynomial 88,[510, 14, 59],⟨areaIndex (3,5,9),true,(347329/1000000)⟩⟩, .regular ⟨.polynomial 75,[26, 18, 496],⟨areaIndex (3,6,9),true,(371379/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(371379/1000000)⟩, ⟨areaIndex (3,5,9),true,(347329/1000000)⟩, ⟨areaIndex (3,5,6),true,(20599/50000)⟩,
   ⟨areaIndex (3,4,6),true,(39723/100000)⟩, ⟨areaIndex (2,3,6),true,(25739/62500)⟩, ⟨areaIndex (1,4,8),true,(39723/100000)⟩,
   ⟨areaIndex (1,2,4),true,(447781/1000000)⟩, ⟨areaIndex (1,2,3),true,(427517/1000000)⟩, ⟨areaIndex (0,3,9),true,(220791/500000)⟩,
   ⟨areaIndex (3,5,6),false,(627051/1000000)⟩, ⟨areaIndex (1,5,9),true,(734619/1000000)⟩, ⟨areaIndex (1,4,9),true,(734619/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 89,[560, 11, 558, 536, 485],⟨areaIndex (0,1,9),true,(5041/50000)⟩⟩, .regular ⟨.polynomial 6,[560, 40, 549, 534, 484],⟨areaIndex (0,3,7),true,(35421/250000)⟩⟩,
   .regular ⟨.polynomial 76,[528, 512, 6, 515, 473],⟨areaIndex (2,3,8),true,(34349/200000)⟩⟩, .regular ⟨.polynomial 77,[515, 3, 4, 513, 12],⟨areaIndex (3,8,9),true,(106593/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[555, 508, 549, 47, 495],⟨areaIndex (2,4,5),true,(73689/500000)⟩⟩, .regular ⟨.polynomial 90,[537, 506, 16, 509, 485],⟨areaIndex (4,5,9),true,(1307/10000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 48, 19, 542, 485],⟨areaIndex (0,2,9),true,(53093/500000)⟩⟩, .regular ⟨.polynomial 79,[511, 15, 508, 554, 1, 467, 500],⟨areaIndex (5,8,9),true,(147773/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 58, 534, 564, 14, 554, 491],⟨areaIndex (0,2,6),true,(178581/1000000)⟩⟩, .regular ⟨.polynomial 23,[532, 27, 527, 544, 52, 542, 495],⟨areaIndex (4,7,8),true,(41119/250000)⟩⟩,
   .regular ⟨.polynomial 24,[63, 28, 528, 544, 51, 543, 496],⟨areaIndex (5,7,8),true,(180767/1000000)⟩⟩, .regular ⟨.polynomial 26,[508, 546, 65, 62, 48, 544, 493],⟨areaIndex (4,6,7),true,(87279/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(87279/500000)⟩, ⟨areaIndex (5,7,8),true,(180767/1000000)⟩, ⟨areaIndex (4,7,8),true,(41119/250000)⟩,
   ⟨areaIndex (0,2,6),true,(178581/1000000)⟩, ⟨areaIndex (5,8,9),true,(147773/1000000)⟩, ⟨areaIndex (0,2,9),true,(53093/500000)⟩,
   ⟨areaIndex (4,5,9),true,(1307/10000)⟩, ⟨areaIndex (2,4,5),true,(73689/500000)⟩, ⟨areaIndex (3,8,9),true,(106593/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(34349/200000)⟩, ⟨areaIndex (0,3,7),true,(35421/250000)⟩, ⟨areaIndex (0,1,9),true,(5041/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 27,[509, 546, 511, 63, 48, 545, 494],⟨areaIndex (5,6,7),true,(87319/500000)⟩⟩, .regular ⟨.polynomial 91,[558, 44, 7, 569, 25, 544, 503],⟨areaIndex (1,5,6),true,(11193/100000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 538, 513, 540, 8, 66, 419],⟨areaIndex (4,7,9),true,(52911/500000)⟩⟩, .regular ⟨.polynomial 36,[531, 30, 560, 67, 562, 538, 508],⟨areaIndex (2,5,7),true,(7441/62500)⟩⟩,
   .regular ⟨.polynomial 37,[564, 534, 529, 31, 476, 539, 507],⟨areaIndex (2,3,7),true,(41083/250000)⟩⟩, .regular ⟨.polynomial 40,[576, 53, 563, 27, 573, 18, 504],⟨areaIndex (1,3,6),true,(187679/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[576, 54, 549, 30, 574, 12, 496],⟨areaIndex (0,4,6),true,(125043/1000000)⟩⟩, .regular ⟨.polynomial 43,[570, 516, 61, 49, 12, 7, 509],⟨areaIndex (2,6,7),true,(57247/500000)⟩⟩,
   .regular ⟨.polynomial 44,[568, 517, 1, 39, 566, 5, 491],⟨areaIndex (0,7,9),true,(38643/250000)⟩⟩, .regular ⟨.polynomial 45,[556, 518, 552, 40, 3, 6, 492],⟨areaIndex (1,7,9),true,(169709/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 555, 5],⟨areaIndex (1,2,3),true,(213763/500000)⟩⟩, .regular ⟨.polynomial 83,[554, 56, 11],⟨areaIndex (1,4,7),true,(402327/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(402327/1000000)⟩, ⟨areaIndex (1,2,3),true,(213763/500000)⟩, ⟨areaIndex (1,7,9),true,(169709/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(38643/250000)⟩, ⟨areaIndex (2,6,7),true,(57247/500000)⟩, ⟨areaIndex (0,4,6),true,(125043/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(187679/1000000)⟩, ⟨areaIndex (2,3,7),true,(41083/250000)⟩, ⟨areaIndex (2,5,7),true,(7441/62500)⟩,
   ⟨areaIndex (4,7,9),true,(52911/500000)⟩, ⟨areaIndex (1,5,6),true,(11193/100000)⟩, ⟨areaIndex (5,6,7),true,(87319/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 51,[10, 57, 11],⟨areaIndex (1,5,7),true,(421337/1000000)⟩⟩, .regular ⟨.polynomial 53,[548, 543, 15],⟨areaIndex (2,4,8),true,(87619/250000)⟩⟩,
   .regular ⟨.polynomial 54,[549, 543, 11],⟨areaIndex (2,4,9),true,(145911/500000)⟩⟩, .regular ⟨.polynomial 56,[7, 545, 56],⟨areaIndex (2,6,8),true,(83149/250000)⟩⟩,
   .regular ⟨.polynomial 58,[541, 536, 18],⟨areaIndex (3,4,7),true,(87619/250000)⟩⟩, .regular ⟨.polynomial 84,[541, 25, 21],⟨areaIndex (3,5,9),true,(173683/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 15, 527],⟨areaIndex (4,6,9),true,(18669/50000)⟩⟩, .regular ⟨.polynomial 61,[18, 530, 528],⟨areaIndex (5,6,9),true,(180319/500000)⟩⟩,
   .support 85 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [4, 507] ⟨areaIndex (2,4,6),true,(83297/500000)⟩, .regular ⟨.polynomial 86,[10],⟨areaIndex (1,2,5),true,(213763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[527, 37, 15, 580, 55, 567, 10],⟨areaIndex (1,6,7),true,(16849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[527, 37, 61, 581, 595, 12, 1],⟨areaIndex (1,2,6),true,(47061/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(47061/250000)⟩, ⟨areaIndex (1,6,7),true,(16849/125000)⟩, ⟨areaIndex (1,2,5),true,(213763/500000)⟩,
   ⟨areaIndex (2,4,6),true,(83297/500000)⟩, ⟨areaIndex (5,6,9),true,(180319/500000)⟩, ⟨areaIndex (4,6,9),true,(18669/50000)⟩,
   ⟨areaIndex (3,5,9),true,(173683/500000)⟩, ⟨areaIndex (3,4,7),true,(87619/250000)⟩, ⟨areaIndex (2,6,8),true,(83149/250000)⟩,
   ⟨areaIndex (2,4,9),true,(145911/500000)⟩, ⟨areaIndex (2,4,8),true,(87619/250000)⟩, ⟨areaIndex (1,5,7),true,(421337/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[56, 23, 66, 62, 35, 46, 14],⟨areaIndex (1,6,9),true,(224269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[523, 20, 570, 51, 593, 28, 583],⟨areaIndex (0,6,7),true,(26117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[524, 21, 571, 52, 566, 10, 548],⟨areaIndex (6,7,8),true,(125107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[62, 557, 56, 53, 571, 34, 543],⟨areaIndex (4,5,7),true,(53561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[520, 64, 568, 571, 573, 11, 548],⟨areaIndex (3,6,7),true,(33257/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[520, 10, 4, 572, 598, 586, 53],⟨areaIndex (0,5,6),true,(78299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[521, 11, 5, 573, 528, 519, 566],⟨areaIndex (2,3,6),false,(681577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[521, 11, 6, 29, 48, 547, 544],⟨areaIndex (4,6,8),true,(105681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[521, 557, 18, 41, 564, 46, 550],⟨areaIndex (5,6,8),true,(226213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[2, 4, 25, 28, 605, 604, 601],⟨areaIndex (0,1,7),true,(26787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[519, 35, 564, 30, 540, 534],⟨areaIndex (0,5,7),false,(311841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[519, 8, 565, 27, 571, 47, 43],⟨areaIndex (3,7,9),true,(4543/31250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4543/31250)⟩, ⟨areaIndex (0,5,7),false,(311841/500000)⟩, ⟨areaIndex (0,1,7),true,(26787/250000)⟩,
   ⟨areaIndex (5,6,8),true,(226213/1000000)⟩, ⟨areaIndex (4,6,8),true,(105681/500000)⟩, ⟨areaIndex (2,3,6),false,(681577/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(78299/500000)⟩, ⟨areaIndex (3,6,7),true,(33257/250000)⟩, ⟨areaIndex (4,5,7),true,(53561/500000)⟩,
   ⟨areaIndex (6,7,8),true,(125107/1000000)⟩, ⟨areaIndex (0,6,7),true,(26117/250000)⟩, ⟨areaIndex (1,6,9),true,(224269/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[519, 4, 558, 561, 583, 30],⟨areaIndex (1,3,8),true,(35779/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[58, 4, 559, 561, 582, 24, 14],⟨areaIndex (1,7,8),true,(29579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[59, 5, 560, 562, 20, 50],⟨areaIndex (3,8,9),true,(106599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[520, 548, 36, 39, 602, 42, 44],⟨areaIndex (0,2,7),true,(97499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[521, 549, 37, 40, 58, 16, 588],⟨areaIndex (1,2,7),true,(21279/125000)⟩⟩, .regular ⟨.polynomial 63,[15, 550],⟨areaIndex (0,4,9),true,(352159/500000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 551],⟨areaIndex (0,5,9),true,(352159/500000)⟩⟩, .regular ⟨.polynomial 65,[20, 552],⟨areaIndex (1,4,9),true,(367321/500000)⟩⟩,
   .regular ⟨.polynomial 66,[21, 553],⟨areaIndex (1,5,9),true,(367321/500000)⟩⟩, .regular ⟨.polynomial 68,[549, 603, 15],⟨areaIndex (3,5,6),false,(78381/125000)⟩⟩,
   .regular ⟨.polynomial 69,[56, 37, 10],⟨areaIndex (0,3,9),true,(13801/31250)⟩⟩, .regular ⟨.polynomial 71,[6, 592, 42],⟨areaIndex (1,2,3),true,(106891/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(106891/250000)⟩, ⟨areaIndex (0,3,9),true,(13801/31250)⟩, ⟨areaIndex (3,5,6),false,(78381/125000)⟩,
   ⟨areaIndex (1,5,9),true,(367321/500000)⟩, ⟨areaIndex (1,4,9),true,(367321/500000)⟩, ⟨areaIndex (0,5,9),true,(352159/500000)⟩,
   ⟨areaIndex (0,4,9),true,(352159/500000)⟩, ⟨areaIndex (1,2,7),true,(21279/125000)⟩, ⟨areaIndex (0,2,7),true,(97499/500000)⟩,
   ⟨areaIndex (3,8,9),true,(106599/1000000)⟩, ⟨areaIndex (1,7,8),true,(29579/200000)⟩, ⟨areaIndex (1,3,8),true,(35779/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 87,[24, 591, 27],⟨areaIndex (1,2,4),true,(223919/500000)⟩⟩, .regular ⟨.polynomial 92,[592, 589, 17],⟨areaIndex (1,4,8),true,(198681/500000)⟩⟩,
   .regular ⟨.polynomial 72,[45, 42, 21],⟨areaIndex (2,3,6),true,(205927/500000)⟩⟩, .regular ⟨.polynomial 73,[576, 573, 19],⟨areaIndex (3,4,6),true,(198681/500000)⟩⟩,
   .regular ⟨.polynomial 74,[576, 574, 19],⟨areaIndex (3,5,6),true,(412213/1000000)⟩⟩, .regular ⟨.polynomial 88,[577, 14, 57],⟨areaIndex (3,5,9),true,(86843/250000)⟩⟩,
   .regular ⟨.polynomial 75,[25, 18, 563],⟨areaIndex (3,6,9),true,(92851/250000)⟩⟩, .regular ⟨.polynomial 89,[627, 11, 625, 603, 552],⟨areaIndex (0,1,9),true,(50411/500000)⟩⟩,
   .regular ⟨.polynomial 76,[594, 578, 5, 581, 539],⟨areaIndex (2,3,8),true,(687/4000)⟩⟩, .regular ⟨.polynomial 77,[581, 2, 3, 579, 11],⟨areaIndex (3,8,9),true,(26651/250000)⟩⟩,
   .regular ⟨.polynomial 78,[621, 574, 615, 44, 561],⟨areaIndex (2,4,5),true,(147379/1000000)⟩⟩, .regular ⟨.polynomial 90,[603, 572, 15, 575, 551],⟨areaIndex (4,5,9),true,(8169/62500)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(8169/62500)⟩, ⟨areaIndex (2,4,5),true,(147379/1000000)⟩, ⟨areaIndex (3,8,9),true,(26651/250000)⟩,
   ⟨areaIndex (2,3,8),true,(687/4000)⟩, ⟨areaIndex (0,1,9),true,(50411/500000)⟩, ⟨areaIndex (3,6,9),true,(92851/250000)⟩,
   ⟨areaIndex (3,5,9),true,(86843/250000)⟩, ⟨areaIndex (3,5,6),true,(412213/1000000)⟩, ⟨areaIndex (3,4,6),true,(198681/500000)⟩,
   ⟨areaIndex (2,3,6),true,(205927/500000)⟩, ⟨areaIndex (1,4,8),true,(198681/500000)⟩, ⟨areaIndex (1,2,4),true,(223919/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 13,[4, 45, 18, 608, 551],⟨areaIndex (0,2,9),true,(26547/250000)⟩⟩, .regular ⟨.polynomial 79,[577, 14, 574, 620, 1, 533, 566],⟨areaIndex (5,8,9),true,(147779/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 55, 600, 630, 13, 620, 557],⟨areaIndex (0,2,6),true,(178601/1000000)⟩⟩, .regular ⟨.polynomial 23,[598, 26, 593, 610, 49, 608, 561],⟨areaIndex (4,7,8),true,(82239/500000)⟩⟩,
   .regular ⟨.polynomial 26,[573, 611, 61, 58, 45, 609, 558],⟨areaIndex (4,6,7),true,(10911/62500)⟩⟩, .regular ⟨.polynomial 27,[574, 611, 576, 59, 45, 610, 559],⟨areaIndex (5,6,7),true,(21831/125000)⟩⟩,
   .regular ⟨.polynomial 91,[623, 41, 6, 634, 23, 609, 568],⟨areaIndex (1,5,6),true,(111937/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 603, 578, 605, 7, 62, 484],⟨areaIndex (4,7,9),true,(3307/31250)⟩⟩,
   .regular ⟨.polynomial 37,[628, 598, 593, 28, 540, 603, 571],⟨areaIndex (2,3,7),true,(32867/200000)⟩⟩, .regular ⟨.polynomial 40,[640, 49, 627, 24, 637, 15, 568],⟨areaIndex (1,3,6),true,(187693/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[640, 50, 613, 27, 638, 10, 560],⟨areaIndex (0,4,6),true,(125049/1000000)⟩⟩, .regular ⟨.polynomial 43,[634, 580, 56, 45, 10, 6, 573],⟨areaIndex (2,6,7),true,(229/2000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(229/2000)⟩, ⟨areaIndex (0,4,6),true,(125049/1000000)⟩, ⟨areaIndex (1,3,6),true,(187693/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32867/200000)⟩, ⟨areaIndex (4,7,9),true,(3307/31250)⟩, ⟨areaIndex (1,5,6),true,(111937/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(21831/125000)⟩, ⟨areaIndex (4,6,7),true,(10911/62500)⟩, ⟨areaIndex (4,7,8),true,(82239/500000)⟩,
   ⟨areaIndex (0,2,6),true,(178601/1000000)⟩, ⟨areaIndex (5,8,9),true,(147779/1000000)⟩, ⟨areaIndex (0,2,9),true,(26547/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 45,[619, 581, 615, 36, 2, 4, 555],⟨areaIndex (1,7,9),true,(42429/250000)⟩⟩, .regular ⟨.polynomial 48,[32, 618, 4],⟨areaIndex (1,2,3),true,(427567/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[617, 51, 9],⟨areaIndex (1,4,7),true,(6287/15625)⟩⟩, .regular ⟨.polynomial 51,[8, 52, 9],⟨areaIndex (1,5,7),true,(421377/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[7, 4, 47],⟨areaIndex (2,3,6),true,(411863/1000000)⟩⟩, .regular ⟨.polynomial 53,[612, 607, 13],⟨areaIndex (2,4,8),true,(175239/500000)⟩⟩,
   .regular ⟨.polynomial 54,[613, 607, 10],⟨areaIndex (2,4,9),true,(18239/62500)⟩⟩, .regular ⟨.polynomial 56,[7, 609, 52],⟨areaIndex (2,6,8),true,(332607/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[605, 600, 16],⟨areaIndex (3,4,7),true,(175239/500000)⟩⟩, .regular ⟨.polynomial 84,[605, 23, 19],⟨areaIndex (3,5,9),true,(347383/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 14, 591],⟨areaIndex (4,6,9),true,(1867/5000)⟩⟩, .regular ⟨.polynomial 61,[17, 594, 592],⟨areaIndex (5,6,9),true,(45081/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(45081/125000)⟩, ⟨areaIndex (4,6,9),true,(1867/5000)⟩, ⟨areaIndex (3,5,9),true,(347383/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(175239/500000)⟩, ⟨areaIndex (2,6,8),true,(332607/1000000)⟩, ⟨areaIndex (2,4,9),true,(18239/62500)⟩,
   ⟨areaIndex (2,4,8),true,(175239/500000)⟩, ⟨areaIndex (2,3,6),true,(411863/1000000)⟩, ⟨areaIndex (1,5,7),true,(421377/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(6287/15625)⟩, ⟨areaIndex (1,2,3),true,(427567/1000000)⟩, ⟨areaIndex (1,7,9),true,(42429/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 86,[10],⟨areaIndex (1,2,5),true,(427567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[590, 33, 14, 643, 51, 630, 10],⟨areaIndex (1,6,7),true,(134801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[590, 33, 56, 644, 658, 12, 1],⟨areaIndex (1,2,6),true,(188257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[52, 21, 61, 57, 31, 42, 14],⟨areaIndex (1,6,9),true,(112143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[586, 19, 633, 47, 656, 25, 646],⟨areaIndex (0,6,7),true,(104471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[587, 20, 634, 48, 629, 9, 611],⟨areaIndex (6,7,8),true,(31277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[125, 620, 52, 49, 634, 31, 606],⟨areaIndex (4,5,7),true,(26781/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[583, 59, 631, 634, 636, 10, 611],⟨areaIndex (3,6,7),true,(133029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[583, 9, 4, 635, 661, 649, 49],⟨areaIndex (0,5,6),true,(156599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[584, 10, 5, 636, 591, 582, 629],⟨areaIndex (2,3,6),false,(340787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[584, 10, 6, 27, 44, 610, 607],⟨areaIndex (4,6,8),true,(211417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[584, 620, 17, 38, 627, 42, 613],⟨areaIndex (5,6,8),true,(226311/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(226311/1000000)⟩, ⟨areaIndex (4,6,8),true,(211417/1000000)⟩, ⟨areaIndex (2,3,6),false,(340787/500000)⟩,
   ⟨areaIndex (0,5,6),true,(156599/1000000)⟩, ⟨areaIndex (3,6,7),true,(133029/1000000)⟩, ⟨areaIndex (4,5,7),true,(26781/250000)⟩,
   ⟨areaIndex (6,7,8),true,(31277/250000)⟩, ⟨areaIndex (0,6,7),true,(104471/1000000)⟩, ⟨areaIndex (1,6,9),true,(112143/500000)⟩,
   ⟨areaIndex (1,2,6),true,(188257/1000000)⟩, ⟨areaIndex (1,6,7),true,(134801/1000000)⟩, ⟨areaIndex (1,2,5),true,(427567/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[2, 4, 24, 27, 668, 667, 664],⟨areaIndex (0,1,7),true,(107149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[581, 7, 627, 25, 633, 42, 39],⟨areaIndex (3,7,9),true,(145383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[581, 3, 620, 623, 645, 28],⟨areaIndex (1,3,8),true,(71559/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[582, 4, 621, 624, 637, 22],⟨areaIndex (2,3,8),true,(171751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[54, 4, 622, 624, 645, 24, 14],⟨areaIndex (1,7,8),true,(73951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[55, 5, 623, 625, 19, 46],⟨areaIndex (3,8,9),true,(53303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[583, 611, 34, 37, 665, 39, 41],⟨areaIndex (0,2,7),true,(195003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[584, 612, 35, 38, 54, 16, 651],⟨areaIndex (1,2,7),true,(42561/250000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 613],⟨areaIndex (0,4,9),true,(704321/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 614],⟨areaIndex (0,5,9),true,(704321/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[20, 615],⟨areaIndex (1,4,9),true,(734651/1000000)⟩⟩, .regular ⟨.polynomial 66,[21, 616],⟨areaIndex (1,5,9),true,(734651/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(734651/1000000)⟩, ⟨areaIndex (1,4,9),true,(734651/1000000)⟩, ⟨areaIndex (0,5,9),true,(704321/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704321/1000000)⟩, ⟨areaIndex (1,2,7),true,(42561/250000)⟩, ⟨areaIndex (0,2,7),true,(195003/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(53303/500000)⟩, ⟨areaIndex (1,7,8),true,(73951/500000)⟩, ⟨areaIndex (2,3,8),true,(171751/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(71559/500000)⟩, ⟨areaIndex (3,7,9),true,(145383/1000000)⟩, ⟨areaIndex (0,1,7),true,(107149/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 68,[612, 666, 15],⟨areaIndex (3,5,6),false,(627047/1000000)⟩⟩, .regular ⟨.polynomial 92,[652, 649, 14],⟨areaIndex (1,4,8),true,(397417/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[635, 632, 15],⟨areaIndex (3,4,6),true,(397417/1000000)⟩⟩, .regular ⟨.polynomial 74,[635, 633, 15],⟨areaIndex (3,5,6),true,(412311/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[636, 10, 50],⟨areaIndex (3,5,9),true,(69477/200000)⟩⟩, .regular ⟨.polynomial 75,[21, 15, 622],⟨areaIndex (3,6,9),true,(92853/250000)⟩⟩,
   .regular ⟨.polynomial 89,[686, 7, 684, 662, 611],⟨areaIndex (0,1,9),true,(12603/125000)⟩⟩, .regular ⟨.polynomial 77,[639, 1, 2, 637, 6],⟨areaIndex (3,8,9),true,(106607/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[660, 629, 9, 632, 608],⟨areaIndex (4,5,9),true,(26141/200000)⟩⟩, .regular ⟨.polynomial 13,[2, 38, 12, 665, 608],⟨areaIndex (0,2,9),true,(106189/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[653, 19, 648, 665, 40, 663, 616],⟨areaIndex (4,7,8),true,(164479/1000000)⟩⟩, .regular ⟨.polynomial 26,[628, 666, 51, 49, 36, 664, 613],⟨areaIndex (4,6,7),true,(174581/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(174581/1000000)⟩, ⟨areaIndex (4,7,8),true,(164479/1000000)⟩, ⟨areaIndex (0,2,9),true,(106189/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(26141/200000)⟩, ⟨areaIndex (3,8,9),true,(106607/1000000)⟩, ⟨areaIndex (0,1,9),true,(12603/125000)⟩,
   ⟨areaIndex (3,6,9),true,(92853/250000)⟩, ⟨areaIndex (3,5,9),true,(69477/200000)⟩, ⟨areaIndex (3,5,6),true,(412311/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(397417/1000000)⟩, ⟨areaIndex (1,4,8),true,(397417/1000000)⟩, ⟨areaIndex (3,5,6),false,(627047/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 27,[629, 666, 631, 50, 36, 665, 614],⟨areaIndex (5,6,7),true,(174651/1000000)⟩⟩, .regular ⟨.polynomial 91,[678, 33, 4, 689, 15, 664, 623],⟨areaIndex (1,5,6),true,(111939/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[31, 658, 633, 660, 5, 53, 539],⟨areaIndex (4,7,9),true,(4233/40000)⟩⟩, .regular ⟨.polynomial 37,[683, 653, 648, 20, 595, 658, 626],⟨areaIndex (2,3,7),true,(10271/62500)⟩⟩,
   .regular ⟨.polynomial 40,[695, 40, 682, 16, 692, 11, 623],⟨areaIndex (1,3,6),true,(93849/500000)⟩⟩, .regular ⟨.polynomial 41,[695, 41, 668, 19, 693, 8, 615],⟨areaIndex (0,4,6),true,(2501/20000)⟩⟩,
   .regular ⟨.polynomial 43,[689, 635, 47, 37, 8, 6, 628],⟨areaIndex (2,6,7),true,(57251/500000)⟩⟩, .regular ⟨.polynomial 45,[674, 636, 670, 29, 2, 4, 610],⟨areaIndex (1,7,9),true,(84859/500000)⟩⟩,
   .regular ⟨.polynomial 83,[671, 42, 8],⟨areaIndex (1,4,7),true,(201191/500000)⟩⟩, .regular ⟨.polynomial 93,[5, 2, 37],⟨areaIndex (2,3,6),true,(411867/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[665, 660, 11],⟨areaIndex (2,4,8),true,(350479/1000000)⟩⟩, .regular ⟨.polynomial 54,[666, 660, 8],⟨areaIndex (2,4,9),true,(11673/40000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(11673/40000)⟩, ⟨areaIndex (2,4,8),true,(350479/1000000)⟩, ⟨areaIndex (2,3,6),true,(411867/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(201191/500000)⟩, ⟨areaIndex (1,7,9),true,(84859/500000)⟩, ⟨areaIndex (2,6,7),true,(57251/500000)⟩,
   ⟨areaIndex (0,4,6),true,(2501/20000)⟩, ⟨areaIndex (1,3,6),true,(93849/500000)⟩, ⟨areaIndex (2,3,7),true,(10271/62500)⟩,
   ⟨areaIndex (4,7,9),true,(4233/40000)⟩, ⟨areaIndex (1,5,6),true,(111939/1000000)⟩, ⟨areaIndex (5,6,7),true,(174651/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[5, 662, 42],⟨areaIndex (2,6,8),true,(33261/100000)⟩⟩, .regular ⟨.polynomial 60,[13, 10, 642],⟨areaIndex (4,6,9),true,(186703/500000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 645, 643],⟨areaIndex (5,6,9),true,(360651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[640, 24, 9, 693, 38, 680, 6],⟨areaIndex (1,6,7),true,(33701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[101, 15, 47, 43, 21, 28, 8],⟨areaIndex (1,6,9),true,(56073/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[635, 13, 682, 33, 677, 4, 659],⟨areaIndex (6,7,8),true,(125109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[173, 668, 37, 34, 682, 79, 654],⟨areaIndex (4,5,7),true,(857/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[629, 4, 2, 17, 29, 655, 652],⟨areaIndex (4,6,8),true,(211439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[629, 665, 9, 40, 672, 28, 658],⟨areaIndex (5,6,8),true,(14147/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[625, 3, 671, 14, 677, 27, 25],⟨areaIndex (3,7,9),true,(29077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[625, 2, 664, 667, 680, 12],⟨areaIndex (2,3,8),true,(21469/125000)⟩⟩, .regular ⟨.polynomial 65,[7, 652],⟨areaIndex (1,4,9),true,(367327/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(367327/500000)⟩, ⟨areaIndex (2,3,8),true,(21469/125000)⟩, ⟨areaIndex (3,7,9),true,(29077/200000)⟩,
   ⟨areaIndex (5,6,8),true,(14147/62500)⟩, ⟨areaIndex (4,6,8),true,(211439/1000000)⟩, ⟨areaIndex (4,5,7),true,(857/8000)⟩,
   ⟨areaIndex (6,7,8),true,(125109/1000000)⟩, ⟨areaIndex (1,6,9),true,(56073/250000)⟩, ⟨areaIndex (1,6,7),true,(33701/250000)⟩,
   ⟨areaIndex (5,6,9),true,(360651/1000000)⟩, ⟨areaIndex (4,6,9),true,(186703/500000)⟩, ⟨areaIndex (2,6,8),true,(33261/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 73,[669, 666, 4],⟨areaIndex (3,4,6),true,(397439/1000000)⟩⟩, .regular ⟨.polynomial 74,[669, 667, 4],⟨areaIndex (3,5,6),true,(6443/15625)⟩⟩,
   .regular ⟨.polynomial 94,[8, 655, 653],⟨areaIndex (6,8,9),true,(311109/1000000)⟩⟩, .regular ⟨.polynomial 90,[691, 660, 3, 663, 639],⟨areaIndex (4,5,9),true,(65353/500000)⟩⟩,
   .regular ⟨.polynomial 26,[657, 695, 25, 23, 14, 693, 642],⟨areaIndex (4,6,7),true,(174583/1000000)⟩⟩, .regular ⟨.polynomial 27,[658, 695, 660, 24, 14, 694, 643],⟨areaIndex (5,6,7),true,(174653/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[707, 13, 2, 718, 44, 693, 652],⟨areaIndex (1,5,6),true,(5597/50000)⟩⟩, .regular ⟨.polynomial 33,[12, 687, 662, 689, 3, 27, 568],⟨areaIndex (4,7,9),true,(52913/500000)⟩⟩,
   .regular ⟨.polynomial 41,[722, 17, 695, 46, 720, 4, 642],⟨areaIndex (0,4,6),true,(125051/1000000)⟩⟩, .regular ⟨.polynomial 43,[716, 662, 21, 64, 35, 4, 655],⟨areaIndex (2,6,7),true,(114503/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[714, 663, 1, 12, 712, 2, 637],⟨areaIndex (0,7,9),true,(77291/500000)⟩⟩, .regular ⟨.polynomial 95,[62, 66, 5],⟨areaIndex (0,5,7),true,(435723/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(435723/1000000)⟩, ⟨areaIndex (0,7,9),true,(77291/500000)⟩, ⟨areaIndex (2,6,7),true,(114503/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(125051/1000000)⟩, ⟨areaIndex (4,7,9),true,(52913/500000)⟩, ⟨areaIndex (1,5,6),true,(5597/50000)⟩,
   ⟨areaIndex (5,6,7),true,(174653/1000000)⟩, ⟨areaIndex (4,6,7),true,(174583/1000000)⟩, ⟨areaIndex (4,5,9),true,(65353/500000)⟩,
   ⟨areaIndex (6,8,9),true,(311109/1000000)⟩, ⟨areaIndex (3,5,6),true,(6443/15625)⟩, ⟨areaIndex (3,4,6),true,(397439/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 83,[699, 20, 7],⟨areaIndex (1,4,7),true,(402387/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 21, 7],⟨areaIndex (1,5,7),true,(421397/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 688, 20],⟨areaIndex (2,6,8),true,(83153/250000)⟩⟩, .regular ⟨.polynomial 61,[9, 670, 668],⟨areaIndex (5,6,9),true,(360653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[665, 15, 7, 718, 63, 705, 3],⟨areaIndex (1,6,7),true,(26961/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[650, 686, 30, 18, 693, 15, 679],⟨areaIndex (5,6,8),true,(226369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[53, 0, 684, 686, 707, 4, 1],⟨areaIndex (1,7,8),true,(73953/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(73953/500000)⟩, ⟨areaIndex (5,6,8),true,(226369/1000000)⟩, ⟨areaIndex (1,6,7),true,(26961/200000)⟩,
   ⟨areaIndex (5,6,9),true,(360653/1000000)⟩, ⟨areaIndex (2,6,8),true,(83153/250000)⟩, ⟨areaIndex (1,5,7),true,(421397/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(402387/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(435723/1000000)⟩, ⟨areaIndex (0,5,9),true,(704321/1000000)⟩, ⟨areaIndex (0,7,9),true,(77291/500000)⟩,
   ⟨areaIndex (1,2,4),false,(775493/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(402387/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(367327/500000)⟩, ⟨areaIndex (1,7,8),true,(73953/500000)⟩, ⟨areaIndex (2,4,8),true,(350479/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(83153/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(397439/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(360653/1000000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (6,8,9),true,(311109/1000000)⟩]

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hsub : exported.all (state53.contains) = true := by decide +kernel
  intro e he
  exact hb54 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlpmStage0
