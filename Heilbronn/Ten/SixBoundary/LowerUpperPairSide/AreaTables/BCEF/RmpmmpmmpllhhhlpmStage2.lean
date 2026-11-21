module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHLpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((23981/200000),(937353/4000000)), ((105987/1000000),(266491/1000000)), ((1382651/2000000),(881577/1000000)), ((131659/200000),(907/1000)), ((105987/1000000),(266491/1000000)), ((16483/20000),(199473/200000)), ((198987/1000000),(461137/1000000)), ((320037/1000000),(126247/250000)), ((101721/200000),(374941/500000)), ((73383/250000),(261471/500000)), ((352143/500000),(164869/200000)), ((2581/4000),(416869/500000)), ((17001/20000),(1)), ((23981/200000),(680741/2000000))]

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
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (3,6,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(1093189270857/2000000000000)⟩, ⟨areaIndex (4,6,9),false,(558168913047/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,6),false,(599246761519/1000000000000)⟩, ⟨areaIndex (2,5,6),false,(398654117001/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(621038450313/1000000000000)⟩,
   ⟨areaIndex (2,3,8),false,(129768346087/500000000000)⟩, ⟨areaIndex (2,3,6),false,(169727830981/250000000000)⟩, ⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩,
   ⟨areaIndex (1,5,9),false,(1855464247857/2000000000000)⟩, ⟨areaIndex (1,4,9),false,(894013/1000000)⟩, ⟨areaIndex (1,4,7),false,(128779/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140734632447/200000000000)⟩, ⟨areaIndex (1,3,5),false,(197557496949/200000000000)⟩, ⟨areaIndex (1,3,4),false,(894013/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(32331942771/50000000000)⟩, ⟨areaIndex (1,2,4),false,(77559/100000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(43873/50000)⟩, ⟨areaIndex (0,5,7),false,(16449786493/25000000000)⟩, ⟨areaIndex (0,4,9),false,(176019/200000)⟩,
   ⟨areaIndex (0,3,5),false,(43873/50000)⟩, ⟨areaIndex (0,3,4),false,(82303265907/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,9),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(3691577751/25000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(635849/2000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(78402744207/200000000000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(87559/200000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105987/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(155990227039/200000000000)⟩, ⟨areaIndex (1,3,4),true,(733509/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(62351260227/500000000000)⟩, ⟨areaIndex (1,2,4),true,(849669/2000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(830792316321/2000000000000)⟩,
   ⟨areaIndex (0,5,6),true,(469459482789/4000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(1518040849933/4000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(256172407131/1600000000000)⟩,
   ⟨areaIndex (0,2,4),true,(4433266402019/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(98421547189/200000000000)⟩, ⟨areaIndex (0,1,9),true,(407700981/4000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105987/1000000)⟩, ⟨areaIndex (0,1,3),true,(17696734093/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (1093189270857/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (558168913047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (599246761519/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,6) true false
      [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5])] (398654117001/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (621038450313/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (129768346087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (169727830981/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1679153039/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1855464247857/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894013/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (128779/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140734632447/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197557496949/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894013/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (32331942771/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (77559/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (43873/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (16449786493/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (176019/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (43873/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82303265907/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,6,8) true true
      [((-1),[6, 11]), ((1),[6]), ((1),[4, 11]), ((1),[7, 10]), ((-1),[4, 7]), ((-1),[10])] (3691577751/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (635849/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (78402744207/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (87559/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (155990227039/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (733509/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (62351260227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (849669/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (830792316321/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (469459482789/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (1518040849933/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (256172407131/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4433266402019/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (98421547189/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (407700981/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17696734093/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,6) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,5,6,7,9⟩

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

def relation9 : Relation := .plucker ⟨3,2,4,6,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,5,6,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 1 4 5 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 6 1 2 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 3 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 4 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 4 6 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 3 5 6 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 4 0 3 5 6

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 4 0 3 6 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 7 0 3 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 6 0 1 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 0 1 3 6

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 6 7 0 1 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 6 7 0 2 4 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 0 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 0 3 4 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 1 3 4 6

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,5,6,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,6,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,4,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,6,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (4,6,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (5,6,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,3,5) 6

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,6,8) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (3,6,9) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (6,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,5,6,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 3 4 5 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 9 0 1 4 6

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,5,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((-1),[(6,8,9),(5,6,9)]), ((1023/1000),[(6,8,9)]), ((-1023/1000),[(5,8,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 4) (d := 5) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (3,5,9) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨6,0,1,3,4⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,4,6,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (1,2,4) 6

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 7 0 3 4 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,5,6,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def terms72 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation73 : Relation := .six 1 3 2 5 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,3,4,6)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,5,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 6 0 4 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 76, 40],⟨areaIndex (0,4,8),false,(637033/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 63, 53],⟨areaIndex (1,2,3),true,(155351/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 39, 33],⟨areaIndex (3,4,6),true,(333663/1000000)⟩⟩, .regular ⟨.polynomial 3,[75, 71, 73, 72, 22],⟨areaIndex (0,6,9),true,(114677/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 48, 55, 53, 9],⟨areaIndex (2,3,7),true,(29463/250000)⟩⟩, .regular ⟨.polynomial 5,[93, 2, 82, 69, 27],⟨areaIndex (1,3,6),true,(154627/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[94, 47, 85, 68, 20],⟨areaIndex (0,3,7),true,(6371/50000)⟩⟩, .regular ⟨.polynomial 7,[86, 44, 84, 47, 10],⟨areaIndex (0,3,8),true,(61069/500000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 45, 2, 48, 11],⟨areaIndex (1,3,8),true,(68917/500000)⟩⟩, .regular ⟨.polynomial 9,[64, 46, 62, 49, 15],⟨areaIndex (3,4,6),true,(69731/200000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 45, 5, 50, 16],⟨areaIndex (3,4,7),true,(290911/1000000)⟩⟩, .regular ⟨.polynomial 11,[65, 48, 64, 50, 17],⟨areaIndex (3,5,6),true,(69731/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(69731/200000)⟩, ⟨areaIndex (3,4,7),true,(290911/1000000)⟩, ⟨areaIndex (3,4,6),true,(69731/200000)⟩,
   ⟨areaIndex (1,3,8),true,(68917/500000)⟩, ⟨areaIndex (0,3,8),true,(61069/500000)⟩, ⟨areaIndex (0,3,7),true,(6371/50000)⟩,
   ⟨areaIndex (1,3,6),true,(154627/1000000)⟩, ⟨areaIndex (2,3,7),true,(29463/250000)⟩, ⟨areaIndex (0,6,9),true,(114677/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(333663/1000000)⟩, ⟨areaIndex (1,2,3),true,(155351/500000)⟩, ⟨areaIndex (0,4,8),false,(637033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[99, 2, 91, 72, 26],⟨areaIndex (0,4,6),true,(113527/1000000)⟩⟩, .regular ⟨.polynomial 13,[94, 55, 88, 68, 35],⟨areaIndex (2,4,5),true,(141037/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 51, 59, 54, 20],⟨areaIndex (4,6,8),true,(49987/250000)⟩⟩, .regular ⟨.polynomial 15,[61, 52, 60, 54, 21],⟨areaIndex (5,6,8),true,(60111/250000)⟩⟩,
   .regular ⟨.polynomial 16,[99, 63, 89, 81, 26],⟨areaIndex (0,2,9),true,(52001/500000)⟩⟩, .regular ⟨.polynomial 17,[87, 41, 13, 43, 17],⟨areaIndex (0,7,9),true,(137591/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 42, 54, 44, 18],⟨areaIndex (3,7,9),true,(101563/1000000)⟩⟩, .regular ⟨.polynomial 19,[80, 96, 52, 107, 79, 97, 41],⟨areaIndex (1,5,6),true,(13799/125000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 7, 75, 105, 87, 97, 34],⟨areaIndex (0,2,6),true,(155841/1000000)⟩⟩, .regular ⟨.polynomial 21,[85, 3, 10, 104, 83, 94, 32],⟨areaIndex (0,3,9),true,(151513/500000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 13, 66, 86, 70, 84, 39],⟨areaIndex (4,7,8),true,(19269/125000)⟩⟩, .regular ⟨.polynomial 23,[47, 87, 52, 17, 53, 85, 35],⟨areaIndex (4,6,7),true,(38563/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(38563/250000)⟩, ⟨areaIndex (4,7,8),true,(19269/125000)⟩, ⟨areaIndex (0,3,9),true,(151513/500000)⟩,
   ⟨areaIndex (0,2,6),true,(155841/1000000)⟩, ⟨areaIndex (1,5,6),true,(13799/125000)⟩, ⟨areaIndex (3,7,9),true,(101563/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(137591/1000000)⟩, ⟨areaIndex (0,2,9),true,(52001/500000)⟩, ⟨areaIndex (5,6,8),true,(60111/250000)⟩,
   ⟨areaIndex (4,6,8),true,(49987/250000)⟩, ⟨areaIndex (2,4,5),true,(141037/1000000)⟩, ⟨areaIndex (0,4,6),true,(113527/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48, 87, 50, 18, 51, 86, 36],⟨areaIndex (5,6,7),true,(16039/100000)⟩⟩, .regular ⟨.polynomial 25,[103, 85, 13, 112, 102, 86, 39],⟨areaIndex (0,5,6),true,(15569/125000)⟩⟩,
   .regular ⟨.polynomial 26,[103, 84, 62, 113, 4, 86, 40],⟨areaIndex (0,6,9),true,(136791/1000000)⟩⟩, .regular ⟨.polynomial 27,[106, 71, 67, 107, 19, 76, 26],⟨areaIndex (2,3,7),true,(142521/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[116, 61, 106, 88, 114, 18, 41],⟨areaIndex (0,4,6),true,(114827/1000000)⟩⟩, .regular ⟨.polynomial 29,[117, 56, 106, 86, 114, 67, 47],⟨areaIndex (1,3,6),true,(511/3125)⟩⟩,
   .regular ⟨.polynomial 30,[117, 54, 88, 99, 113, 6, 50],⟨areaIndex (1,6,7),true,(102399/1000000)⟩⟩, .regular ⟨.polynomial 31,[112, 55, 78, 100, 14, 7, 51],⟨areaIndex (2,6,7),true,(26567/250000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 58, 74, 14, 107, 13, 53],⟨areaIndex (4,7,9),true,(49451/500000)⟩⟩, .regular ⟨.polynomial 33,[112, 57, 4, 14, 110, 0, 36],⟨areaIndex (0,7,9),true,(28503/200000)⟩⟩,
   .regular ⟨.polynomial 34,[98, 58, 94, 15, 4, 1, 37],⟨areaIndex (1,7,9),true,(78293/500000)⟩⟩, .regular ⟨.polynomial 35,[57, 27, 75],⟨areaIndex (0,4,8),false,(121579/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(121579/200000)⟩, ⟨areaIndex (1,7,9),true,(78293/500000)⟩, ⟨areaIndex (0,7,9),true,(28503/200000)⟩,
   ⟨areaIndex (4,7,9),true,(49451/500000)⟩, ⟨areaIndex (2,6,7),true,(26567/250000)⟩, ⟨areaIndex (1,6,7),true,(102399/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(511/3125)⟩, ⟨areaIndex (0,4,6),true,(114827/1000000)⟩, ⟨areaIndex (2,3,7),true,(142521/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(136791/1000000)⟩, ⟨areaIndex (0,5,6),true,(15569/125000)⟩, ⟨areaIndex (5,6,7),true,(16039/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[7, 105, 12],⟨areaIndex (0,4,7),true,(362079/1000000)⟩⟩, .regular ⟨.polynomial 37,[103, 99, 9],⟨areaIndex (1,2,3),true,(360223/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[100, 3, 19],⟨areaIndex (1,3,9),true,(351149/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 8, 14],⟨areaIndex (1,5,7),true,(373181/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[89, 84, 17],⟨areaIndex (2,4,8),true,(42519/125000)⟩⟩, .regular ⟨.polynomial 41,[90, 84, 8],⟨areaIndex (2,4,9),true,(142451/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 86, 67],⟨areaIndex (2,6,8),true,(73067/250000)⟩⟩, .regular ⟨.polynomial 43,[83, 80, 28],⟨areaIndex (3,4,6),true,(96487/250000)⟩⟩,
   .regular ⟨.polynomial 44,[84, 79, 21],⟨areaIndex (3,4,7),true,(42519/125000)⟩⟩, .regular ⟨.polynomial 45,[84, 82, 29],⟨areaIndex (3,5,6),true,(106611/250000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 13, 70],⟨areaIndex (4,6,9),true,(173077/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 73, 71],⟨areaIndex (5,6,9),true,(34639/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(34639/100000)⟩, ⟨areaIndex (4,6,9),true,(173077/500000)⟩, ⟨areaIndex (3,5,6),true,(106611/250000)⟩,
   ⟨areaIndex (3,4,7),true,(42519/125000)⟩, ⟨areaIndex (3,4,6),true,(96487/250000)⟩, ⟨areaIndex (2,6,8),true,(73067/250000)⟩,
   ⟨areaIndex (2,4,9),true,(142451/500000)⟩, ⟨areaIndex (2,4,8),true,(42519/125000)⟩, ⟨areaIndex (1,5,7),true,(373181/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(351149/1000000)⟩, ⟨areaIndex (1,2,3),true,(360223/1000000)⟩, ⟨areaIndex (0,4,7),true,(362079/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[70, 4, 19, 125, 137, 10, 115],⟨areaIndex (1,2,6),true,(83889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,9, false⟩,[71, 5, 20, 126, 132, 10, 107],⟨areaIndex (1,6,9),true,(101799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[72, 6, 21, 127, 71, 92],⟨areaIndex (3,5,6),false,(645381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[73, 91, 125, 43, 138, 65],⟨areaIndex (1,4,8),false,(129669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[74, 92, 126, 44, 134, 107],⟨areaIndex (2,3,8),true,(39649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,5, false⟩,[74, 7, 27, 130, 74],⟨areaIndex (0,5,6),false,(5594/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,3, false⟩,[75, 8, 28, 131, 142, 117],⟨areaIndex (1,3,6),true,(168671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[76, 9, 29, 132, 139, 117, 15],⟨areaIndex (1,6,7),true,(24539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[77, 95, 127, 48, 140, 118, 16],⟨areaIndex (1,7,8),true,(131999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[78, 96, 128, 49, 138, 65, 43],⟨areaIndex (2,4,8),false,(277681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 25, 24, 21, 147, 125, 123],⟨areaIndex (1,2,7),true,(73367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[77, 11, 32, 33, 133, 91, 87],⟨areaIndex (4,6,8),true,(25763/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(25763/125000)⟩, ⟨areaIndex (1,2,7),true,(73367/500000)⟩, ⟨areaIndex (2,4,8),false,(277681/500000)⟩,
   ⟨areaIndex (1,7,8),true,(131999/1000000)⟩, ⟨areaIndex (1,6,7),true,(24539/200000)⟩, ⟨areaIndex (1,3,6),true,(168671/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(5594/15625)⟩, ⟨areaIndex (2,3,8),true,(39649/250000)⟩, ⟨areaIndex (1,4,8),false,(129669/200000)⟩,
   ⟨areaIndex (3,5,6),false,(645381/1000000)⟩, ⟨areaIndex (1,6,9),true,(101799/500000)⟩, ⟨areaIndex (1,2,6),true,(83889/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[77, 32, 122, 1, 145, 39, 137],⟨areaIndex (0,6,7),true,(101421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[78, 33, 123, 2, 117, 18, 98],⟨areaIndex (6,7,8),true,(119703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[77, 106, 5, 3, 23, 112, 96],⟨areaIndex (3,7,9),true,(130127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[77, 19, 123, 8, 149, 141, 138],⟨areaIndex (0,5,6),true,(155519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[12, 4, 120, 124, 126, 19, 99],⟨areaIndex (3,6,7),true,(32113/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[75, 18, 15, 125, 77, 67],⟨areaIndex (3,6,9),false,(628271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[75, 18, 16, 46, 125, 98, 94],⟨areaIndex (4,6,8),true,(221737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 44, 111, 116, 122, 14],⟨areaIndex (2,3,7),true,(71387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[17, 52, 105, 107, 75, 72],⟨areaIndex (2,6,8),false,(108139/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[3, 93, 6, 4, 157, 154, 152],⟨areaIndex (0,1,7),true,(53627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[71, 94, 37, 46, 151, 49, 53],⟨areaIndex (0,2,7),true,(18819/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[72, 95, 38, 47, 138, 22, 136],⟨areaIndex (1,2,7),true,(80769/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(80769/500000)⟩, ⟨areaIndex (0,2,7),true,(18819/100000)⟩, ⟨areaIndex (0,1,7),true,(53627/500000)⟩,
   ⟨areaIndex (2,6,8),false,(108139/200000)⟩, ⟨areaIndex (2,3,7),true,(71387/500000)⟩, ⟨areaIndex (4,6,8),true,(221737/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(628271/1000000)⟩, ⟨areaIndex (3,6,7),true,(32113/250000)⟩, ⟨areaIndex (0,5,6),true,(155519/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130127/1000000)⟩, ⟨areaIndex (6,7,8),true,(119703/1000000)⟩, ⟨areaIndex (0,6,7),true,(101421/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,0,5, false⟩,[72, 96, 98, 47, 18, 90],⟨areaIndex (0,5,7),false,(127957/200000)⟩⟩, .regular ⟨.polynomial 48,[12, 97],⟨areaIndex (0,4,9),true,(701271/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 98],⟨areaIndex (0,5,9),true,(701271/1000000)⟩⟩, .regular ⟨.polynomial 50,[19, 99],⟨areaIndex (1,5,9),true,(144509/200000)⟩⟩,
   .regular ⟨.polynomial 51,[97, 153, 12],⟨areaIndex (3,5,6),false,(628941/1000000)⟩⟩, .regular ⟨.polynomial 52,[70, 43, 14],⟨areaIndex (0,3,9),true,(200031/500000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 140, 10],⟨areaIndex (1,2,3),true,(6208/15625)⟩⟩, .regular ⟨.polynomial 53,[47, 123, 17],⟨areaIndex (2,6,8),true,(318971/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[120, 117, 13],⟨areaIndex (3,4,6),true,(407737/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 18, 105],⟨areaIndex (3,6,9),true,(351579/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 106, 105],⟨areaIndex (6,8,9),true,(305703/1000000)⟩⟩, .regular ⟨.polynomial 3,[19, 49, 8, 22, 10],⟨areaIndex (0,6,9),true,(14581/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(14581/100000)⟩, ⟨areaIndex (6,8,9),true,(305703/1000000)⟩, ⟨areaIndex (3,6,9),true,(351579/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(407737/1000000)⟩, ⟨areaIndex (2,6,8),true,(318971/1000000)⟩, ⟨areaIndex (1,2,3),true,(6208/15625)⟩,
   ⟨areaIndex (0,3,9),true,(200031/500000)⟩, ⟨areaIndex (3,5,6),false,(628941/1000000)⟩, ⟨areaIndex (1,5,9),true,(144509/200000)⟩,
   ⟨areaIndex (0,5,9),true,(701271/1000000)⟩, ⟨areaIndex (0,4,9),true,(701271/1000000)⟩, ⟨areaIndex (0,5,7),false,(127957/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[172, 3, 161, 148, 106],⟨areaIndex (1,3,6),true,(34111/200000)⟩⟩, .regular ⟨.polynomial 6,[173, 40, 164, 147, 99],⟨areaIndex (0,3,7),true,(5581/40000)⟩⟩,
   .regular ⟨.polynomial 56,[149, 123, 1, 125, 9],⟨areaIndex (1,3,8),true,(140549/1000000)⟩⟩, .regular ⟨.polynomial 57,[126, 5, 125, 124, 10],⟨areaIndex (3,8,9),true,(98997/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[175, 7, 167, 148, 102],⟨areaIndex (0,4,6),true,(120531/1000000)⟩⟩, .regular ⟨.polynomial 58,[164, 117, 15, 121, 53],⟨areaIndex (4,5,9),true,(121513/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 127, 10, 130, 96],⟨areaIndex (4,6,8),true,(29523/125000)⟩⟩, .regular ⟨.polynomial 15,[137, 128, 11, 130, 97],⟨areaIndex (5,6,8),true,(254767/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[175, 50, 18, 157, 102],⟨areaIndex (0,2,9),true,(105431/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 117, 9, 119, 93],⟨areaIndex (0,7,9),true,(72063/500000)⟩⟩,
   .regular ⟨.polynomial 59,[126, 16, 122, 172, 4, 86, 116],⟨areaIndex (5,8,9),true,(141657/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 6, 150, 180, 162, 172, 109],⟨areaIndex (0,2,6),true,(5311/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(5311/31250)⟩, ⟨areaIndex (5,8,9),true,(141657/1000000)⟩, ⟨areaIndex (0,7,9),true,(72063/500000)⟩,
   ⟨areaIndex (0,2,9),true,(105431/1000000)⟩, ⟨areaIndex (5,6,8),true,(254767/1000000)⟩, ⟨areaIndex (4,6,8),true,(29523/125000)⟩,
   ⟨areaIndex (4,5,9),true,(121513/1000000)⟩, ⟨areaIndex (0,4,6),true,(120531/1000000)⟩, ⟨areaIndex (3,8,9),true,(98997/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(140549/1000000)⟩, ⟨areaIndex (0,3,7),true,(5581/40000)⟩, ⟨areaIndex (1,3,6),true,(34111/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[145, 9, 140, 160, 55, 158, 113],⟨areaIndex (4,7,8),true,(162711/1000000)⟩⟩, .regular ⟨.polynomial 23,[121, 161, 64, 12, 50, 159, 109],⟨areaIndex (4,6,7),true,(166663/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[122, 161, 124, 13, 50, 160, 110],⟨areaIndex (5,6,7),true,(85701/500000)⟩⟩, .regular ⟨.polynomial 27,[178, 143, 139, 28, 91, 148, 63],⟨areaIndex (2,3,7),true,(153649/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[188, 52, 177, 24, 185, 138, 118],⟨areaIndex (1,3,6),true,(180137/1000000)⟩⟩, .regular ⟨.polynomial 60,[188, 53, 161, 26, 186, 11, 110],⟨areaIndex (0,4,6),true,(30513/250000)⟩⟩,
   .regular ⟨.polynomial 31,[183, 126, 60, 41, 9, 4, 122],⟨areaIndex (2,6,7),true,(22271/200000)⟩⟩, .regular ⟨.polynomial 32,[182, 129, 145, 9, 178, 40, 124],⟨areaIndex (4,7,9),true,(51311/500000)⟩⟩,
   .regular ⟨.polynomial 33,[183, 128, 2, 41, 181, 0, 107],⟨areaIndex (0,7,9),true,(30027/200000)⟩⟩, .regular ⟨.polynomial 34,[169, 129, 165, 42, 4, 1, 108],⟨areaIndex (1,7,9),true,(2061/12500)⟩⟩,
   .regular ⟨.polynomial 37,[34, 168, 6],⟨areaIndex (1,2,3),true,(408187/1000000)⟩⟩, .regular ⟨.polynomial 38,[169, 1, 44],⟨areaIndex (1,3,9),true,(388007/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(388007/1000000)⟩, ⟨areaIndex (1,2,3),true,(408187/1000000)⟩, ⟨areaIndex (1,7,9),true,(2061/12500)⟩,
   ⟨areaIndex (0,7,9),true,(30027/200000)⟩, ⟨areaIndex (4,7,9),true,(51311/500000)⟩, ⟨areaIndex (2,6,7),true,(22271/200000)⟩,
   ⟨areaIndex (0,4,6),true,(30513/250000)⟩, ⟨areaIndex (1,3,6),true,(180137/1000000)⟩, ⟨areaIndex (2,3,7),true,(153649/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(85701/500000)⟩, ⟨areaIndex (4,6,7),true,(166663/1000000)⟩, ⟨areaIndex (4,7,8),true,(162711/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[88, 52, 9],⟨areaIndex (1,5,7),true,(404489/1000000)⟩⟩, .regular ⟨.polynomial 40,[158, 153, 12],⟨areaIndex (2,4,8),true,(348711/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[159, 153, 6],⟨areaIndex (2,4,9),true,(144311/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 155, 49],⟨areaIndex (2,6,8),true,(162029/500000)⟩⟩,
   .regular ⟨.polynomial 43,[152, 149, 21],⟨areaIndex (3,4,6),true,(52773/125000)⟩⟩, .regular ⟨.polynomial 44,[153, 148, 16],⟨areaIndex (3,4,7),true,(348711/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[153, 151, 22],⟨areaIndex (3,5,6),true,(440767/1000000)⟩⟩, .regular ⟨.polynomial 61,[154, 27, 20],⟨areaIndex (3,5,9),true,(166827/500000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 12, 140],⟨areaIndex (4,6,9),true,(72457/200000)⟩⟩, .regular ⟨.polynomial 47,[18, 143, 141],⟨areaIndex (5,6,9),true,(178701/500000)⟩⟩,
   .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 60] ⟨areaIndex (2,4,6),true,(74067/500000)⟩, .support 63 ⟨areaIndex (6,8,9), areaIndex (5,6,9), areaIndex (5,8,9), (1023/1000)⟩ [36, 119] ⟨areaIndex (5,8,9),true,(35591/250000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(35591/250000)⟩, ⟨areaIndex (2,4,6),true,(74067/500000)⟩, ⟨areaIndex (5,6,9),true,(178701/500000)⟩,
   ⟨areaIndex (4,6,9),true,(72457/200000)⟩, ⟨areaIndex (3,5,9),true,(166827/500000)⟩, ⟨areaIndex (3,5,6),true,(440767/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(348711/1000000)⟩, ⟨areaIndex (3,4,6),true,(52773/125000)⟩, ⟨areaIndex (2,6,8),true,(162029/500000)⟩,
   ⟨areaIndex (2,4,9),true,(144311/500000)⟩, ⟨areaIndex (2,4,8),true,(348711/1000000)⟩, ⟨areaIndex (1,5,7),true,(404489/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 64,[13],⟨areaIndex (1,2,5),true,(408187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[142, 6, 57, 198, 210, 14, 0],⟨areaIndex (1,2,6),true,(45567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[143, 7, 58, 199, 52, 184, 13],⟨areaIndex (1,6,7),true,(66587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[144, 8, 59, 200, 206, 15, 47],⟨areaIndex (1,6,9),true,(218407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[141, 24, 186, 52, 209, 28, 201],⟨areaIndex (0,6,7),true,(6457/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[142, 25, 187, 53, 181, 13, 162],⟨areaIndex (6,7,8),true,(123963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[140, 13, 186, 25, 140],⟨areaIndex (1,3,6),false,(378829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[75, 36, 183, 187, 189, 13, 162],⟨areaIndex (3,6,7),true,(129679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[138, 11, 4, 188, 214, 203, 53],⟨areaIndex (0,5,6),true,(6251/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[139, 12, 5, 189, 141, 131],⟨areaIndex (3,6,9),false,(628111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[61, 4, 174, 27, 180, 48, 42],⟨areaIndex (3,7,9),true,(13871/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[54, 39, 168, 170, 139, 117, 12],⟨areaIndex (2,4,8),false,(274263/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(274263/500000)⟩, ⟨areaIndex (3,7,9),true,(13871/100000)⟩, ⟨areaIndex (3,6,9),false,(628111/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(6251/40000)⟩, ⟨areaIndex (3,6,7),true,(129679/1000000)⟩, ⟨areaIndex (1,3,6),false,(378829/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(123963/1000000)⟩, ⟨areaIndex (0,6,7),true,(6457/62500)⟩, ⟨areaIndex (1,6,9),true,(218407/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(66587/500000)⟩, ⟨areaIndex (1,2,6),true,(45567/250000)⟩, ⟨areaIndex (1,2,5),true,(408187/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[55, 40, 169, 171, 139, 136],⟨areaIndex (2,6,8),false,(268541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[56, 41, 170, 172, 17, 51],⟨areaIndex (3,8,9),true,(101323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[4, 158, 3, 6, 222, 219, 217],⟨areaIndex (0,1,7),true,(4291/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[136, 159, 31, 37, 216, 39, 42],⟨areaIndex (0,2,7),true,(96029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[137, 160, 32, 38, 203, 14, 201],⟨areaIndex (1,2,7),true,(164701/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 161],⟨areaIndex (0,4,9),true,(351581/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 162],⟨areaIndex (0,5,9),true,(351581/500000)⟩⟩, .regular ⟨.polynomial 50,[16, 163],⟨areaIndex (1,5,9),true,(22907/31250)⟩⟩,
   .regular ⟨.polynomial 51,[161, 217, 11],⟨areaIndex (3,5,6),false,(125637/200000)⟩⟩, .regular ⟨.polynomial 52,[55, 36, 10],⟨areaIndex (0,3,9),true,(42837/100000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 204, 42],⟨areaIndex (1,2,3),true,(8227/20000)⟩⟩, .regular ⟨.polynomial 53,[40, 187, 17],⟨areaIndex (2,6,8),true,(164159/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(164159/500000)⟩, ⟨areaIndex (1,2,3),true,(8227/20000)⟩, ⟨areaIndex (0,3,9),true,(42837/100000)⟩,
   ⟨areaIndex (3,5,6),false,(125637/200000)⟩, ⟨areaIndex (1,5,9),true,(22907/31250)⟩, ⟨areaIndex (0,5,9),true,(351581/500000)⟩,
   ⟨areaIndex (0,4,9),true,(351581/500000)⟩, ⟨areaIndex (1,2,7),true,(164701/1000000)⟩, ⟨areaIndex (0,2,7),true,(96029/500000)⟩,
   ⟨areaIndex (0,1,7),true,(4291/40000)⟩, ⟨areaIndex (3,8,9),true,(101323/1000000)⟩, ⟨areaIndex (2,6,8),false,(268541/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 65,[183, 10, 24],⟨areaIndex (3,5,9),true,(336687/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 14, 169],⟨areaIndex (3,6,9),true,(361389/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[234, 32, 225, 208, 160],⟨areaIndex (0,3,7),true,(141219/1000000)⟩⟩, .regular ⟨.polynomial 56,[210, 184, 46, 186, 6],⟨areaIndex (1,3,8),true,(17767/125000)⟩⟩,
   .regular ⟨.polynomial 57,[187, 2, 3, 185, 7],⟨areaIndex (3,8,9),true,(103347/1000000)⟩⟩, .regular ⟨.polynomial 58,[224, 177, 11, 181, 113],⟨areaIndex (4,5,9),true,(60901/500000)⟩⟩,
   .regular ⟨.polynomial 66,[235, 37, 227, 210, 23],⟨areaIndex (0,4,6),true,(63237/500000)⟩⟩, .regular ⟨.polynomial 14,[41, 188, 7, 191, 157],⟨areaIndex (4,6,8),true,(1213/5000)⟩⟩,
   .regular ⟨.polynomial 15,[198, 189, 8, 191, 158],⟨areaIndex (5,6,8),true,(258117/1000000)⟩⟩, .regular ⟨.polynomial 16,[236, 42, 15, 218, 163],⟨areaIndex (0,2,9),true,(26513/250000)⟩⟩,
   .regular ⟨.polynomial 59,[186, 12, 182, 232, 4, 146, 176],⟨areaIndex (5,8,9),true,(144899/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 4, 210, 240, 222, 232, 169],⟨areaIndex (0,2,6),true,(174579/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(174579/1000000)⟩, ⟨areaIndex (5,8,9),true,(144899/1000000)⟩, ⟨areaIndex (0,2,9),true,(26513/250000)⟩,
   ⟨areaIndex (5,6,8),true,(258117/1000000)⟩, ⟨areaIndex (4,6,8),true,(1213/5000)⟩, ⟨areaIndex (0,4,6),true,(63237/500000)⟩,
   ⟨areaIndex (4,5,9),true,(60901/500000)⟩, ⟨areaIndex (3,8,9),true,(103347/1000000)⟩, ⟨areaIndex (1,3,8),true,(17767/125000)⟩,
   ⟨areaIndex (0,3,7),true,(141219/1000000)⟩, ⟨areaIndex (3,6,9),true,(361389/1000000)⟩, ⟨areaIndex (3,5,9),true,(336687/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[205, 8, 200, 220, 46, 218, 173],⟨areaIndex (4,7,8),true,(16407/100000)⟩⟩, .regular ⟨.polynomial 23,[181, 221, 53, 56, 40, 219, 169],⟨areaIndex (4,6,7),true,(85547/500000)⟩⟩,
   .regular ⟨.polynomial 24,[182, 221, 184, 57, 40, 220, 170],⟨areaIndex (5,6,7),true,(43531/250000)⟩⟩, .regular ⟨.polynomial 27,[238, 203, 199, 23, 151, 208, 123],⟨areaIndex (2,3,7),true,(482/3125)⟩⟩,
   .regular ⟨.polynomial 29,[248, 42, 237, 20, 245, 15, 178],⟨areaIndex (1,3,6),true,(185457/1000000)⟩⟩, .regular ⟨.polynomial 31,[242, 185, 50, 36, 7, 3, 181],⟨areaIndex (2,6,7),true,(22611/200000)⟩⟩,
   .regular ⟨.polynomial 32,[241, 188, 204, 57, 237, 31, 183],⟨areaIndex (4,7,9),true,(104169/1000000)⟩⟩, .regular ⟨.polynomial 33,[242, 187, 12, 32, 240, 0, 166],⟨areaIndex (0,7,9),true,(153147/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[228, 188, 224, 33, 3, 1, 167],⟨areaIndex (1,7,9),true,(83801/500000)⟩⟩, .regular ⟨.polynomial 37,[28, 227, 5],⟨areaIndex (1,2,3),true,(411941/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[228, 1, 35],⟨areaIndex (1,3,9),true,(24957/62500)⟩⟩, .regular ⟨.polynomial 67,[227, 44, 9],⟨areaIndex (1,4,7),true,(99317/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(99317/250000)⟩, ⟨areaIndex (1,3,9),true,(24957/62500)⟩, ⟨areaIndex (1,2,3),true,(411941/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(83801/500000)⟩, ⟨areaIndex (0,7,9),true,(153147/1000000)⟩, ⟨areaIndex (4,7,9),true,(104169/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(22611/200000)⟩, ⟨areaIndex (1,3,6),true,(185457/1000000)⟩, ⟨areaIndex (2,3,7),true,(482/3125)⟩,
   ⟨areaIndex (5,6,7),true,(43531/250000)⟩, ⟨areaIndex (4,6,7),true,(85547/500000)⟩, ⟨areaIndex (4,7,8),true,(16407/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[217, 212, 11],⟨areaIndex (2,4,8),true,(35007/100000)⟩⟩, .regular ⟨.polynomial 41,[218, 212, 6],⟨areaIndex (2,4,9),true,(290169/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 214, 44],⟨areaIndex (2,6,8),true,(165009/500000)⟩⟩, .regular ⟨.polynomial 43,[211, 208, 19],⟨areaIndex (3,4,6),true,(2143/5000)⟩⟩,
   .regular ⟨.polynomial 44,[212, 207, 15],⟨areaIndex (3,4,7),true,(35007/100000)⟩⟩, .regular ⟨.polynomial 45,[212, 210, 20],⟨areaIndex (3,5,6),true,(444117/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[213, 25, 19],⟨areaIndex (3,5,9),true,(170623/500000)⟩⟩, .regular ⟨.polynomial 46,[17, 12, 199],⟨areaIndex (4,6,9),true,(368263/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 202, 200],⟨areaIndex (5,6,9),true,(90031/250000)⟩⟩, .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 45] ⟨areaIndex (2,4,6),true,(19133/125000)⟩,
   .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(411941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[201, 7, 28, 256, 44, 241, 11],⟨areaIndex (1,6,7),true,(26963/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(26963/200000)⟩, ⟨areaIndex (1,2,5),true,(411941/1000000)⟩, ⟨areaIndex (2,4,6),true,(19133/125000)⟩,
   ⟨areaIndex (5,6,9),true,(90031/250000)⟩, ⟨areaIndex (4,6,9),true,(368263/1000000)⟩, ⟨areaIndex (3,5,9),true,(170623/500000)⟩,
   ⟨areaIndex (3,5,6),true,(444117/1000000)⟩, ⟨areaIndex (3,4,7),true,(35007/100000)⟩, ⟨areaIndex (3,4,6),true,(2143/5000)⟩,
   ⟨areaIndex (2,6,8),true,(165009/500000)⟩, ⟨areaIndex (2,4,9),true,(290169/1000000)⟩, ⟨areaIndex (2,4,8),true,(35007/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[201, 6, 51, 257, 269, 14, 1],⟨areaIndex (1,2,6),true,(91803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[202, 7, 52, 258, 264, 14, 41],⟨areaIndex (1,6,9),true,(110889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[199, 22, 244, 45, 267, 26, 259],⟨areaIndex (0,6,7),true,(25983/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[200, 23, 245, 46, 239, 12, 220],⟨areaIndex (6,7,8),true,(124761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[198, 12, 244, 23, 198],⟨areaIndex (1,3,6),false,(372413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[133, 33, 241, 245, 247, 12, 220],⟨areaIndex (3,6,7),true,(64937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[196, 10, 4, 246, 272, 261, 47],⟨areaIndex (0,5,6),true,(19559/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[197, 11, 5, 247, 199, 189],⟨areaIndex (3,6,9),false,(314037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[55, 4, 232, 26, 238, 42, 39],⟨areaIndex (3,7,9),true,(141651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[48, 36, 226, 228, 197, 175, 11],⟨areaIndex (2,4,8),false,(273723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[49, 37, 227, 229, 197, 194],⟨areaIndex (2,6,8),false,(536911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[50, 38, 228, 230, 16, 45],⟨areaIndex (3,8,9),true,(104021/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(104021/1000000)⟩, ⟨areaIndex (2,6,8),false,(536911/1000000)⟩, ⟨areaIndex (2,4,8),false,(273723/500000)⟩,
   ⟨areaIndex (3,7,9),true,(141651/1000000)⟩, ⟨areaIndex (3,6,9),false,(314037/500000)⟩, ⟨areaIndex (0,5,6),true,(19559/125000)⟩,
   ⟨areaIndex (3,6,7),true,(64937/500000)⟩, ⟨areaIndex (1,3,6),false,(372413/1000000)⟩, ⟨areaIndex (6,7,8),true,(124761/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(25983/250000)⟩, ⟨areaIndex (1,6,9),true,(110889/500000)⟩, ⟨areaIndex (1,2,6),true,(91803/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[4, 216, 3, 6, 280, 277, 275],⟨areaIndex (0,1,7),true,(53639/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[194, 217, 30, 35, 274, 37, 39],⟨areaIndex (0,2,7),true,(96751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[195, 218, 31, 36, 261, 13, 259],⟨areaIndex (1,2,7),true,(82599/500000)⟩⟩, .regular ⟨.polynomial 48,[12, 219],⟨areaIndex (0,4,9),true,(351891/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 220],⟨areaIndex (0,5,9),true,(351891/500000)⟩⟩, .regular ⟨.polynomial 50,[17, 221],⟨areaIndex (1,5,9),true,(146933/200000)⟩⟩,
   .regular ⟨.polynomial 51,[219, 275, 11],⟨areaIndex (3,5,6),false,(156997/250000)⟩⟩, .regular ⟨.polynomial 52,[52, 35, 10],⟨areaIndex (0,3,9),true,(436017/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 262, 40],⟨areaIndex (1,2,3),true,(206219/500000)⟩⟩, .regular ⟨.polynomial 68,[20, 261, 23],⟨areaIndex (1,2,4),true,(42967/100000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 246, 18],⟨areaIndex (2,6,8),true,(5169/15625)⟩⟩, .regular ⟨.polynomial 65,[242, 11, 48],⟨areaIndex (3,5,9),true,(2137/6250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(2137/6250)⟩, ⟨areaIndex (2,6,8),true,(5169/15625)⟩, ⟨areaIndex (1,2,4),true,(42967/100000)⟩,
   ⟨areaIndex (1,2,3),true,(206219/500000)⟩, ⟨areaIndex (0,3,9),true,(436017/1000000)⟩, ⟨areaIndex (3,5,6),false,(156997/250000)⟩,
   ⟨areaIndex (1,5,9),true,(146933/200000)⟩, ⟨areaIndex (0,5,9),true,(351891/500000)⟩, ⟨areaIndex (0,4,9),true,(351891/500000)⟩,
   ⟨areaIndex (1,2,7),true,(82599/500000)⟩, ⟨areaIndex (0,2,7),true,(96751/500000)⟩, ⟨areaIndex (0,1,7),true,(53639/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[18, 15, 228],⟨areaIndex (3,6,9),true,(14581/40000)⟩⟩, .regular ⟨.polynomial 6,[293, 32, 284, 267, 219],⟨areaIndex (0,3,7),true,(8843/62500)⟩⟩,
   .regular ⟨.polynomial 56,[269, 243, 45, 245, 7],⟨areaIndex (1,3,8),true,(142969/1000000)⟩⟩, .regular ⟨.polynomial 57,[246, 2, 3, 244, 8],⟨areaIndex (3,8,9),true,(52309/500000)⟩⟩,
   .regular ⟨.polynomial 58,[283, 236, 12, 240, 172],⟨areaIndex (4,5,9),true,(121897/1000000)⟩⟩, .regular ⟨.polynomial 66,[294, 37, 286, 269, 24],⟨areaIndex (0,4,6),true,(26051/200000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 247, 7, 250, 216],⟨areaIndex (4,6,8),true,(121991/500000)⟩⟩, .regular ⟨.polynomial 15,[257, 248, 8, 250, 217],⟨areaIndex (5,6,8),true,(64753/250000)⟩⟩,
   .regular ⟨.polynomial 16,[295, 42, 16, 277, 222],⟨areaIndex (0,2,9),true,(26573/250000)⟩⟩, .regular ⟨.polynomial 59,[245, 13, 241, 291, 4, 205, 235],⟨areaIndex (5,8,9),true,(145777/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 4, 269, 299, 12, 291, 228],⟨areaIndex (0,2,6),true,(176981/1000000)⟩⟩, .regular ⟨.polynomial 22,[264, 8, 259, 279, 46, 277, 232],⟨areaIndex (4,7,8),true,(41091/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(41091/250000)⟩, ⟨areaIndex (0,2,6),true,(176981/1000000)⟩, ⟨areaIndex (5,8,9),true,(145777/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(26573/250000)⟩, ⟨areaIndex (5,6,8),true,(64753/250000)⟩, ⟨areaIndex (4,6,8),true,(121991/500000)⟩,
   ⟨areaIndex (0,4,6),true,(26051/200000)⟩, ⟨areaIndex (4,5,9),true,(121897/1000000)⟩, ⟨areaIndex (3,8,9),true,(52309/500000)⟩,
   ⟨areaIndex (1,3,8),true,(142969/1000000)⟩, ⟨areaIndex (0,3,7),true,(8843/62500)⟩, ⟨areaIndex (3,6,9),true,(14581/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[240, 280, 53, 55, 40, 278, 228],⟨areaIndex (4,6,7),true,(43267/250000)⟩⟩, .regular ⟨.polynomial 24,[241, 280, 243, 56, 40, 279, 229],⟨areaIndex (5,6,7),true,(175187/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[260, 24, 293, 58, 296, 267, 240],⟨areaIndex (2,5,7),true,(117713/1000000)⟩⟩, .regular ⟨.polynomial 27,[298, 263, 259, 25, 211, 268, 183],⟨areaIndex (2,3,7),true,(154461/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[308, 43, 297, 22, 305, 16, 238],⟨areaIndex (1,3,6),true,(37347/200000)⟩⟩, .regular ⟨.polynomial 31,[302, 245, 51, 38, 8, 4, 241],⟨areaIndex (2,6,7),true,(56863/500000)⟩⟩,
   .regular ⟨.polynomial 32,[301, 248, 264, 58, 297, 33, 243],⟨areaIndex (4,7,9),true,(131/1250)⟩⟩, .regular ⟨.polynomial 33,[302, 247, 13, 34, 300, 0, 226],⟨areaIndex (0,7,9),true,(154759/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[288, 248, 284, 35, 3, 1, 227],⟨areaIndex (1,7,9),true,(168477/1000000)⟩⟩, .regular ⟨.polynomial 70,[38, 42, 7],⟨areaIndex (0,5,7),true,(435591/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[244, 2, 252],⟨areaIndex (0,5,7),false,(629701/1000000)⟩⟩, .regular ⟨.polynomial 37,[32, 289, 7],⟨areaIndex (1,2,3),true,(412659/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(412659/1000000)⟩, ⟨areaIndex (0,5,7),false,(629701/1000000)⟩, ⟨areaIndex (0,5,7),true,(435591/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(168477/1000000)⟩, ⟨areaIndex (0,7,9),true,(154759/1000000)⟩, ⟨areaIndex (4,7,9),true,(131/1250)⟩,
   ⟨areaIndex (2,6,7),true,(56863/500000)⟩, ⟨areaIndex (1,3,6),true,(37347/200000)⟩, ⟨areaIndex (2,3,7),true,(154461/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(117713/1000000)⟩, ⟨areaIndex (5,6,7),true,(175187/1000000)⟩, ⟨areaIndex (4,6,7),true,(43267/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 67,[288, 48, 11],⟨areaIndex (1,4,7),true,(400883/1000000)⟩⟩, .regular ⟨.polynomial 40,[278, 273, 13],⟨areaIndex (2,4,8),true,(87591/250000)⟩⟩,
   .regular ⟨.polynomial 41,[279, 273, 7],⟨areaIndex (2,4,9),true,(727/2500)⟩⟩, .regular ⟨.polynomial 42,[9, 275, 47],⟨areaIndex (2,6,8),true,(331487/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[272, 269, 21],⟨areaIndex (3,4,6),true,(214991/500000)⟩⟩, .regular ⟨.polynomial 44,[273, 268, 17],⟨areaIndex (3,4,7),true,(87591/250000)⟩⟩,
   .regular ⟨.polynomial 45,[273, 271, 22],⟨areaIndex (3,5,6),true,(111253/250000)⟩⟩, .regular ⟨.polynomial 61,[274, 27, 21],⟨areaIndex (3,5,9),true,(68679/200000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 13, 260],⟨areaIndex (4,6,9),true,(92717/250000)⟩⟩, .regular ⟨.polynomial 47,[19, 263, 261],⟨areaIndex (5,6,9),true,(361187/1000000)⟩⟩,
   .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 48] ⟨areaIndex (2,4,6),true,(30819/200000)⟩, .regular ⟨.polynomial 64,[11],⟨areaIndex (1,2,5),true,(412659/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(412659/1000000)⟩, ⟨areaIndex (2,4,6),true,(30819/200000)⟩, ⟨areaIndex (5,6,9),true,(361187/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(92717/250000)⟩, ⟨areaIndex (3,5,9),true,(68679/200000)⟩, ⟨areaIndex (3,5,6),true,(111253/250000)⟩,
   ⟨areaIndex (3,4,7),true,(87591/250000)⟩, ⟨areaIndex (3,4,6),true,(214991/500000)⟩, ⟨areaIndex (2,6,8),true,(331487/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(727/2500)⟩, ⟨areaIndex (2,4,8),true,(87591/250000)⟩, ⟨areaIndex (1,4,7),true,(400883/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[262, 7, 30, 317, 47, 302, 11],⟨areaIndex (1,6,7),true,(135249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[262, 6, 54, 318, 330, 13, 1],⟨areaIndex (1,2,6),true,(91941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[15, 24, 59, 55, 325, 44, 17],⟨areaIndex (1,6,9),true,(44579/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[261, 269, 19, 17, 318, 263],⟨areaIndex (0,4,7),false,(61519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[261, 24, 306, 49, 329, 29, 321],⟨areaIndex (0,6,7),true,(104253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[262, 25, 307, 50, 301, 13, 282],⟨areaIndex (6,7,8),true,(62479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[260, 13, 306, 25, 260],⟨areaIndex (1,3,6),false,(371031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[195, 36, 303, 307, 309, 13, 282],⟨areaIndex (3,6,7),true,(32479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[258, 11, 5, 308, 334, 323, 51],⟨areaIndex (0,5,6),true,(19567/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[259, 12, 6, 309, 261, 251],⟨areaIndex (3,6,9),false,(314031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[59, 4, 294, 28, 300, 45, 42],⟨areaIndex (3,7,9),true,(35623/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[52, 39, 288, 290, 259, 237, 12],⟨areaIndex (2,4,8),false,(547201/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(547201/1000000)⟩, ⟨areaIndex (3,7,9),true,(35623/250000)⟩, ⟨areaIndex (3,6,9),false,(314031/500000)⟩,
   ⟨areaIndex (0,5,6),true,(19567/125000)⟩, ⟨areaIndex (3,6,7),true,(32479/250000)⟩, ⟨areaIndex (1,3,6),false,(371031/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(62479/500000)⟩, ⟨areaIndex (0,6,7),true,(104253/1000000)⟩, ⟨areaIndex (0,4,7),false,(61519/100000)⟩,
   ⟨areaIndex (1,6,9),true,(44579/200000)⟩, ⟨areaIndex (1,2,6),true,(91941/500000)⟩, ⟨areaIndex (1,6,7),true,(135249/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[53, 40, 289, 291, 259, 256],⟨areaIndex (2,6,8),false,(536867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[54, 41, 290, 292, 17, 48],⟨areaIndex (3,8,9),true,(104837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[4, 278, 3, 6, 342, 339, 337],⟨areaIndex (0,1,7),true,(107279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[256, 279, 32, 38, 336, 40, 42],⟨areaIndex (0,2,7),true,(97093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[257, 280, 33, 39, 54, 14, 321],⟨areaIndex (1,2,7),true,(83079/500000)⟩⟩, .regular ⟨.polynomial 48,[12, 281],⟨areaIndex (0,4,9),true,(704103/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 282],⟨areaIndex (0,5,9),true,(704103/1000000)⟩⟩, .regular ⟨.polynomial 72,[18, 283],⟨areaIndex (1,4,9),true,(735099/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 284],⟨areaIndex (1,5,9),true,(735099/1000000)⟩⟩, .regular ⟨.polynomial 51,[338, 12, 26],⟨areaIndex (0,3,5),true,(173637/250000)⟩⟩,
   .regular ⟨.polynomial 51,[283, 339, 13],⟨areaIndex (3,5,6),false,(156981/250000)⟩⟩, .regular ⟨.polynomial 52,[57, 39, 12],⟨areaIndex (0,3,9),true,(438739/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(438739/1000000)⟩, ⟨areaIndex (3,5,6),false,(156981/250000)⟩, ⟨areaIndex (0,3,5),true,(173637/250000)⟩,
   ⟨areaIndex (1,5,9),true,(735099/1000000)⟩, ⟨areaIndex (1,4,9),true,(735099/1000000)⟩, ⟨areaIndex (0,5,9),true,(704103/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704103/1000000)⟩, ⟨areaIndex (1,2,7),true,(83079/500000)⟩, ⟨areaIndex (0,2,7),true,(97093/500000)⟩,
   ⟨areaIndex (0,1,7),true,(107279/1000000)⟩, ⟨areaIndex (3,8,9),true,(104837/1000000)⟩, ⟨areaIndex (2,6,8),false,(536867/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 1,[7, 326, 44],⟨areaIndex (1,2,3),true,(413619/1000000)⟩⟩, .regular ⟨.polynomial 68,[23, 325, 26],⟨areaIndex (1,2,4),true,(430977/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[44, 310, 20],⟨areaIndex (2,6,8),true,(82921/250000)⟩⟩, .regular ⟨.polynomial 65,[306, 13, 53],⟨areaIndex (3,5,9),true,(171807/500000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 17, 292],⟨areaIndex (3,6,9),true,(11419/31250)⟩⟩, .regular ⟨.polynomial 6,[357, 35, 348, 331, 283],⟨areaIndex (0,3,7),true,(141547/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[333, 307, 49, 309, 7],⟨areaIndex (1,3,8),true,(143173/1000000)⟩⟩, .regular ⟨.polynomial 57,[310, 2, 3, 308, 8],⟨areaIndex (3,8,9),true,(105011/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[347, 300, 14, 304, 236],⟨areaIndex (4,5,9),true,(60973/500000)⟩⟩, .regular ⟨.polynomial 66,[358, 40, 350, 333, 26],⟨areaIndex (0,4,6),true,(65543/500000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 311, 7, 314, 280],⟨areaIndex (4,6,8),true,(122199/500000)⟩⟩, .regular ⟨.polynomial 15,[321, 312, 8, 314, 281],⟨areaIndex (5,6,8),true,(259323/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(259323/1000000)⟩, ⟨areaIndex (4,6,8),true,(122199/500000)⟩, ⟨areaIndex (0,4,6),true,(65543/500000)⟩,
   ⟨areaIndex (4,5,9),true,(60973/500000)⟩, ⟨areaIndex (3,8,9),true,(105011/1000000)⟩, ⟨areaIndex (1,3,8),true,(143173/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(141547/1000000)⟩, ⟨areaIndex (3,6,9),true,(11419/31250)⟩, ⟨areaIndex (3,5,9),true,(171807/500000)⟩,
   ⟨areaIndex (2,6,8),true,(82921/250000)⟩, ⟨areaIndex (1,2,4),true,(430977/1000000)⟩, ⟨areaIndex (1,2,3),true,(413619/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[359, 45, 18, 341, 286],⟨areaIndex (0,2,9),true,(53199/500000)⟩⟩, .regular ⟨.polynomial 59,[309, 13, 305, 15, 4, 269, 299],⟨areaIndex (5,8,9),true,(73077/500000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 4, 333, 363, 12, 355, 292],⟨areaIndex (0,2,6),true,(177673/1000000)⟩⟩, .regular ⟨.polynomial 22,[328, 8, 323, 343, 49, 341, 296],⟨areaIndex (4,7,8),true,(164431/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[61, 9, 324, 343, 326, 342, 297],⟨areaIndex (5,7,8),true,(90667/500000)⟩⟩, .regular ⟨.polynomial 23,[305, 345, 58, 60, 44, 343, 293],⟨areaIndex (4,6,7),true,(173769/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[306, 345, 308, 61, 44, 344, 294],⟨areaIndex (5,6,7),true,(21937/125000)⟩⟩, .regular ⟨.polynomial 69,[325, 27, 358, 63, 21, 332, 305],⟨areaIndex (2,5,7),true,(117877/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[363, 328, 324, 28, 276, 333, 248],⟨areaIndex (2,3,7),true,(77283/500000)⟩⟩, .regular ⟨.polynomial 29,[373, 47, 362, 24, 370, 17, 303],⟨areaIndex (1,3,6),true,(7487/40000)⟩⟩,
   .regular ⟨.polynomial 31,[367, 310, 55, 41, 9, 4, 306],⟨areaIndex (2,6,7),true,(28503/250000)⟩⟩, .regular ⟨.polynomial 32,[366, 313, 329, 63, 362, 36, 308],⟨areaIndex (4,7,9),true,(5253/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(5253/50000)⟩, ⟨areaIndex (2,6,7),true,(28503/250000)⟩, ⟨areaIndex (1,3,6),true,(7487/40000)⟩,
   ⟨areaIndex (2,3,7),true,(77283/500000)⟩, ⟨areaIndex (2,5,7),true,(117877/1000000)⟩, ⟨areaIndex (5,6,7),true,(21937/125000)⟩,
   ⟨areaIndex (4,6,7),true,(173769/1000000)⟩, ⟨areaIndex (5,7,8),true,(90667/500000)⟩, ⟨areaIndex (4,7,8),true,(164431/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(177673/1000000)⟩, ⟨areaIndex (5,8,9),true,(73077/500000)⟩, ⟨areaIndex (0,2,9),true,(53199/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[367, 312, 14, 37, 365, 0, 291],⟨areaIndex (0,7,9),true,(7759/50000)⟩⟩, .regular ⟨.polynomial 34,[353, 313, 349, 38, 3, 1, 292],⟨areaIndex (1,7,9),true,(84383/500000)⟩⟩,
   .regular ⟨.polynomial 74,[312, 367, 16],⟨areaIndex (3,4,6),false,(598947/1000000)⟩⟩, .regular ⟨.polynomial 70,[42, 46, 8],⟨areaIndex (0,5,7),true,(87257/200000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 354, 7],⟨areaIndex (1,2,3),true,(103431/250000)⟩⟩, .regular ⟨.polynomial 67,[353, 52, 11],⟨areaIndex (1,4,7),true,(201009/500000)⟩⟩,
   .regular ⟨.polynomial 40,[343, 338, 14],⟨areaIndex (2,4,8),true,(350431/1000000)⟩⟩, .regular ⟨.polynomial 41,[344, 338, 7],⟨areaIndex (2,4,9),true,(14553/50000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 340, 15],⟨areaIndex (2,5,8),true,(392211/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 341, 51],⟨areaIndex (2,6,8),true,(33197/100000)⟩⟩,
   .regular ⟨.polynomial 43,[338, 335, 23],⟨areaIndex (3,4,6),true,(215199/500000)⟩⟩, .regular ⟨.polynomial 44,[339, 334, 19],⟨areaIndex (3,4,7),true,(350431/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(350431/1000000)⟩, ⟨areaIndex (3,4,6),true,(215199/500000)⟩, ⟨areaIndex (2,6,8),true,(33197/100000)⟩,
   ⟨areaIndex (2,5,8),true,(392211/1000000)⟩, ⟨areaIndex (2,4,9),true,(14553/50000)⟩, ⟨areaIndex (2,4,8),true,(350431/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(201009/500000)⟩, ⟨areaIndex (1,2,3),true,(103431/250000)⟩, ⟨areaIndex (0,5,7),true,(87257/200000)⟩,
   ⟨areaIndex (3,4,6),false,(598947/1000000)⟩, ⟨areaIndex (1,7,9),true,(84383/500000)⟩, ⟨areaIndex (0,7,9),true,(7759/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[339, 337, 24],⟨areaIndex (3,5,6),true,(445323/1000000)⟩⟩, .regular ⟨.polynomial 61,[340, 29, 23],⟨areaIndex (3,5,9),true,(68833/200000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 14, 326],⟨areaIndex (4,6,9),true,(371829/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 329, 327],⟨areaIndex (5,6,9),true,(45187/125000)⟩⟩,
   .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 52] ⟨areaIndex (2,4,6),true,(154399/1000000)⟩, .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(103431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[328, 7, 32, 383, 51, 368, 12],⟨areaIndex (1,6,7),true,(27077/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[328, 6, 58, 384, 396, 14, 1],⟨areaIndex (1,2,6),true,(11513/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[64, 26, 63, 34, 391, 48, 18],⟨areaIndex (1,6,9),true,(55867/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[327, 335, 20, 17, 384, 329],⟨areaIndex (0,4,7),false,(614723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[327, 25, 372, 53, 395, 31, 387],⟨areaIndex (0,6,7),true,(52173/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[328, 26, 373, 54, 367, 13, 348],⟨areaIndex (6,7,8),true,(125023/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(125023/1000000)⟩, ⟨areaIndex (0,6,7),true,(52173/500000)⟩, ⟨areaIndex (0,4,7),false,(614723/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(55867/250000)⟩, ⟨areaIndex (1,2,6),true,(11513/62500)⟩, ⟨areaIndex (1,6,7),true,(27077/200000)⟩,
   ⟨areaIndex (1,2,5),true,(103431/250000)⟩, ⟨areaIndex (2,4,6),true,(154399/1000000)⟩, ⟨areaIndex (5,6,9),true,(45187/125000)⟩,
   ⟨areaIndex (4,6,9),true,(371829/1000000)⟩, ⟨areaIndex (3,5,9),true,(68833/200000)⟩, ⟨areaIndex (3,5,6),true,(445323/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[326, 13, 372, 26, 326],⟨areaIndex (1,3,6),false,(74123/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[261, 38, 369, 373, 375, 13, 348],⟨areaIndex (3,6,7),true,(64963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[324, 11, 5, 374, 400, 389, 55],⟨areaIndex (0,5,6),true,(15657/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[62, 3, 359, 28, 365, 46, 43],⟨areaIndex (3,7,9),true,(142739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[25, 41, 353, 356, 395, 393],⟨areaIndex (0,3,8),true,(122199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[54, 41, 354, 356, 325, 303, 12],⟨areaIndex (2,4,8),false,(273563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[55, 42, 355, 357, 325, 322],⟨areaIndex (2,6,8),false,(134213/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[56, 43, 356, 358, 17, 50],⟨areaIndex (3,8,9),true,(26273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[321, 344, 32, 38, 401, 41, 43],⟨areaIndex (0,2,7),true,(194417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[322, 345, 33, 39, 55, 13, 386],⟨areaIndex (1,2,7),true,(166479/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 346],⟨areaIndex (0,4,9),true,(176049/250000)⟩⟩, .regular ⟨.polynomial 49,[12, 347],⟨areaIndex (0,5,9),true,(176049/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(176049/250000)⟩, ⟨areaIndex (0,4,9),true,(176049/250000)⟩, ⟨areaIndex (1,2,7),true,(166479/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(194417/1000000)⟩, ⟨areaIndex (3,8,9),true,(26273/250000)⟩, ⟨areaIndex (2,6,8),false,(134213/250000)⟩,
   ⟨areaIndex (2,4,8),false,(273563/500000)⟩, ⟨areaIndex (0,3,8),true,(122199/1000000)⟩, ⟨areaIndex (3,7,9),true,(142739/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(15657/100000)⟩, ⟨areaIndex (3,6,7),true,(64963/500000)⟩, ⟨areaIndex (1,3,6),false,(74123/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 72,[17, 348],⟨areaIndex (1,4,9),true,(147047/200000)⟩⟩, .regular ⟨.polynomial 50,[18, 349],⟨areaIndex (1,5,9),true,(147047/200000)⟩⟩,
   .regular ⟨.polynomial 0,[348, 9, 366],⟨areaIndex (0,4,8),false,(303917/500000)⟩⟩, .regular ⟨.polynomial 51,[404, 12, 26],⟨areaIndex (0,3,5),true,(694893/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[349, 405, 13],⟨areaIndex (3,5,6),false,(62789/100000)⟩⟩, .regular ⟨.polynomial 52,[59, 40, 13],⟨areaIndex (0,3,9),true,(219733/500000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 392, 45],⟨areaIndex (1,2,3),true,(82809/200000)⟩⟩, .regular ⟨.polynomial 68,[23, 391, 26],⟨areaIndex (1,2,4),true,(431607/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 376, 20],⟨areaIndex (2,6,8),true,(66407/200000)⟩⟩, .regular ⟨.polynomial 65,[372, 13, 55],⟨areaIndex (3,5,9),true,(172123/500000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 18, 358],⟨areaIndex (3,6,9),true,(73133/200000)⟩⟩, .regular ⟨.polynomial 6,[423, 35, 414, 397, 349],⟨areaIndex (0,3,7),true,(3539/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(3539/25000)⟩, ⟨areaIndex (3,6,9),true,(73133/200000)⟩, ⟨areaIndex (3,5,9),true,(172123/500000)⟩,
   ⟨areaIndex (2,6,8),true,(66407/200000)⟩, ⟨areaIndex (1,2,4),true,(431607/1000000)⟩, ⟨areaIndex (1,2,3),true,(82809/200000)⟩,
   ⟨areaIndex (0,3,9),true,(219733/500000)⟩, ⟨areaIndex (3,5,6),false,(62789/100000)⟩, ⟨areaIndex (0,3,5),true,(694893/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(303917/500000)⟩, ⟨areaIndex (1,5,9),true,(147047/200000)⟩, ⟨areaIndex (1,4,9),true,(147047/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 56,[399, 373, 50, 375, 7],⟨areaIndex (1,3,8),true,(28649/200000)⟩⟩, .regular ⟨.polynomial 57,[376, 2, 3, 374, 8],⟨areaIndex (3,8,9),true,(26287/250000)⟩⟩,
   .regular ⟨.polynomial 58,[413, 366, 15, 370, 11],⟨areaIndex (4,5,9),true,(30493/250000)⟩⟩, .regular ⟨.polynomial 66,[424, 40, 416, 399, 26],⟨areaIndex (0,4,6),true,(65669/500000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 377, 7, 380, 346],⟨areaIndex (4,6,8),true,(61137/250000)⟩⟩, .regular ⟨.polynomial 15,[44, 378, 8, 380, 347],⟨areaIndex (5,6,8),true,(259519/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[425, 46, 19, 407, 352],⟨areaIndex (0,2,9),true,(106437/1000000)⟩⟩, .regular ⟨.polynomial 59,[375, 13, 371, 15, 4, 26, 365],⟨areaIndex (5,8,9),true,(9143/62500)⟩⟩,
   .regular ⟨.polynomial 20,[13, 4, 399, 429, 12, 421, 358],⟨areaIndex (0,2,6),true,(88959/500000)⟩⟩, .regular ⟨.polynomial 22,[394, 8, 389, 409, 50, 407, 362],⟨areaIndex (4,7,8),true,(164449/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[62, 9, 390, 409, 49, 408, 363],⟨areaIndex (5,7,8),true,(90703/500000)⟩⟩, .regular ⟨.polynomial 23,[371, 411, 59, 61, 44, 409, 359],⟨areaIndex (4,6,7),true,(174031/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(174031/1000000)⟩, ⟨areaIndex (5,7,8),true,(90703/500000)⟩, ⟨areaIndex (4,7,8),true,(164449/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(88959/500000)⟩, ⟨areaIndex (5,8,9),true,(9143/62500)⟩, ⟨areaIndex (0,2,9),true,(106437/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(259519/1000000)⟩, ⟨areaIndex (4,6,8),true,(61137/250000)⟩, ⟨areaIndex (0,4,6),true,(65669/500000)⟩,
   ⟨areaIndex (4,5,9),true,(30493/250000)⟩, ⟨areaIndex (3,8,9),true,(26287/250000)⟩, ⟨areaIndex (1,3,8),true,(28649/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 24,[372, 411, 374, 62, 44, 410, 360],⟨areaIndex (5,6,7),true,(35119/200000)⟩⟩, .regular ⟨.polynomial 69,[391, 28, 424, 64, 21, 398, 371],⟨areaIndex (2,5,7),true,(58977/500000)⟩⟩,
   .regular ⟨.polynomial 27,[429, 394, 390, 29, 33, 399, 23],⟨areaIndex (2,3,7),true,(77313/500000)⟩⟩, .regular ⟨.polynomial 29,[439, 47, 428, 25, 436, 17, 369],⟨areaIndex (1,3,6),true,(93659/500000)⟩⟩,
   .regular ⟨.polynomial 31,[433, 376, 56, 41, 9, 4, 372],⟨areaIndex (2,6,7),true,(114113/1000000)⟩⟩, .regular ⟨.polynomial 32,[432, 379, 395, 64, 428, 37, 374],⟨areaIndex (4,7,9),true,(105131/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[433, 378, 14, 38, 431, 0, 63],⟨areaIndex (0,7,9),true,(155383/1000000)⟩⟩, .regular ⟨.polynomial 34,[419, 379, 415, 39, 3, 1, 64],⟨areaIndex (1,7,9),true,(21117/125000)⟩⟩,
   .regular ⟨.polynomial 74,[378, 433, 16],⟨areaIndex (3,4,6),false,(119739/200000)⟩⟩, .regular ⟨.polynomial 70,[42, 46, 8],⟨areaIndex (0,5,7),true,(436511/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 420, 7],⟨areaIndex (1,2,3),true,(82821/200000)⟩⟩, .regular ⟨.polynomial 67,[419, 52, 11],⟨areaIndex (1,4,7),true,(25151/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(25151/62500)⟩, ⟨areaIndex (1,2,3),true,(82821/200000)⟩, ⟨areaIndex (0,5,7),true,(436511/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(119739/200000)⟩, ⟨areaIndex (1,7,9),true,(21117/125000)⟩, ⟨areaIndex (0,7,9),true,(155383/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(105131/1000000)⟩, ⟨areaIndex (2,6,7),true,(114113/1000000)⟩, ⟨areaIndex (1,3,6),true,(93659/500000)⟩,
   ⟨areaIndex (2,3,7),true,(77313/500000)⟩, ⟨areaIndex (2,5,7),true,(58977/500000)⟩, ⟨areaIndex (5,6,7),true,(35119/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[409, 404, 14],⟨areaIndex (2,4,8),true,(350449/1000000)⟩⟩, .regular ⟨.polynomial 41,[410, 404, 7],⟨areaIndex (2,4,9),true,(291131/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 406, 15],⟨areaIndex (2,5,8),true,(9809/25000)⟩⟩, .regular ⟨.polynomial 42,[10, 407, 51],⟨areaIndex (2,6,8),true,(41517/125000)⟩⟩,
   .regular ⟨.polynomial 43,[404, 401, 23],⟨areaIndex (3,4,6),true,(107637/250000)⟩⟩, .regular ⟨.polynomial 44,[405, 400, 19],⟨areaIndex (3,4,7),true,(350449/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[405, 403, 24],⟨areaIndex (3,5,6),true,(445519/1000000)⟩⟩, .regular ⟨.polynomial 61,[406, 29, 23],⟨areaIndex (3,5,9),true,(86109/250000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 14, 392],⟨areaIndex (4,6,9),true,(186081/500000)⟩⟩, .regular ⟨.polynomial 47,[20, 395, 393],⟨areaIndex (5,6,9),true,(72319/200000)⟩⟩,
   .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 52] ⟨areaIndex (2,4,6),true,(154501/1000000)⟩, .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(82821/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(82821/200000)⟩, ⟨areaIndex (2,4,6),true,(154501/1000000)⟩, ⟨areaIndex (5,6,9),true,(72319/200000)⟩,
   ⟨areaIndex (4,6,9),true,(186081/500000)⟩, ⟨areaIndex (3,5,9),true,(86109/250000)⟩, ⟨areaIndex (3,5,6),true,(445519/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(350449/1000000)⟩, ⟨areaIndex (3,4,6),true,(107637/250000)⟩, ⟨areaIndex (2,6,8),true,(41517/125000)⟩,
   ⟨areaIndex (2,5,8),true,(9809/25000)⟩, ⟨areaIndex (2,4,9),true,(291131/1000000)⟩, ⟨areaIndex (2,4,8),true,(350449/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[394, 7, 32, 449, 117, 434, 12],⟨areaIndex (1,6,7),true,(16929/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[395, 8, 33, 450, 394, 415],⟨areaIndex (3,5,6),false,(313889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[396, 414, 448, 57, 461, 388],⟨areaIndex (1,4,8),false,(648279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[396, 8, 60, 452, 464, 16, 3],⟨areaIndex (1,2,6),true,(184329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[66, 28, 65, 36, 459, 51, 20],⟨areaIndex (1,6,9),true,(223743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[395, 403, 22, 19, 452, 397],⟨areaIndex (0,4,7),false,(307249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[395, 27, 440, 56, 463, 33, 455],⟨areaIndex (0,6,7),true,(104379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[396, 28, 441, 57, 435, 15, 416],⟨areaIndex (6,7,8),true,(25009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[394, 15, 440, 28, 394],⟨areaIndex (1,3,6),false,(74093/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 437, 441, 443, 15, 416],⟨areaIndex (3,6,7),true,(32483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[392, 13, 5, 442, 468, 457, 58],⟨areaIndex (0,5,6),true,(156579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[393, 14, 6, 443, 395, 385],⟨areaIndex (3,6,9),false,(628053/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(628053/1000000)⟩, ⟨areaIndex (0,5,6),true,(156579/1000000)⟩, ⟨areaIndex (3,6,7),true,(32483/250000)⟩,
   ⟨areaIndex (1,3,6),false,(74093/200000)⟩, ⟨areaIndex (6,7,8),true,(25009/200000)⟩, ⟨areaIndex (0,6,7),true,(104379/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(307249/500000)⟩, ⟨areaIndex (1,6,9),true,(223743/1000000)⟩, ⟨areaIndex (1,2,6),true,(184329/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(648279/1000000)⟩, ⟨areaIndex (3,5,6),false,(313889/500000)⟩, ⟨areaIndex (1,6,7),true,(16929/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[65, 4, 428, 31, 434, 49, 46],⟨areaIndex (3,7,9),true,(4463/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[28, 44, 422, 425, 464, 462],⟨areaIndex (0,3,8),true,(489/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[12, 44, 423, 425, 449, 34],⟨areaIndex (1,3,8),true,(35823/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[13, 45, 424, 426, 395, 373, 16],⟨areaIndex (2,4,8),false,(547043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[14, 46, 425, 427, 395, 392],⟨areaIndex (2,6,8),false,(536819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[15, 47, 426, 428, 21, 54],⟨areaIndex (3,8,9),true,(21039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[6, 414, 5, 8, 478, 475, 473],⟨areaIndex (0,1,7),true,(1341/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[392, 415, 37, 43, 472, 46, 48],⟨areaIndex (0,2,7),true,(97249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[393, 416, 38, 44, 60, 16, 457],⟨areaIndex (1,2,7),true,(166619/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 417],⟨areaIndex (0,4,9),true,(704229/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 418],⟨areaIndex (0,5,9),true,(704229/1000000)⟩⟩, .regular ⟨.polynomial 72,[22, 419],⟨areaIndex (1,4,9),true,(367641/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(367641/500000)⟩, ⟨areaIndex (0,5,9),true,(704229/1000000)⟩, ⟨areaIndex (0,4,9),true,(704229/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(166619/1000000)⟩, ⟨areaIndex (0,2,7),true,(97249/500000)⟩, ⟨areaIndex (0,1,7),true,(1341/12500)⟩,
   ⟨areaIndex (3,8,9),true,(21039/200000)⟩, ⟨areaIndex (2,6,8),false,(536819/1000000)⟩, ⟨areaIndex (2,4,8),false,(547043/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(35823/250000)⟩, ⟨areaIndex (0,3,8),true,(489/4000)⟩, ⟨areaIndex (3,7,9),true,(4463/31250)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[23, 420],⟨areaIndex (1,5,9),true,(367641/500000)⟩⟩, .regular ⟨.polynomial 0,[419, 11, 437],⟨areaIndex (0,4,8),false,(607783/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[475, 15, 31],⟨areaIndex (0,3,5),true,(347549/500000)⟩⟩, .regular ⟨.polynomial 52,[63, 44, 14],⟨areaIndex (0,3,9),true,(439759/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 462, 49],⟨areaIndex (1,2,3),true,(82849/200000)⟩⟩, .regular ⟨.polynomial 68,[25, 461, 30],⟨areaIndex (1,2,4),true,(43183/100000)⟩⟩,
   .regular ⟨.polynomial 53,[49, 446, 22],⟨areaIndex (2,6,8),true,(166079/500000)⟩⟩, .regular ⟨.polynomial 65,[442, 13, 59],⟨areaIndex (3,5,9),true,(344483/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 19, 428],⟨areaIndex (3,6,9),true,(91437/250000)⟩⟩, .regular ⟨.polynomial 6,[493, 39, 484, 467, 419],⟨areaIndex (0,3,7),true,(141563/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[445, 1, 2, 443, 32],⟨areaIndex (3,8,9),true,(52607/500000)⟩⟩, .regular ⟨.polynomial 58,[482, 435, 13, 439, 9],⟨areaIndex (4,5,9),true,(30497/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(30497/250000)⟩, ⟨areaIndex (3,8,9),true,(52607/500000)⟩, ⟨areaIndex (0,3,7),true,(141563/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(91437/250000)⟩, ⟨areaIndex (3,5,9),true,(344483/1000000)⟩, ⟨areaIndex (2,6,8),true,(166079/500000)⟩,
   ⟨areaIndex (1,2,4),true,(43183/100000)⟩, ⟨areaIndex (1,2,3),true,(82849/200000)⟩, ⟨areaIndex (0,3,9),true,(439759/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(347549/500000)⟩, ⟨areaIndex (0,4,8),false,(607783/1000000)⟩, ⟨areaIndex (1,5,9),true,(367641/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 66,[493, 43, 485, 468, 27],⟨areaIndex (0,4,6),true,(131429/1000000)⟩⟩, .regular ⟨.polynomial 14,[48, 446, 6, 449, 415],⟨areaIndex (4,6,8),true,(244599/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 447, 7, 449, 416],⟨areaIndex (5,6,8),true,(259617/1000000)⟩⟩, .regular ⟨.polynomial 16,[494, 49, 17, 476, 421],⟨areaIndex (0,2,9),true,(106449/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[444, 12, 440, 13, 4, 26, 434],⟨areaIndex (5,8,9),true,(73177/500000)⟩⟩, .regular ⟨.polynomial 20,[12, 4, 468, 498, 11, 490, 427],⟨areaIndex (0,2,6),true,(178013/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[463, 27, 458, 478, 53, 476, 431],⟨areaIndex (4,7,8),true,(82229/500000)⟩⟩, .regular ⟨.polynomial 73,[65, 28, 459, 478, 52, 477, 432],⟨areaIndex (5,7,8),true,(3629/20000)⟩⟩,
   .regular ⟨.polynomial 23,[440, 480, 62, 64, 47, 478, 428],⟨areaIndex (4,6,7),true,(34823/200000)⟩⟩, .regular ⟨.polynomial 24,[441, 480, 443, 65, 47, 479, 429],⟨areaIndex (5,6,7),true,(175627/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[460, 26, 493, 67, 19, 467, 440],⟨areaIndex (2,5,7),true,(117993/1000000)⟩⟩, .regular ⟨.polynomial 27,[498, 463, 459, 27, 33, 468, 21],⟨areaIndex (2,3,7),true,(154659/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(154659/1000000)⟩, ⟨areaIndex (2,5,7),true,(117993/1000000)⟩, ⟨areaIndex (5,6,7),true,(175627/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(34823/200000)⟩, ⟨areaIndex (5,7,8),true,(3629/20000)⟩, ⟨areaIndex (4,7,8),true,(82229/500000)⟩,
   ⟨areaIndex (0,2,6),true,(178013/1000000)⟩, ⟨areaIndex (5,8,9),true,(73177/500000)⟩, ⟨areaIndex (0,2,9),true,(106449/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(259617/1000000)⟩, ⟨areaIndex (4,6,8),true,(244599/1000000)⟩, ⟨areaIndex (0,4,6),true,(131429/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 29,[508, 50, 497, 23, 505, 16, 438],⟨areaIndex (1,3,6),true,(23421/125000)⟩⟩, .regular ⟨.polynomial 31,[502, 445, 59, 42, 9, 4, 441],⟨areaIndex (2,6,7),true,(22829/200000)⟩⟩,
   .regular ⟨.polynomial 32,[501, 448, 464, 67, 497, 37, 443],⟨areaIndex (4,7,9),true,(2629/25000)⟩⟩, .regular ⟨.polynomial 33,[502, 447, 14, 38, 500, 0, 66],⟨areaIndex (0,7,9),true,(155491/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[488, 448, 484, 39, 3, 1, 67],⟨areaIndex (1,7,9),true,(169037/1000000)⟩⟩, .regular ⟨.polynomial 74,[447, 502, 16],⟨areaIndex (3,4,6),false,(149651/250000)⟩⟩,
   .regular ⟨.polynomial 70,[43, 47, 8],⟨areaIndex (0,5,7),true,(87317/200000)⟩⟩, .regular ⟨.polynomial 37,[34, 489, 7],⟨areaIndex (1,2,3),true,(207139/500000)⟩⟩,
   .regular ⟨.polynomial 67,[488, 55, 11],⟨areaIndex (1,4,7),true,(402547/1000000)⟩⟩, .regular ⟨.polynomial 40,[478, 473, 14],⟨areaIndex (2,4,8),true,(175229/500000)⟩⟩,
   .regular ⟨.polynomial 41,[479, 473, 7],⟨areaIndex (2,4,9),true,(7279/25000)⟩⟩, .regular ⟨.polynomial 75,[12, 475, 15],⟨areaIndex (2,5,8),true,(392443/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(392443/1000000)⟩, ⟨areaIndex (2,4,9),true,(7279/25000)⟩, ⟨areaIndex (2,4,8),true,(175229/500000)⟩,
   ⟨areaIndex (1,4,7),true,(402547/1000000)⟩, ⟨areaIndex (1,2,3),true,(207139/500000)⟩, ⟨areaIndex (0,5,7),true,(87317/200000)⟩,
   ⟨areaIndex (3,4,6),false,(149651/250000)⟩, ⟨areaIndex (1,7,9),true,(169037/1000000)⟩, ⟨areaIndex (0,7,9),true,(155491/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(2629/25000)⟩, ⟨areaIndex (2,6,7),true,(22829/200000)⟩, ⟨areaIndex (1,3,6),true,(23421/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[10, 476, 52],⟨areaIndex (2,6,8),true,(33219/100000)⟩⟩, .regular ⟨.polynomial 43,[473, 470, 23],⟨areaIndex (3,4,6),true,(430599/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[474, 469, 19],⟨areaIndex (3,4,7),true,(175229/500000)⟩⟩, .regular ⟨.polynomial 45,[474, 472, 24],⟨areaIndex (3,5,6),true,(445617/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[475, 29, 23],⟨areaIndex (3,5,9),true,(43071/125000)⟩⟩, .regular ⟨.polynomial 46,[20, 14, 461],⟨areaIndex (4,6,9),true,(14891/40000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 464, 462],⟨areaIndex (5,6,9),true,(361627/1000000)⟩⟩, .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 51] ⟨areaIndex (2,4,6),true,(154553/1000000)⟩,
   .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(207139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[463, 7, 32, 518, 50, 503, 12],⟨areaIndex (1,6,7),true,(16931/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[464, 8, 33, 519, 463, 484],⟨areaIndex (3,5,6),false,(627681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[465, 483, 517, 57, 530, 457],⟨areaIndex (1,4,8),false,(20257/31250)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(20257/31250)⟩, ⟨areaIndex (3,5,6),false,(627681/1000000)⟩, ⟨areaIndex (1,6,7),true,(16931/125000)⟩,
   ⟨areaIndex (1,2,5),true,(207139/500000)⟩, ⟨areaIndex (2,4,6),true,(154553/1000000)⟩, ⟨areaIndex (5,6,9),true,(361627/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(14891/40000)⟩, ⟨areaIndex (3,5,9),true,(43071/125000)⟩, ⟨areaIndex (3,5,6),true,(445617/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(175229/500000)⟩, ⟨areaIndex (3,4,6),true,(430599/1000000)⟩, ⟨areaIndex (2,6,8),true,(33219/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[465, 8, 61, 521, 533, 16, 3],⟨areaIndex (1,2,6),true,(92191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[67, 28, 66, 36, 528, 49, 20],⟨areaIndex (1,6,9),true,(223861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[464, 472, 22, 19, 521, 466],⟨areaIndex (0,4,7),false,(307189/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[464, 27, 509, 54, 532, 33, 524],⟨areaIndex (0,6,7),true,(13049/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[465, 28, 510, 55, 504, 15, 485],⟨areaIndex (6,7,8),true,(31263/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[463, 15, 509, 28, 463],⟨areaIndex (1,3,6),false,(185207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 506, 510, 512, 15, 485],⟨areaIndex (3,6,7),true,(129937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[461, 13, 5, 511, 537, 526, 56],⟨areaIndex (0,5,6),true,(156583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[63, 3, 496, 30, 502, 47, 45],⟨areaIndex (3,7,9),true,(2232/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[27, 43, 490, 493, 532, 530],⟨areaIndex (0,3,8),true,(122269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[11, 43, 491, 493, 517, 33],⟨areaIndex (1,3,8),true,(71661/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[12, 44, 492, 494, 463, 441, 15],⟨areaIndex (2,4,8),false,(54699/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(54699/100000)⟩, ⟨areaIndex (1,3,8),true,(71661/500000)⟩, ⟨areaIndex (0,3,8),true,(122269/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2232/15625)⟩, ⟨areaIndex (0,5,6),true,(156583/1000000)⟩, ⟨areaIndex (3,6,7),true,(129937/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(185207/500000)⟩, ⟨areaIndex (6,7,8),true,(31263/250000)⟩, ⟨areaIndex (0,6,7),true,(13049/125000)⟩,
   ⟨areaIndex (0,4,7),false,(307189/500000)⟩, ⟨areaIndex (1,6,9),true,(223861/1000000)⟩, ⟨areaIndex (1,2,6),true,(92191/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[13, 45, 493, 495, 463, 460],⟨areaIndex (2,6,8),false,(536797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[14, 46, 494, 496, 20, 52],⟨areaIndex (3,8,9),true,(105243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[459, 482, 35, 41, 539, 44, 46],⟨areaIndex (0,2,7),true,(194527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[460, 483, 36, 42, 57, 14, 524],⟨areaIndex (1,2,7),true,(166671/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 484],⟨areaIndex (0,4,9),true,(352121/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 485],⟨areaIndex (0,5,9),true,(352121/500000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 486],⟨areaIndex (1,4,9),true,(367649/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 487],⟨areaIndex (1,5,9),true,(367649/500000)⟩⟩,
   .regular ⟨.polynomial 0,[486, 10, 504],⟨areaIndex (0,4,8),false,(151941/250000)⟩⟩, .regular ⟨.polynomial 51,[542, 13, 29],⟨areaIndex (0,3,5),true,(869/1250)⟩⟩,
   .regular ⟨.polynomial 52,[60, 42, 13],⟨areaIndex (0,3,9),true,(219951/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 529, 47],⟨areaIndex (1,2,3),true,(41433/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(41433/100000)⟩, ⟨areaIndex (0,3,9),true,(219951/500000)⟩, ⟨areaIndex (0,3,5),true,(869/1250)⟩,
   ⟨areaIndex (0,4,8),false,(151941/250000)⟩, ⟨areaIndex (1,5,9),true,(367649/500000)⟩, ⟨areaIndex (1,4,9),true,(367649/500000)⟩,
   ⟨areaIndex (0,5,9),true,(352121/500000)⟩, ⟨areaIndex (0,4,9),true,(352121/500000)⟩, ⟨areaIndex (1,2,7),true,(166671/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(194527/1000000)⟩, ⟨areaIndex (3,8,9),true,(105243/1000000)⟩, ⟨areaIndex (2,6,8),false,(536797/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 68,[23, 528, 28],⟨areaIndex (1,2,4),true,(86387/200000)⟩⟩, .regular ⟨.polynomial 53,[47, 513, 20],⟨areaIndex (2,6,8),true,(332197/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[509, 12, 57],⟨areaIndex (3,5,9),true,(344597/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 18, 495],⟨areaIndex (3,6,9),true,(73157/200000)⟩⟩,
   .regular ⟨.polynomial 57,[511, 0, 1, 509, 29],⟨areaIndex (3,8,9),true,(105253/1000000)⟩⟩, .regular ⟨.polynomial 58,[548, 501, 12, 505, 8],⟨areaIndex (4,5,9),true,(121993/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[559, 40, 551, 534, 24],⟨areaIndex (0,4,6),true,(6573/50000)⟩⟩, .regular ⟨.polynomial 14,[45, 512, 5, 515, 481],⟨areaIndex (4,6,8),true,(30577/125000)⟩⟩,
   .regular ⟨.polynomial 15,[44, 513, 6, 515, 482],⟨areaIndex (5,6,8),true,(12983/50000)⟩⟩, .regular ⟨.polynomial 16,[560, 46, 16, 542, 487],⟨areaIndex (0,2,9),true,(106453/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[510, 11, 506, 12, 4, 24, 500],⟨areaIndex (5,8,9),true,(29277/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 534, 564, 10, 556, 493],⟨areaIndex (0,2,6),true,(3561/20000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(3561/20000)⟩, ⟨areaIndex (5,8,9),true,(29277/200000)⟩, ⟨areaIndex (0,2,9),true,(106453/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(12983/50000)⟩, ⟨areaIndex (4,6,8),true,(30577/125000)⟩, ⟨areaIndex (0,4,6),true,(6573/50000)⟩,
   ⟨areaIndex (4,5,9),true,(121993/1000000)⟩, ⟨areaIndex (3,8,9),true,(105253/1000000)⟩, ⟨areaIndex (3,6,9),true,(73157/200000)⟩,
   ⟨areaIndex (3,5,9),true,(344597/1000000)⟩, ⟨areaIndex (2,6,8),true,(332197/1000000)⟩, ⟨areaIndex (1,2,4),true,(86387/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 22,[529, 25, 524, 544, 50, 542, 497],⟨areaIndex (4,7,8),true,(164463/1000000)⟩⟩, .regular ⟨.polynomial 73,[62, 26, 525, 544, 49, 543, 498],⟨areaIndex (5,7,8),true,(90737/500000)⟩⟩,
   .regular ⟨.polynomial 23,[506, 546, 59, 61, 44, 544, 494],⟨areaIndex (4,6,7),true,(34829/200000)⟩⟩, .regular ⟨.polynomial 24,[507, 546, 509, 62, 44, 545, 495],⟨areaIndex (5,6,7),true,(87819/500000)⟩⟩,
   .regular ⟨.polynomial 69,[526, 25, 559, 64, 18, 533, 506],⟨areaIndex (2,5,7),true,(29503/250000)⟩⟩, .regular ⟨.polynomial 27,[564, 529, 525, 26, 31, 534, 20],⟨areaIndex (2,3,7),true,(154671/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[574, 47, 563, 22, 571, 15, 504],⟨areaIndex (1,3,6),true,(187389/1000000)⟩⟩, .regular ⟨.polynomial 31,[568, 511, 56, 39, 9, 4, 507],⟨areaIndex (2,6,7),true,(114157/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[567, 514, 530, 64, 563, 35, 509],⟨areaIndex (4,7,9),true,(4207/40000)⟩⟩, .regular ⟨.polynomial 33,[568, 513, 14, 36, 566, 0, 63],⟨areaIndex (0,7,9),true,(155531/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[554, 514, 550, 37, 3, 1, 64],⟨areaIndex (1,7,9),true,(42269/250000)⟩⟩, .regular ⟨.polynomial 74,[513, 568, 16],⟨areaIndex (3,4,6),false,(598573/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(598573/1000000)⟩, ⟨areaIndex (1,7,9),true,(42269/250000)⟩, ⟨areaIndex (0,7,9),true,(155531/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(4207/40000)⟩, ⟨areaIndex (2,6,7),true,(114157/1000000)⟩, ⟨areaIndex (1,3,6),true,(187389/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(154671/1000000)⟩, ⟨areaIndex (2,5,7),true,(29503/250000)⟩, ⟨areaIndex (5,6,7),true,(87819/500000)⟩,
   ⟨areaIndex (4,6,7),true,(34829/200000)⟩, ⟨areaIndex (5,7,8),true,(90737/500000)⟩, ⟨areaIndex (4,7,8),true,(164463/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 70,[40, 44, 8],⟨areaIndex (0,5,7),true,(436613/1000000)⟩⟩, .regular ⟨.polynomial 37,[33, 555, 7],⟨areaIndex (1,2,3),true,(207171/500000)⟩⟩,
   .regular ⟨.polynomial 67,[554, 52, 11],⟨areaIndex (1,4,7),true,(402593/1000000)⟩⟩, .regular ⟨.polynomial 40,[544, 539, 14],⟨areaIndex (2,4,8),true,(350463/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[545, 539, 7],⟨areaIndex (2,4,9),true,(11647/40000)⟩⟩, .regular ⟨.polynomial 75,[12, 541, 15],⟨areaIndex (2,5,8),true,(196243/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 542, 49],⟨areaIndex (2,6,8),true,(332209/1000000)⟩⟩, .regular ⟨.polynomial 43,[539, 536, 23],⟨areaIndex (3,4,6),true,(53827/125000)⟩⟩,
   .regular ⟨.polynomial 45,[539, 537, 23],⟨areaIndex (3,5,6),true,(22283/50000)⟩⟩, .regular ⟨.polynomial 61,[540, 28, 22],⟨areaIndex (3,5,9),true,(172319/500000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 13, 526],⟨areaIndex (4,6,9),true,(2327/6250)⟩⟩, .regular ⟨.polynomial 47,[19, 529, 527],⟨areaIndex (5,6,9),true,(180819/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(180819/500000)⟩, ⟨areaIndex (4,6,9),true,(2327/6250)⟩, ⟨areaIndex (3,5,9),true,(172319/500000)⟩,
   ⟨areaIndex (3,5,6),true,(22283/50000)⟩, ⟨areaIndex (3,4,6),true,(53827/125000)⟩, ⟨areaIndex (2,6,8),true,(332209/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(196243/500000)⟩, ⟨areaIndex (2,4,9),true,(11647/40000)⟩, ⟨areaIndex (2,4,8),true,(350463/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(402593/1000000)⟩, ⟨areaIndex (1,2,3),true,(207171/500000)⟩, ⟨areaIndex (0,5,7),true,(436613/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [5, 48] ⟨areaIndex (2,4,6),true,(154579/1000000)⟩, .regular ⟨.polynomial 64,[11],⟨areaIndex (1,2,5),true,(207171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[528, 6, 31, 583, 115, 568, 11],⟨areaIndex (1,6,7),true,(67727/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[529, 7, 32, 584, 528, 549],⟨areaIndex (3,5,6),false,(9807/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[529, 7, 56, 585, 597, 14, 2],⟨areaIndex (1,2,6),true,(184401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[62, 26, 61, 34, 592, 46, 18],⟨areaIndex (1,6,9),true,(223913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[528, 536, 20, 17, 585, 530],⟨areaIndex (0,4,7),false,(307167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[528, 25, 573, 51, 596, 31, 588],⟨areaIndex (0,6,7),true,(104397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[529, 26, 574, 52, 568, 13, 549],⟨areaIndex (6,7,8),true,(25011/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[527, 13, 573, 26, 527],⟨areaIndex (1,3,6),false,(370397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[524, 11, 4, 574, 600, 589, 52],⟨areaIndex (0,5,6),true,(19573/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[58, 2, 559, 27, 565, 43, 42],⟨areaIndex (3,7,9),true,(28573/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28573/200000)⟩, ⟨areaIndex (0,5,6),true,(19573/125000)⟩, ⟨areaIndex (1,3,6),false,(370397/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(25011/200000)⟩, ⟨areaIndex (0,6,7),true,(104397/1000000)⟩, ⟨areaIndex (0,4,7),false,(307167/500000)⟩,
   ⟨areaIndex (1,6,9),true,(223913/1000000)⟩, ⟨areaIndex (1,2,6),true,(184401/1000000)⟩, ⟨areaIndex (3,5,6),false,(9807/15625)⟩,
   ⟨areaIndex (1,6,7),true,(67727/500000)⟩, ⟨areaIndex (1,2,5),true,(207171/500000)⟩, ⟨areaIndex (2,4,6),true,(154579/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[24, 40, 553, 556, 595, 593],⟨areaIndex (0,3,8),true,(4891/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[9, 40, 554, 556, 580, 30],⟨areaIndex (1,3,8),true,(35833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[10, 41, 555, 557, 16, 46],⟨areaIndex (3,8,9),true,(6579/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[520, 543, 30, 36, 600, 39, 41],⟨areaIndex (0,2,7),true,(97269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[521, 544, 31, 37, 51, 11, 585],⟨areaIndex (1,2,7),true,(83347/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 545],⟨areaIndex (0,4,9),true,(704247/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 546],⟨areaIndex (1,4,9),true,(91913/125000)⟩⟩, .regular ⟨.polynomial 50,[16, 547],⟨areaIndex (1,5,9),true,(91913/125000)⟩⟩,
   .regular ⟨.polynomial 0,[546, 7, 564],⟨areaIndex (0,4,8),false,(303879/500000)⟩⟩, .regular ⟨.polynomial 51,[602, 10, 24],⟨areaIndex (0,3,5),true,(173811/250000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 588, 40],⟨areaIndex (1,2,3),true,(82873/200000)⟩⟩, .regular ⟨.polynomial 68,[18, 587, 22],⟨areaIndex (1,2,4),true,(21599/50000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(21599/50000)⟩, ⟨areaIndex (1,2,3),true,(82873/200000)⟩, ⟨areaIndex (0,3,5),true,(173811/250000)⟩,
   ⟨areaIndex (0,4,8),false,(303879/500000)⟩, ⟨areaIndex (1,5,9),true,(91913/125000)⟩, ⟨areaIndex (1,4,9),true,(91913/125000)⟩,
   ⟨areaIndex (0,4,9),true,(704247/1000000)⟩, ⟨areaIndex (1,2,7),true,(83347/500000)⟩, ⟨areaIndex (0,2,7),true,(97269/500000)⟩,
   ⟨areaIndex (3,8,9),true,(6579/62500)⟩, ⟨areaIndex (1,3,8),true,(35833/250000)⟩, ⟨areaIndex (0,3,8),true,(4891/40000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 53,[40, 572, 15],⟨areaIndex (2,6,8),true,(83053/250000)⟩⟩, .regular ⟨.polynomial 65,[568, 10, 50],⟨areaIndex (3,5,9),true,(344649/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[615, 30, 607, 590, 16],⟨areaIndex (0,4,6),true,(13147/100000)⟩⟩, .regular ⟨.polynomial 14,[35, 568, 2, 571, 537],⟨areaIndex (4,6,8),true,(244623/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[615, 35, 10, 597, 542],⟨areaIndex (0,2,9),true,(13307/125000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 588, 618, 5, 610, 547],⟨areaIndex (0,2,6),true,(35613/200000)⟩⟩,
   .regular ⟨.polynomial 22,[583, 16, 578, 598, 38, 596, 551],⟨areaIndex (4,7,8),true,(32893/200000)⟩⟩, .regular ⟨.polynomial 73,[50, 17, 579, 598, 37, 597, 552],⟨areaIndex (5,7,8),true,(90743/500000)⟩⟩,
   .regular ⟨.polynomial 23,[560, 600, 47, 49, 33, 598, 548],⟨areaIndex (4,6,7),true,(87079/500000)⟩⟩, .regular ⟨.polynomial 24,[561, 600, 563, 50, 33, 599, 549],⟨areaIndex (5,6,7),true,(87821/500000)⟩⟩,
   .regular ⟨.polynomial 69,[580, 18, 613, 52, 12, 587, 560],⟨areaIndex (2,5,7),true,(118019/1000000)⟩⟩, .regular ⟨.polynomial 27,[618, 583, 579, 19, 22, 588, 14],⟨areaIndex (2,3,7),true,(38669/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(38669/250000)⟩, ⟨areaIndex (2,5,7),true,(118019/1000000)⟩, ⟨areaIndex (5,6,7),true,(87821/500000)⟩,
   ⟨areaIndex (4,6,7),true,(87079/500000)⟩, ⟨areaIndex (5,7,8),true,(90743/500000)⟩, ⟨areaIndex (4,7,8),true,(32893/200000)⟩,
   ⟨areaIndex (0,2,6),true,(35613/200000)⟩, ⟨areaIndex (0,2,9),true,(13307/125000)⟩, ⟨areaIndex (4,6,8),true,(244623/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(13147/100000)⟩, ⟨areaIndex (3,5,9),true,(344649/1000000)⟩, ⟨areaIndex (2,6,8),true,(83053/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 29,[628, 36, 617, 16, 625, 10, 558],⟨areaIndex (1,3,6),true,(187397/1000000)⟩⟩, .regular ⟨.polynomial 31,[622, 565, 44, 29, 8, 4, 561],⟨areaIndex (2,6,7),true,(114163/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[621, 568, 584, 52, 617, 26, 563],⟨areaIndex (4,7,9),true,(105181/1000000)⟩⟩, .regular ⟨.polynomial 34,[607, 567, 603, 27, 2, 0, 51],⟨areaIndex (1,7,9),true,(169091/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[566, 621, 13],⟨areaIndex (3,4,6),false,(598563/1000000)⟩⟩, .regular ⟨.polynomial 67,[605, 38, 8],⟨areaIndex (1,4,7),true,(100653/250000)⟩⟩,
   .regular ⟨.polynomial 40,[595, 590, 11],⟨areaIndex (2,4,8),true,(70093/200000)⟩⟩, .regular ⟨.polynomial 75,[8, 591, 11],⟨areaIndex (2,5,8),true,(78501/200000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 592, 35],⟨areaIndex (2,6,8),true,(166109/500000)⟩⟩, .regular ⟨.polynomial 43,[589, 586, 17],⟨areaIndex (3,4,6),true,(430623/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 7, 574],⟨areaIndex (4,6,9),true,(372339/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 577, 575],⟨areaIndex (5,6,9),true,(180821/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(180821/500000)⟩, ⟨areaIndex (4,6,9),true,(372339/1000000)⟩, ⟨areaIndex (3,4,6),true,(430623/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(166109/500000)⟩, ⟨areaIndex (2,5,8),true,(78501/200000)⟩, ⟨areaIndex (2,4,8),true,(70093/200000)⟩,
   ⟨areaIndex (1,4,7),true,(100653/250000)⟩, ⟨areaIndex (3,4,6),false,(598563/1000000)⟩, ⟨areaIndex (1,7,9),true,(169091/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(105181/1000000)⟩, ⟨areaIndex (2,6,7),true,(114163/1000000)⟩, ⟨areaIndex (1,3,6),true,(187397/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[574, 2, 21, 629, 161, 614, 6],⟨areaIndex (1,6,7),true,(4233/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[42, 16, 41, 22, 636, 30, 9],⟨areaIndex (1,6,9),true,(55983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[571, 14, 616, 33, 639, 20, 631],⟨areaIndex (0,6,7),true,(104399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[572, 15, 617, 34, 611, 6, 592],⟨areaIndex (6,7,8),true,(1954/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[570, 6, 616, 15, 570],⟨areaIndex (1,3,6),false,(37039/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[12, 25, 594, 597, 636, 634],⟨areaIndex (0,3,8),true,(122277/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 582],⟨areaIndex (0,4,9),true,(704249/1000000)⟩⟩, .regular ⟨.polynomial 49,[4, 583],⟨areaIndex (0,5,9),true,(704249/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[582, 2, 600],⟨areaIndex (0,4,8),false,(151939/250000)⟩⟩, .regular ⟨.polynomial 53,[19, 605, 5],⟨areaIndex (2,6,8),true,(332219/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[637, 590, 3, 594, 1],⟨areaIndex (4,5,9),true,(30499/250000)⟩⟩, .regular ⟨.polynomial 66,[648, 13, 640, 623, 6],⟨areaIndex (0,4,6),true,(65737/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(65737/500000)⟩, ⟨areaIndex (4,5,9),true,(30499/250000)⟩, ⟨areaIndex (2,6,8),true,(332219/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(151939/250000)⟩, ⟨areaIndex (0,5,9),true,(704249/1000000)⟩, ⟨areaIndex (0,4,9),true,(704249/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(122277/1000000)⟩, ⟨areaIndex (1,3,6),false,(37039/100000)⟩, ⟨areaIndex (6,7,8),true,(1954/15625)⟩,
   ⟨areaIndex (0,6,7),true,(104399/1000000)⟩, ⟨areaIndex (1,6,9),true,(55983/250000)⟩, ⟨areaIndex (1,6,7),true,(4233/31250)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 14,[17, 601, 2, 604, 570],⟨areaIndex (4,6,8),true,(122313/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 602, 3, 604, 571],⟨areaIndex (5,6,8),true,(25969/100000)⟩⟩,
   .regular ⟨.polynomial 23,[590, 630, 23, 25, 15, 628, 578],⟨areaIndex (4,6,7),true,(174163/1000000)⟩⟩, .regular ⟨.polynomial 24,[591, 630, 593, 26, 15, 629, 579],⟨areaIndex (5,6,7),true,(43911/250000)⟩⟩,
   .regular ⟨.polynomial 76,[643, 14, 5, 653, 8, 628, 588],⟨areaIndex (1,5,6),true,(27743/250000)⟩⟩, .regular ⟨.polynomial 67,[629, 16, 2],⟨areaIndex (1,4,7),true,(402619/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 17, 2],⟨areaIndex (1,5,7),true,(52759/125000)⟩⟩, .regular ⟨.polynomial 43,[611, 608, 6],⟨areaIndex (3,4,6),true,(215313/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 598, 596],⟨areaIndex (5,6,9),true,(90411/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[595, 1, 9, 650, 182, 635, 3],⟨areaIndex (1,6,7),true,(135457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[596, 2, 10, 651, 595, 616],⟨areaIndex (3,5,6),false,(627633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[0, 9, 612, 614, 637, 4, 1],⟨areaIndex (1,7,8),true,(148051/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(148051/1000000)⟩, ⟨areaIndex (3,5,6),false,(627633/1000000)⟩, ⟨areaIndex (1,6,7),true,(135457/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(90411/250000)⟩, ⟨areaIndex (3,4,6),true,(215313/500000)⟩, ⟨areaIndex (1,5,7),true,(52759/125000)⟩,
   ⟨areaIndex (1,4,7),true,(402619/1000000)⟩, ⟨areaIndex (1,5,6),true,(27743/250000)⟩, ⟨areaIndex (5,6,7),true,(43911/250000)⟩,
   ⟨areaIndex (4,6,7),true,(174163/1000000)⟩, ⟨areaIndex (5,6,8),true,(25969/100000)⟩, ⟨areaIndex (4,6,8),true,(122313/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(77559/100000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(148051/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(90411/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpmStage2
