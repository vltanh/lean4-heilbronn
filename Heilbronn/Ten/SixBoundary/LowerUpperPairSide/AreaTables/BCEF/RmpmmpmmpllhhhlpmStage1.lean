module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHLpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((23981/200000),(937353/4000000)), ((105987/1000000),(266491/1000000)), ((1382651/2000000),(881577/1000000)), ((131659/200000),(907/1000)), ((105987/1000000),(266491/1000000)), ((16483/20000),(199473/200000)), ((198987/1000000),(461269/1000000)), ((320037/1000000),(253087/500000)), ((127101/250000),(7499/10000)), ((73383/250000),(523239/1000000)), ((352143/500000),(824389/1000000)), ((2581/4000),(416869/500000)), ((850021/1000000),(1)), ((23981/200000),(680741/2000000))]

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
   ⟨areaIndex (3,4,6),false,(599246761519/1000000000000)⟩, ⟨areaIndex (2,5,6),false,(398654117001/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(621082450313/1000000000000)⟩,
   ⟨areaIndex (2,3,8),false,(129768346087/500000000000)⟩, ⟨areaIndex (2,3,6),false,(339525886801/500000000000)⟩, ⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩,
   ⟨areaIndex (1,5,9),false,(1855464247857/2000000000000)⟩, ⟨areaIndex (1,4,9),false,(894013/1000000)⟩, ⟨areaIndex (1,4,7),false,(643913/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140734632447/200000000000)⟩, ⟨areaIndex (1,3,5),false,(197557496949/200000000000)⟩, ⟨areaIndex (1,3,4),false,(894013/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(32331942771/50000000000)⟩, ⟨areaIndex (1,2,4),false,(77559/100000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(43873/50000)⟩, ⟨areaIndex (0,5,7),false,(329003627/500000000)⟩, ⟨areaIndex (0,4,9),false,(176019/200000)⟩,
   ⟨areaIndex (0,3,5),false,(43873/50000)⟩, ⟨areaIndex (0,3,4),false,(82303265907/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,9),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(14709705817/100000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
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
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(1280485219749/8000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(4433266402019/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(98421547189/200000000000)⟩, ⟨areaIndex (0,1,9),true,(20384353601/200000000000)⟩,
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
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (621082450313/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (339525886801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (643913/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 8]), ((-1),[0, 8])] (329003627/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[6, 11]), ((1),[6]), ((1),[4, 11]), ((1),[7, 10]), ((-1),[4, 7]), ((-1),[10])] (14709705817/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (1280485219749/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20384353601/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation77 : Relation := .affine (2,3,6,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,5,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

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
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 76, 40],⟨areaIndex (0,4,8),false,(637033/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 63, 53],⟨areaIndex (1,2,3),true,(155351/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 39, 33],⟨areaIndex (3,4,6),true,(333097/1000000)⟩⟩, .regular ⟨.polynomial 3,[75, 71, 73, 72, 22],⟨areaIndex (0,6,9),true,(57337/500000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 48, 55, 53, 9],⟨areaIndex (2,3,7),true,(29461/250000)⟩⟩, .regular ⟨.polynomial 5,[93, 2, 82, 69, 27],⟨areaIndex (1,3,6),true,(77253/500000)⟩⟩,
   .regular ⟨.polynomial 6,[94, 47, 85, 68, 20],⟨areaIndex (0,3,7),true,(6371/50000)⟩⟩, .regular ⟨.polynomial 7,[86, 44, 84, 47, 10],⟨areaIndex (0,3,8),true,(61069/500000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 45, 2, 48, 11],⟨areaIndex (1,3,8),true,(27563/200000)⟩⟩, .regular ⟨.polynomial 9,[64, 46, 62, 49, 15],⟨areaIndex (3,4,6),true,(69731/200000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 45, 5, 50, 16],⟨areaIndex (3,4,7),true,(72727/250000)⟩⟩, .regular ⟨.polynomial 11,[65, 48, 64, 50, 17],⟨areaIndex (3,5,6),true,(69731/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(69731/200000)⟩, ⟨areaIndex (3,4,7),true,(72727/250000)⟩, ⟨areaIndex (3,4,6),true,(69731/200000)⟩,
   ⟨areaIndex (1,3,8),true,(27563/200000)⟩, ⟨areaIndex (0,3,8),true,(61069/500000)⟩, ⟨areaIndex (0,3,7),true,(6371/50000)⟩,
   ⟨areaIndex (1,3,6),true,(77253/500000)⟩, ⟨areaIndex (2,3,7),true,(29461/250000)⟩, ⟨areaIndex (0,6,9),true,(57337/500000)⟩,
   ⟨areaIndex (3,4,6),true,(333097/1000000)⟩, ⟨areaIndex (1,2,3),true,(155351/500000)⟩, ⟨areaIndex (0,4,8),false,(637033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[99, 2, 91, 72, 26],⟨areaIndex (0,4,6),true,(113527/1000000)⟩⟩, .regular ⟨.polynomial 13,[94, 55, 88, 68, 35],⟨areaIndex (2,4,5),true,(141037/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 51, 59, 54, 20],⟨areaIndex (4,6,8),true,(49987/250000)⟩⟩, .regular ⟨.polynomial 15,[61, 52, 60, 54, 21],⟨areaIndex (5,6,8),true,(60111/250000)⟩⟩,
   .regular ⟨.polynomial 16,[99, 63, 89, 81, 26],⟨areaIndex (0,2,9),true,(13/125)⟩⟩, .regular ⟨.polynomial 17,[87, 41, 13, 43, 17],⟨areaIndex (0,7,9),true,(137591/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 42, 54, 44, 18],⟨areaIndex (3,7,9),true,(101563/1000000)⟩⟩, .regular ⟨.polynomial 19,[80, 96, 52, 107, 79, 97, 41],⟨areaIndex (1,5,6),true,(13799/125000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 7, 75, 105, 87, 97, 34],⟨areaIndex (0,2,6),true,(155841/1000000)⟩⟩, .regular ⟨.polynomial 21,[85, 3, 10, 104, 83, 94, 32],⟨areaIndex (0,3,9),true,(37877/125000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 13, 66, 86, 70, 84, 39],⟨areaIndex (4,7,8),true,(3083/20000)⟩⟩, .regular ⟨.polynomial 23,[47, 87, 52, 17, 53, 85, 35],⟨areaIndex (4,6,7),true,(38559/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(38559/250000)⟩, ⟨areaIndex (4,7,8),true,(3083/20000)⟩, ⟨areaIndex (0,3,9),true,(37877/125000)⟩,
   ⟨areaIndex (0,2,6),true,(155841/1000000)⟩, ⟨areaIndex (1,5,6),true,(13799/125000)⟩, ⟨areaIndex (3,7,9),true,(101563/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(137591/1000000)⟩, ⟨areaIndex (0,2,9),true,(13/125)⟩, ⟨areaIndex (5,6,8),true,(60111/250000)⟩,
   ⟨areaIndex (4,6,8),true,(49987/250000)⟩, ⟨areaIndex (2,4,5),true,(141037/1000000)⟩, ⟨areaIndex (0,4,6),true,(113527/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48, 87, 50, 18, 51, 86, 36],⟨areaIndex (5,6,7),true,(80187/500000)⟩⟩, .regular ⟨.polynomial 25,[103, 85, 13, 112, 102, 86, 39],⟨areaIndex (0,5,6),true,(15569/125000)⟩⟩,
   .regular ⟨.polynomial 26,[103, 84, 62, 113, 4, 86, 40],⟨areaIndex (0,6,9),true,(13679/100000)⟩⟩, .regular ⟨.polynomial 27,[106, 71, 67, 107, 19, 76, 26],⟨areaIndex (2,3,7),true,(71257/500000)⟩⟩,
   .regular ⟨.polynomial 28,[116, 61, 106, 88, 114, 18, 41],⟨areaIndex (0,4,6),true,(114827/1000000)⟩⟩, .regular ⟨.polynomial 29,[117, 56, 106, 86, 114, 67, 47],⟨areaIndex (1,3,6),true,(511/3125)⟩⟩,
   .regular ⟨.polynomial 30,[117, 54, 88, 99, 113, 6, 50],⟨areaIndex (1,6,7),true,(25599/250000)⟩⟩, .regular ⟨.polynomial 31,[112, 55, 78, 100, 14, 7, 51],⟨areaIndex (2,6,7),true,(53133/500000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 58, 74, 14, 107, 13, 53],⟨areaIndex (4,7,9),true,(49451/500000)⟩⟩, .regular ⟨.polynomial 33,[112, 57, 4, 14, 110, 0, 36],⟨areaIndex (0,7,9),true,(28503/200000)⟩⟩,
   .regular ⟨.polynomial 34,[98, 58, 94, 15, 4, 1, 37],⟨areaIndex (1,7,9),true,(78293/500000)⟩⟩, .regular ⟨.polynomial 35,[57, 27, 75],⟨areaIndex (0,4,8),false,(121579/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(121579/200000)⟩, ⟨areaIndex (1,7,9),true,(78293/500000)⟩, ⟨areaIndex (0,7,9),true,(28503/200000)⟩,
   ⟨areaIndex (4,7,9),true,(49451/500000)⟩, ⟨areaIndex (2,6,7),true,(53133/500000)⟩, ⟨areaIndex (1,6,7),true,(25599/250000)⟩,
   ⟨areaIndex (1,3,6),true,(511/3125)⟩, ⟨areaIndex (0,4,6),true,(114827/1000000)⟩, ⟨areaIndex (2,3,7),true,(71257/500000)⟩,
   ⟨areaIndex (0,6,9),true,(13679/100000)⟩, ⟨areaIndex (0,5,6),true,(15569/125000)⟩, ⟨areaIndex (5,6,7),true,(80187/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[7, 105, 12],⟨areaIndex (0,4,7),true,(362063/1000000)⟩⟩, .regular ⟨.polynomial 37,[103, 99, 9],⟨areaIndex (1,2,3),true,(45027/125000)⟩⟩,
   .regular ⟨.polynomial 38,[100, 3, 19],⟨areaIndex (1,3,9),true,(351149/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 8, 14],⟨areaIndex (1,5,7),true,(186581/500000)⟩⟩,
   .regular ⟨.polynomial 40,[89, 84, 17],⟨areaIndex (2,4,8),true,(6803/20000)⟩⟩, .regular ⟨.polynomial 41,[90, 84, 8],⟨areaIndex (2,4,9),true,(142451/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 86, 67],⟨areaIndex (2,6,8),true,(146133/500000)⟩⟩, .regular ⟨.polynomial 43,[83, 80, 28],⟨areaIndex (3,4,6),true,(96487/250000)⟩⟩,
   .regular ⟨.polynomial 44,[84, 79, 21],⟨areaIndex (3,4,7),true,(6803/20000)⟩⟩, .regular ⟨.polynomial 45,[84, 82, 29],⟨areaIndex (3,5,6),true,(106611/250000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 13, 70],⟨areaIndex (4,6,9),true,(173069/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 73, 71],⟨areaIndex (5,6,9),true,(173187/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(173187/500000)⟩, ⟨areaIndex (4,6,9),true,(173069/500000)⟩, ⟨areaIndex (3,5,6),true,(106611/250000)⟩,
   ⟨areaIndex (3,4,7),true,(6803/20000)⟩, ⟨areaIndex (3,4,6),true,(96487/250000)⟩, ⟨areaIndex (2,6,8),true,(146133/500000)⟩,
   ⟨areaIndex (2,4,9),true,(142451/500000)⟩, ⟨areaIndex (2,4,8),true,(6803/20000)⟩, ⟨areaIndex (1,5,7),true,(186581/500000)⟩,
   ⟨areaIndex (1,3,9),true,(351149/1000000)⟩, ⟨areaIndex (1,2,3),true,(45027/125000)⟩, ⟨areaIndex (0,4,7),true,(362063/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[70, 4, 19, 125, 137, 10, 115],⟨areaIndex (1,2,6),true,(167777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,9, false⟩,[71, 5, 20, 126, 132, 10, 107],⟨areaIndex (1,6,9),true,(50899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[72, 90, 124, 42, 137, 64],⟨areaIndex (1,4,8),false,(129669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[73, 91, 125, 43, 133, 106],⟨areaIndex (2,3,8),true,(39649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,5, false⟩,[73, 6, 26, 129, 73],⟨areaIndex (0,5,6),false,(5594/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,3, false⟩,[74, 7, 27, 130, 141, 116],⟨areaIndex (1,3,6),true,(168671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[75, 8, 28, 131, 138, 116, 14],⟨areaIndex (1,6,7),true,(122693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[76, 94, 126, 47, 139, 117, 15],⟨areaIndex (1,7,8),true,(131997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[77, 95, 127, 48, 137, 64, 42],⟨areaIndex (2,4,8),false,(277681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[77, 24, 23, 20, 146, 124, 122],⟨areaIndex (1,2,7),true,(73367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[76, 10, 31, 32, 132, 90, 86],⟨areaIndex (4,6,8),true,(103049/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[76, 31, 121, 1, 144, 38, 136],⟨areaIndex (0,6,7),true,(101421/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(101421/1000000)⟩, ⟨areaIndex (4,6,8),true,(103049/500000)⟩, ⟨areaIndex (1,2,7),true,(73367/500000)⟩,
   ⟨areaIndex (2,4,8),false,(277681/500000)⟩, ⟨areaIndex (1,7,8),true,(131997/1000000)⟩, ⟨areaIndex (1,6,7),true,(122693/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(168671/1000000)⟩, ⟨areaIndex (0,5,6),false,(5594/15625)⟩, ⟨areaIndex (2,3,8),true,(39649/250000)⟩,
   ⟨areaIndex (1,4,8),false,(129669/200000)⟩, ⟨areaIndex (1,6,9),true,(50899/250000)⟩, ⟨areaIndex (1,2,6),true,(167777/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[77, 32, 122, 2, 116, 17, 97],⟨areaIndex (6,7,8),true,(59851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[76, 105, 5, 3, 22, 111, 95],⟨areaIndex (3,7,9),true,(130127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[76, 18, 122, 8, 148, 140, 137],⟨areaIndex (0,5,6),true,(155519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[12, 4, 119, 123, 78, 6],⟨areaIndex (2,6,8),false,(540791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[13, 5, 120, 124, 126, 19, 99],⟨areaIndex (3,6,7),true,(128451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[75, 18, 15, 125, 77, 67],⟨areaIndex (3,6,9),false,(628271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[75, 18, 16, 46, 125, 98, 94],⟨areaIndex (4,6,8),true,(221731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 44, 111, 116, 122, 15],⟨areaIndex (2,3,7),true,(71387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[2, 92, 6, 3, 156, 153, 151],⟨areaIndex (0,1,7),true,(107253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[70, 93, 36, 45, 150, 48, 52],⟨areaIndex (0,2,7),true,(188189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[71, 94, 37, 46, 137, 21, 135],⟨areaIndex (1,2,7),true,(80769/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,5, false⟩,[71, 95, 97, 46, 18, 89],⟨areaIndex (0,5,7),false,(127957/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(127957/200000)⟩, ⟨areaIndex (1,2,7),true,(80769/500000)⟩, ⟨areaIndex (0,2,7),true,(188189/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(107253/1000000)⟩, ⟨areaIndex (2,3,7),true,(71387/500000)⟩, ⟨areaIndex (4,6,8),true,(221731/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(628271/1000000)⟩, ⟨areaIndex (3,6,7),true,(128451/1000000)⟩, ⟨areaIndex (2,6,8),false,(540791/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(155519/1000000)⟩, ⟨areaIndex (3,7,9),true,(130127/1000000)⟩, ⟨areaIndex (6,7,8),true,(59851/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[12, 96],⟨areaIndex (0,4,9),true,(701271/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 97],⟨areaIndex (0,5,9),true,(701271/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 98],⟨areaIndex (1,5,9),true,(722543/1000000)⟩⟩, .regular ⟨.polynomial 51,[96, 152, 12],⟨areaIndex (3,5,6),false,(628941/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[69, 42, 14],⟨areaIndex (0,3,9),true,(200031/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 139, 9],⟨areaIndex (1,2,3),true,(6208/15625)⟩⟩,
   .regular ⟨.polynomial 53,[46, 122, 17],⟨areaIndex (2,6,8),true,(39871/125000)⟩⟩, .regular ⟨.polynomial 2,[119, 116, 12],⟨areaIndex (3,4,6),true,(407731/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 18, 104],⟨areaIndex (3,6,9),true,(175789/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 105, 104],⟨areaIndex (6,8,9),true,(152851/500000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 48, 8, 22, 10],⟨areaIndex (0,6,9),true,(14581/100000)⟩⟩, .regular ⟨.polynomial 5,[171, 3, 160, 147, 105],⟨areaIndex (1,3,6),true,(170553/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(170553/1000000)⟩, ⟨areaIndex (0,6,9),true,(14581/100000)⟩, ⟨areaIndex (6,8,9),true,(152851/500000)⟩,
   ⟨areaIndex (3,6,9),true,(175789/500000)⟩, ⟨areaIndex (3,4,6),true,(407731/1000000)⟩, ⟨areaIndex (2,6,8),true,(39871/125000)⟩,
   ⟨areaIndex (1,2,3),true,(6208/15625)⟩, ⟨areaIndex (0,3,9),true,(200031/500000)⟩, ⟨areaIndex (3,5,6),false,(628941/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(722543/1000000)⟩, ⟨areaIndex (0,5,9),true,(701271/1000000)⟩, ⟨areaIndex (0,4,9),true,(701271/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[172, 39, 163, 146, 98],⟨areaIndex (0,3,7),true,(5581/40000)⟩⟩, .regular ⟨.polynomial 56,[148, 122, 1, 124, 9],⟨areaIndex (1,3,8),true,(35137/250000)⟩⟩,
   .regular ⟨.polynomial 57,[125, 5, 124, 123, 10],⟨areaIndex (3,8,9),true,(98997/1000000)⟩⟩, .regular ⟨.polynomial 12,[174, 7, 166, 147, 101],⟨areaIndex (0,4,6),true,(12053/100000)⟩⟩,
   .regular ⟨.polynomial 58,[163, 116, 15, 120, 52],⟨areaIndex (4,5,9),true,(121513/1000000)⟩⟩, .regular ⟨.polynomial 14,[48, 126, 10, 129, 95],⟨areaIndex (4,6,8),true,(118091/500000)⟩⟩,
   .regular ⟨.polynomial 15,[136, 127, 11, 129, 96],⟨areaIndex (5,6,8),true,(127383/500000)⟩⟩, .regular ⟨.polynomial 16,[174, 49, 18, 156, 101],⟨areaIndex (0,2,9),true,(10543/100000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 116, 9, 118, 92],⟨areaIndex (0,7,9),true,(72063/500000)⟩⟩, .regular ⟨.polynomial 59,[125, 16, 121, 171, 4, 85, 115],⟨areaIndex (5,8,9),true,(141657/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 6, 149, 179, 161, 171, 108],⟨areaIndex (0,2,6),true,(5311/31250)⟩⟩, .regular ⟨.polynomial 22,[144, 9, 139, 159, 54, 157, 112],⟨areaIndex (4,7,8),true,(16271/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(16271/100000)⟩, ⟨areaIndex (0,2,6),true,(5311/31250)⟩, ⟨areaIndex (5,8,9),true,(141657/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(72063/500000)⟩, ⟨areaIndex (0,2,9),true,(10543/100000)⟩, ⟨areaIndex (5,6,8),true,(127383/500000)⟩,
   ⟨areaIndex (4,6,8),true,(118091/500000)⟩, ⟨areaIndex (4,5,9),true,(121513/1000000)⟩, ⟨areaIndex (0,4,6),true,(12053/100000)⟩,
   ⟨areaIndex (3,8,9),true,(98997/1000000)⟩, ⟨areaIndex (1,3,8),true,(35137/250000)⟩, ⟨areaIndex (0,3,7),true,(5581/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[120, 160, 63, 12, 49, 158, 108],⟨areaIndex (4,6,7),true,(166661/1000000)⟩⟩, .regular ⟨.polynomial 24,[121, 160, 123, 13, 49, 159, 109],⟨areaIndex (5,6,7),true,(857/5000)⟩⟩,
   .regular ⟨.polynomial 27,[177, 142, 138, 28, 90, 147, 62],⟨areaIndex (2,3,7),true,(9603/62500)⟩⟩, .regular ⟨.polynomial 29,[187, 51, 176, 24, 184, 137, 117],⟨areaIndex (1,3,6),true,(180133/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[187, 52, 160, 26, 185, 11, 109],⟨areaIndex (0,4,6),true,(2441/20000)⟩⟩, .regular ⟨.polynomial 31,[182, 125, 59, 41, 9, 4, 121],⟨areaIndex (2,6,7),true,(55677/500000)⟩⟩,
   .regular ⟨.polynomial 32,[181, 128, 144, 9, 177, 40, 123],⟨areaIndex (4,7,9),true,(51311/500000)⟩⟩, .regular ⟨.polynomial 33,[182, 127, 2, 41, 180, 0, 106],⟨areaIndex (0,7,9),true,(75067/500000)⟩⟩,
   .regular ⟨.polynomial 34,[168, 128, 164, 42, 4, 1, 107],⟨areaIndex (1,7,9),true,(164879/1000000)⟩⟩, .regular ⟨.polynomial 37,[34, 167, 6],⟨areaIndex (1,2,3),true,(204093/500000)⟩⟩,
   .regular ⟨.polynomial 38,[168, 1, 44],⟨areaIndex (1,3,9),true,(194003/500000)⟩⟩, .regular ⟨.polynomial 39,[87, 52, 9],⟨areaIndex (1,5,7),true,(80897/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(80897/200000)⟩, ⟨areaIndex (1,3,9),true,(194003/500000)⟩, ⟨areaIndex (1,2,3),true,(204093/500000)⟩,
   ⟨areaIndex (1,7,9),true,(164879/1000000)⟩, ⟨areaIndex (0,7,9),true,(75067/500000)⟩, ⟨areaIndex (4,7,9),true,(51311/500000)⟩,
   ⟨areaIndex (2,6,7),true,(55677/500000)⟩, ⟨areaIndex (0,4,6),true,(2441/20000)⟩, ⟨areaIndex (1,3,6),true,(180133/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9603/62500)⟩, ⟨areaIndex (5,6,7),true,(857/5000)⟩, ⟨areaIndex (4,6,7),true,(166661/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[157, 152, 12],⟨areaIndex (2,4,8),true,(34871/100000)⟩⟩, .regular ⟨.polynomial 41,[158, 152, 6],⟨areaIndex (2,4,9),true,(144311/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 154, 49],⟨areaIndex (2,6,8),true,(40507/125000)⟩⟩, .regular ⟨.polynomial 43,[151, 148, 21],⟨areaIndex (3,4,6),true,(211091/500000)⟩⟩,
   .regular ⟨.polynomial 44,[152, 147, 16],⟨areaIndex (3,4,7),true,(34871/100000)⟩⟩, .regular ⟨.polynomial 45,[152, 150, 22],⟨areaIndex (3,5,6),true,(220383/500000)⟩⟩,
   .regular ⟨.polynomial 61,[153, 27, 20],⟨areaIndex (3,5,9),true,(166827/500000)⟩⟩, .regular ⟨.polynomial 46,[18, 12, 139],⟨areaIndex (4,6,9),true,(362283/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 142, 140],⟨areaIndex (5,6,9),true,(1787/5000)⟩⟩, .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 60] ⟨areaIndex (2,4,6),true,(148133/1000000)⟩,
   .support 63 ⟨areaIndex (6,8,9), areaIndex (5,6,9), areaIndex (5,8,9), (1023/1000)⟩ [36, 118] ⟨areaIndex (5,8,9),true,(142363/1000000)⟩, .regular ⟨.polynomial 64,[13],⟨areaIndex (1,2,5),true,(204093/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(204093/500000)⟩, ⟨areaIndex (5,8,9),true,(142363/1000000)⟩, ⟨areaIndex (2,4,6),true,(148133/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(1787/5000)⟩, ⟨areaIndex (4,6,9),true,(362283/1000000)⟩, ⟨areaIndex (3,5,9),true,(166827/500000)⟩,
   ⟨areaIndex (3,5,6),true,(220383/500000)⟩, ⟨areaIndex (3,4,7),true,(34871/100000)⟩, ⟨areaIndex (3,4,6),true,(211091/500000)⟩,
   ⟨areaIndex (2,6,8),true,(40507/125000)⟩, ⟨areaIndex (2,4,9),true,(144311/500000)⟩, ⟨areaIndex (2,4,8),true,(34871/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[141, 6, 57, 197, 209, 14, 0],⟨areaIndex (1,2,6),true,(45567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[142, 7, 58, 198, 52, 183, 13],⟨areaIndex (1,6,7),true,(133173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[143, 8, 59, 199, 205, 15, 47],⟨areaIndex (1,6,9),true,(54601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[140, 24, 185, 52, 208, 28, 200],⟨areaIndex (0,6,7),true,(6457/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[141, 25, 186, 53, 180, 13, 161],⟨areaIndex (6,7,8),true,(61981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[139, 13, 185, 25, 139],⟨areaIndex (1,3,6),false,(378831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[75, 36, 182, 186, 188, 13, 161],⟨areaIndex (3,6,7),true,(129679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[137, 11, 4, 187, 213, 202, 53],⟨areaIndex (0,5,6),true,(6251/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[138, 12, 5, 188, 140, 130],⟨areaIndex (3,6,9),false,(628111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[65, 4, 173, 27, 179, 48, 42],⟨areaIndex (3,7,9),true,(69351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[54, 39, 167, 169, 138, 116, 12],⟨areaIndex (2,4,8),false,(274263/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[55, 40, 168, 170, 138, 135],⟨areaIndex (2,6,8),false,(537181/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(537181/1000000)⟩, ⟨areaIndex (2,4,8),false,(274263/500000)⟩, ⟨areaIndex (3,7,9),true,(69351/500000)⟩,
   ⟨areaIndex (3,6,9),false,(628111/1000000)⟩, ⟨areaIndex (0,5,6),true,(6251/40000)⟩, ⟨areaIndex (3,6,7),true,(129679/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(378831/1000000)⟩, ⟨areaIndex (6,7,8),true,(61981/500000)⟩, ⟨areaIndex (0,6,7),true,(6457/62500)⟩,
   ⟨areaIndex (1,6,9),true,(54601/250000)⟩, ⟨areaIndex (1,6,7),true,(133173/1000000)⟩, ⟨areaIndex (1,2,6),true,(45567/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[56, 41, 169, 171, 17, 51],⟨areaIndex (3,8,9),true,(101323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[4, 157, 3, 6, 221, 218, 216],⟨areaIndex (0,1,7),true,(53637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[135, 158, 31, 37, 215, 39, 42],⟨areaIndex (0,2,7),true,(96029/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[136, 159, 32, 38, 202, 14, 200],⟨areaIndex (1,2,7),true,(164701/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 160],⟨areaIndex (0,4,9),true,(351581/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 161],⟨areaIndex (0,5,9),true,(351581/500000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 162],⟨areaIndex (1,5,9),true,(733023/1000000)⟩⟩, .regular ⟨.polynomial 51,[160, 216, 11],⟨areaIndex (3,5,6),false,(125637/200000)⟩⟩,
   .regular ⟨.polynomial 52,[55, 36, 10],⟨areaIndex (0,3,9),true,(428361/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 203, 42],⟨areaIndex (1,2,3),true,(411349/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 186, 17],⟨areaIndex (2,6,8),true,(82079/250000)⟩⟩, .regular ⟨.polynomial 65,[182, 10, 24],⟨areaIndex (3,5,9),true,(168343/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(168343/500000)⟩, ⟨areaIndex (2,6,8),true,(82079/250000)⟩, ⟨areaIndex (1,2,3),true,(411349/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(428361/1000000)⟩, ⟨areaIndex (3,5,6),false,(125637/200000)⟩, ⟨areaIndex (1,5,9),true,(733023/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(351581/500000)⟩, ⟨areaIndex (0,4,9),true,(351581/500000)⟩, ⟨areaIndex (1,2,7),true,(164701/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(96029/500000)⟩, ⟨areaIndex (0,1,7),true,(53637/500000)⟩, ⟨areaIndex (3,8,9),true,(101323/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[17, 14, 168],⟨areaIndex (3,6,9),true,(361381/1000000)⟩⟩, .regular ⟨.polynomial 6,[233, 32, 224, 207, 159],⟨areaIndex (0,3,7),true,(141219/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[209, 183, 46, 185, 6],⟨areaIndex (1,3,8),true,(17767/125000)⟩⟩, .regular ⟨.polynomial 57,[186, 2, 3, 184, 7],⟨areaIndex (3,8,9),true,(20669/200000)⟩⟩,
   .regular ⟨.polynomial 58,[223, 176, 11, 180, 112],⟨areaIndex (4,5,9),true,(60901/500000)⟩⟩, .regular ⟨.polynomial 66,[234, 37, 226, 209, 23],⟨areaIndex (0,4,6),true,(126473/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 187, 7, 190, 156],⟨areaIndex (4,6,8),true,(242599/1000000)⟩⟩, .regular ⟨.polynomial 15,[197, 188, 8, 190, 157],⟨areaIndex (5,6,8),true,(64529/250000)⟩⟩,
   .regular ⟨.polynomial 16,[235, 42, 15, 217, 162],⟨areaIndex (0,2,9),true,(2121/20000)⟩⟩, .regular ⟨.polynomial 59,[185, 12, 181, 231, 4, 145, 175],⟨areaIndex (5,8,9),true,(72449/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 4, 209, 239, 221, 231, 168],⟨areaIndex (0,2,6),true,(174579/1000000)⟩⟩, .regular ⟨.polynomial 22,[204, 8, 199, 219, 46, 217, 172],⟨areaIndex (4,7,8),true,(16407/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(16407/100000)⟩, ⟨areaIndex (0,2,6),true,(174579/1000000)⟩, ⟨areaIndex (5,8,9),true,(72449/500000)⟩,
   ⟨areaIndex (0,2,9),true,(2121/20000)⟩, ⟨areaIndex (5,6,8),true,(64529/250000)⟩, ⟨areaIndex (4,6,8),true,(242599/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(126473/1000000)⟩, ⟨areaIndex (4,5,9),true,(60901/500000)⟩, ⟨areaIndex (3,8,9),true,(20669/200000)⟩,
   ⟨areaIndex (1,3,8),true,(17767/125000)⟩, ⟨areaIndex (0,3,7),true,(141219/1000000)⟩, ⟨areaIndex (3,6,9),true,(361381/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[180, 220, 53, 56, 40, 218, 168],⟨areaIndex (4,6,7),true,(85547/500000)⟩⟩, .regular ⟨.polynomial 24,[181, 220, 183, 57, 40, 219, 169],⟨areaIndex (5,6,7),true,(174123/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[237, 202, 198, 23, 150, 207, 122],⟨areaIndex (2,3,7),true,(482/3125)⟩⟩, .regular ⟨.polynomial 29,[247, 42, 236, 20, 244, 15, 177],⟨areaIndex (1,3,6),true,(11591/62500)⟩⟩,
   .regular ⟨.polynomial 31,[241, 184, 50, 36, 7, 3, 180],⟨areaIndex (2,6,7),true,(22611/200000)⟩⟩, .regular ⟨.polynomial 32,[240, 187, 203, 57, 236, 31, 182],⟨areaIndex (4,7,9),true,(13021/125000)⟩⟩,
   .regular ⟨.polynomial 33,[241, 186, 12, 32, 239, 0, 165],⟨areaIndex (0,7,9),true,(30629/200000)⟩⟩, .regular ⟨.polynomial 34,[227, 187, 223, 33, 3, 1, 166],⟨areaIndex (1,7,9),true,(419/2500)⟩⟩,
   .regular ⟨.polynomial 37,[28, 226, 5],⟨areaIndex (1,2,3),true,(411941/1000000)⟩⟩, .regular ⟨.polynomial 38,[227, 1, 35],⟨areaIndex (1,3,9),true,(199651/500000)⟩⟩,
   .regular ⟨.polynomial 67,[226, 44, 9],⟨areaIndex (1,4,7),true,(397267/1000000)⟩⟩, .regular ⟨.polynomial 40,[216, 211, 11],⟨areaIndex (2,4,8),true,(35007/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(35007/100000)⟩, ⟨areaIndex (1,4,7),true,(397267/1000000)⟩, ⟨areaIndex (1,3,9),true,(199651/500000)⟩,
   ⟨areaIndex (1,2,3),true,(411941/1000000)⟩, ⟨areaIndex (1,7,9),true,(419/2500)⟩, ⟨areaIndex (0,7,9),true,(30629/200000)⟩,
   ⟨areaIndex (4,7,9),true,(13021/125000)⟩, ⟨areaIndex (2,6,7),true,(22611/200000)⟩, ⟨areaIndex (1,3,6),true,(11591/62500)⟩,
   ⟨areaIndex (2,3,7),true,(482/3125)⟩, ⟨areaIndex (5,6,7),true,(174123/1000000)⟩, ⟨areaIndex (4,6,7),true,(85547/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 41,[217, 211, 6],⟨areaIndex (2,4,9),true,(36271/125000)⟩⟩, .regular ⟨.polynomial 42,[8, 213, 44],⟨areaIndex (2,6,8),true,(330017/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[210, 207, 19],⟨areaIndex (3,4,6),true,(428599/1000000)⟩⟩, .regular ⟨.polynomial 44,[211, 206, 15],⟨areaIndex (3,4,7),true,(35007/100000)⟩⟩,
   .regular ⟨.polynomial 45,[211, 209, 20],⟨areaIndex (3,5,6),true,(111029/250000)⟩⟩, .regular ⟨.polynomial 61,[212, 25, 19],⟨areaIndex (3,5,9),true,(341243/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 12, 198],⟨areaIndex (4,6,9),true,(184131/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 201, 199],⟨areaIndex (5,6,9),true,(360123/1000000)⟩⟩,
   .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 45] ⟨areaIndex (2,4,6),true,(19133/125000)⟩, .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(411941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[200, 7, 28, 255, 44, 240, 11],⟨areaIndex (1,6,7),true,(67407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[200, 6, 51, 256, 268, 14, 1],⟨areaIndex (1,2,6),true,(91803/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(91803/500000)⟩, ⟨areaIndex (1,6,7),true,(67407/500000)⟩, ⟨areaIndex (1,2,5),true,(411941/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(19133/125000)⟩, ⟨areaIndex (5,6,9),true,(360123/1000000)⟩, ⟨areaIndex (4,6,9),true,(184131/500000)⟩,
   ⟨areaIndex (3,5,9),true,(341243/1000000)⟩, ⟨areaIndex (3,5,6),true,(111029/250000)⟩, ⟨areaIndex (3,4,7),true,(35007/100000)⟩,
   ⟨areaIndex (3,4,6),true,(428599/1000000)⟩, ⟨areaIndex (2,6,8),true,(330017/1000000)⟩, ⟨areaIndex (2,4,9),true,(36271/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[201, 7, 52, 257, 263, 14, 41],⟨areaIndex (1,6,9),true,(221773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[198, 22, 243, 45, 266, 26, 258],⟨areaIndex (0,6,7),true,(25983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[199, 23, 244, 46, 238, 12, 219],⟨areaIndex (6,7,8),true,(124761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[197, 12, 243, 23, 197],⟨areaIndex (1,3,6),false,(186207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[133, 33, 240, 244, 246, 12, 219],⟨areaIndex (3,6,7),true,(64937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[195, 10, 4, 245, 271, 260, 47],⟨areaIndex (0,5,6),true,(19559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[196, 11, 5, 246, 198, 188],⟨areaIndex (3,6,9),false,(314037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[55, 4, 231, 26, 237, 42, 39],⟨areaIndex (3,7,9),true,(3541/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[48, 36, 225, 227, 196, 174, 11],⟨areaIndex (2,4,8),false,(273723/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[49, 37, 226, 228, 196, 193],⟨areaIndex (2,6,8),false,(53701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[50, 38, 227, 229, 16, 45],⟨areaIndex (3,8,9),true,(5201/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[4, 215, 3, 6, 279, 276, 274],⟨areaIndex (0,1,7),true,(53639/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(53639/500000)⟩, ⟨areaIndex (3,8,9),true,(5201/50000)⟩, ⟨areaIndex (2,6,8),false,(53701/100000)⟩,
   ⟨areaIndex (2,4,8),false,(273723/500000)⟩, ⟨areaIndex (3,7,9),true,(3541/25000)⟩, ⟨areaIndex (3,6,9),false,(314037/500000)⟩,
   ⟨areaIndex (0,5,6),true,(19559/125000)⟩, ⟨areaIndex (3,6,7),true,(64937/500000)⟩, ⟨areaIndex (1,3,6),false,(186207/500000)⟩,
   ⟨areaIndex (6,7,8),true,(124761/1000000)⟩, ⟨areaIndex (0,6,7),true,(25983/250000)⟩, ⟨areaIndex (1,6,9),true,(221773/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[193, 216, 30, 35, 273, 37, 39],⟨areaIndex (0,2,7),true,(193501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[194, 217, 31, 36, 260, 13, 258],⟨areaIndex (1,2,7),true,(82599/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 218],⟨areaIndex (0,4,9),true,(351891/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 219],⟨areaIndex (0,5,9),true,(351891/500000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 220],⟨areaIndex (1,5,9),true,(91833/125000)⟩⟩, .regular ⟨.polynomial 51,[218, 274, 11],⟨areaIndex (3,5,6),false,(156997/250000)⟩⟩,
   .regular ⟨.polynomial 52,[52, 35, 10],⟨areaIndex (0,3,9),true,(109001/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 261, 40],⟨areaIndex (1,2,3),true,(206219/500000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 260, 23],⟨areaIndex (1,2,4),true,(42967/100000)⟩⟩, .regular ⟨.polynomial 53,[40, 245, 18],⟨areaIndex (2,6,8),true,(5169/15625)⟩⟩,
   .regular ⟨.polynomial 65,[241, 11, 48],⟨areaIndex (3,5,9),true,(170959/500000)⟩⟩, .regular ⟨.polynomial 54,[18, 15, 227],⟨areaIndex (3,6,9),true,(182257/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(182257/500000)⟩, ⟨areaIndex (3,5,9),true,(170959/500000)⟩, ⟨areaIndex (2,6,8),true,(5169/15625)⟩,
   ⟨areaIndex (1,2,4),true,(42967/100000)⟩, ⟨areaIndex (1,2,3),true,(206219/500000)⟩, ⟨areaIndex (0,3,9),true,(109001/250000)⟩,
   ⟨areaIndex (3,5,6),false,(156997/250000)⟩, ⟨areaIndex (1,5,9),true,(91833/125000)⟩, ⟨areaIndex (0,5,9),true,(351891/500000)⟩,
   ⟨areaIndex (0,4,9),true,(351891/500000)⟩, ⟨areaIndex (1,2,7),true,(82599/500000)⟩, ⟨areaIndex (0,2,7),true,(193501/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[292, 32, 283, 266, 218],⟨areaIndex (0,3,7),true,(8843/62500)⟩⟩, .regular ⟨.polynomial 56,[268, 242, 45, 244, 7],⟨areaIndex (1,3,8),true,(142969/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[245, 2, 3, 243, 8],⟨areaIndex (3,8,9),true,(13077/125000)⟩⟩, .regular ⟨.polynomial 58,[282, 235, 12, 239, 171],⟨areaIndex (4,5,9),true,(121897/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[293, 37, 285, 268, 24],⟨areaIndex (0,4,6),true,(65127/500000)⟩⟩, .regular ⟨.polynomial 14,[41, 246, 7, 249, 215],⟨areaIndex (4,6,8),true,(121991/500000)⟩⟩,
   .regular ⟨.polynomial 15,[256, 247, 8, 249, 216],⟨areaIndex (5,6,8),true,(64753/250000)⟩⟩, .regular ⟨.polynomial 16,[294, 42, 16, 276, 221],⟨areaIndex (0,2,9),true,(106291/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[244, 13, 240, 290, 4, 204, 234],⟨areaIndex (5,8,9),true,(9111/62500)⟩⟩, .regular ⟨.polynomial 20,[13, 4, 268, 298, 12, 290, 227],⟨areaIndex (0,2,6),true,(8849/50000)⟩⟩,
   .regular ⟨.polynomial 22,[263, 8, 258, 278, 46, 276, 231],⟨areaIndex (4,7,8),true,(41091/250000)⟩⟩, .regular ⟨.polynomial 23,[239, 279, 53, 55, 40, 277, 227],⟨areaIndex (4,6,7),true,(173067/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(173067/1000000)⟩, ⟨areaIndex (4,7,8),true,(41091/250000)⟩, ⟨areaIndex (0,2,6),true,(8849/50000)⟩,
   ⟨areaIndex (5,8,9),true,(9111/62500)⟩, ⟨areaIndex (0,2,9),true,(106291/1000000)⟩, ⟨areaIndex (5,6,8),true,(64753/250000)⟩,
   ⟨areaIndex (4,6,8),true,(121991/500000)⟩, ⟨areaIndex (0,4,6),true,(65127/500000)⟩, ⟨areaIndex (4,5,9),true,(121897/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(13077/125000)⟩, ⟨areaIndex (1,3,8),true,(142969/1000000)⟩, ⟨areaIndex (0,3,7),true,(8843/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[240, 279, 242, 56, 40, 278, 228],⟨areaIndex (5,6,7),true,(87593/500000)⟩⟩, .regular ⟨.polynomial 69,[259, 24, 292, 58, 295, 266, 239],⟨areaIndex (2,5,7),true,(117713/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[297, 262, 258, 25, 210, 267, 182],⟨areaIndex (2,3,7),true,(154461/1000000)⟩⟩, .regular ⟨.polynomial 29,[307, 43, 296, 22, 304, 16, 237],⟨areaIndex (1,3,6),true,(93367/500000)⟩⟩,
   .regular ⟨.polynomial 31,[301, 244, 51, 38, 8, 4, 240],⟨areaIndex (2,6,7),true,(56863/500000)⟩⟩, .regular ⟨.polynomial 32,[300, 247, 263, 58, 296, 33, 242],⟨areaIndex (4,7,9),true,(104799/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[301, 246, 13, 34, 299, 0, 225],⟨areaIndex (0,7,9),true,(38689/250000)⟩⟩, .regular ⟨.polynomial 34,[287, 247, 283, 35, 3, 1, 226],⟨areaIndex (1,7,9),true,(6739/40000)⟩⟩,
   .regular ⟨.polynomial 70,[38, 42, 7],⟨areaIndex (0,5,7),true,(43559/100000)⟩⟩, .regular ⟨.polynomial 71,[243, 2, 251],⟨areaIndex (0,5,7),false,(78713/125000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 288, 7],⟨areaIndex (1,2,3),true,(412659/1000000)⟩⟩, .regular ⟨.polynomial 67,[287, 48, 11],⟨areaIndex (1,4,7),true,(400881/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(400881/1000000)⟩, ⟨areaIndex (1,2,3),true,(412659/1000000)⟩, ⟨areaIndex (0,5,7),false,(78713/125000)⟩,
   ⟨areaIndex (0,5,7),true,(43559/100000)⟩, ⟨areaIndex (1,7,9),true,(6739/40000)⟩, ⟨areaIndex (0,7,9),true,(38689/250000)⟩,
   ⟨areaIndex (4,7,9),true,(104799/1000000)⟩, ⟨areaIndex (2,6,7),true,(56863/500000)⟩, ⟨areaIndex (1,3,6),true,(93367/500000)⟩,
   ⟨areaIndex (2,3,7),true,(154461/1000000)⟩, ⟨areaIndex (2,5,7),true,(117713/1000000)⟩, ⟨areaIndex (5,6,7),true,(87593/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[277, 272, 13],⟨areaIndex (2,4,8),true,(87591/250000)⟩⟩, .regular ⟨.polynomial 41,[278, 272, 7],⟨areaIndex (2,4,9),true,(290799/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 274, 47],⟨areaIndex (2,6,8),true,(331487/1000000)⟩⟩, .regular ⟨.polynomial 43,[271, 268, 21],⟨areaIndex (3,4,6),true,(214991/500000)⟩⟩,
   .regular ⟨.polynomial 44,[272, 267, 17],⟨areaIndex (3,4,7),true,(87591/250000)⟩⟩, .regular ⟨.polynomial 45,[272, 270, 22],⟨areaIndex (3,5,6),true,(111253/250000)⟩⟩,
   .regular ⟨.polynomial 61,[273, 27, 21],⟨areaIndex (3,5,9),true,(10731/31250)⟩⟩, .regular ⟨.polynomial 46,[19, 13, 259],⟨areaIndex (4,6,9),true,(185433/500000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 262, 260],⟨areaIndex (5,6,9),true,(180593/500000)⟩⟩, .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 48] ⟨areaIndex (2,4,6),true,(30819/200000)⟩,
   .regular ⟨.polynomial 64,[11],⟨areaIndex (1,2,5),true,(412659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[261, 7, 30, 316, 47, 301, 11],⟨areaIndex (1,6,7),true,(8453/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(8453/62500)⟩, ⟨areaIndex (1,2,5),true,(412659/1000000)⟩, ⟨areaIndex (2,4,6),true,(30819/200000)⟩,
   ⟨areaIndex (5,6,9),true,(180593/500000)⟩, ⟨areaIndex (4,6,9),true,(185433/500000)⟩, ⟨areaIndex (3,5,9),true,(10731/31250)⟩,
   ⟨areaIndex (3,5,6),true,(111253/250000)⟩, ⟨areaIndex (3,4,7),true,(87591/250000)⟩, ⟨areaIndex (3,4,6),true,(214991/500000)⟩,
   ⟨areaIndex (2,6,8),true,(331487/1000000)⟩, ⟨areaIndex (2,4,9),true,(290799/1000000)⟩, ⟨areaIndex (2,4,8),true,(87591/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[261, 6, 54, 317, 329, 13, 1],⟨areaIndex (1,2,6),true,(91941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[15, 24, 59, 55, 324, 44, 17],⟨areaIndex (1,6,9),true,(55723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[260, 268, 19, 17, 317, 262],⟨areaIndex (0,4,7),false,(615193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[260, 24, 305, 49, 328, 29, 320],⟨areaIndex (0,6,7),true,(104253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[261, 25, 306, 50, 300, 13, 281],⟨areaIndex (6,7,8),true,(62479/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[259, 13, 305, 25, 259],⟨areaIndex (1,3,6),false,(371031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[195, 36, 302, 306, 308, 13, 281],⟨areaIndex (3,6,7),true,(32479/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[257, 11, 5, 307, 333, 322, 51],⟨areaIndex (0,5,6),true,(19567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[58, 3, 292, 27, 298, 44, 41],⟨areaIndex (3,7,9),true,(142481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[51, 38, 286, 288, 257, 235, 11],⟨areaIndex (2,4,8),false,(547201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[52, 39, 287, 289, 257, 254],⟨areaIndex (2,6,8),false,(107393/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[53, 40, 288, 290, 16, 47],⟨areaIndex (3,8,9),true,(20967/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(20967/200000)⟩, ⟨areaIndex (2,6,8),false,(107393/200000)⟩, ⟨areaIndex (2,4,8),false,(547201/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(142481/1000000)⟩, ⟨areaIndex (0,5,6),true,(19567/125000)⟩, ⟨areaIndex (3,6,7),true,(32479/250000)⟩,
   ⟨areaIndex (1,3,6),false,(371031/1000000)⟩, ⟨areaIndex (6,7,8),true,(62479/500000)⟩, ⟨areaIndex (0,6,7),true,(104253/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(615193/1000000)⟩, ⟨areaIndex (1,6,9),true,(55723/250000)⟩, ⟨areaIndex (1,2,6),true,(91941/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[253, 276, 30, 36, 333, 38, 40],⟨areaIndex (0,2,7),true,(38837/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[254, 277, 31, 37, 52, 12, 318],⟨areaIndex (1,2,7),true,(83079/500000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 278],⟨areaIndex (0,4,9),true,(704103/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 279],⟨areaIndex (0,5,9),true,(704103/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[16, 280],⟨areaIndex (1,4,9),true,(367549/500000)⟩⟩, .regular ⟨.polynomial 50,[17, 281],⟨areaIndex (1,5,9),true,(367549/500000)⟩⟩,
   .regular ⟨.polynomial 51,[335, 10, 24],⟨areaIndex (0,3,5),true,(173637/250000)⟩⟩, .regular ⟨.polynomial 51,[280, 336, 11],⟨areaIndex (3,5,6),false,(156981/250000)⟩⟩,
   .regular ⟨.polynomial 52,[55, 37, 11],⟨areaIndex (0,3,9),true,(17549/40000)⟩⟩, .regular ⟨.polynomial 1,[7, 323, 42],⟨areaIndex (1,2,3),true,(413619/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 322, 24],⟨areaIndex (1,2,4),true,(430977/1000000)⟩⟩, .regular ⟨.polynomial 53,[42, 307, 18],⟨areaIndex (2,6,8),true,(82921/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(82921/250000)⟩, ⟨areaIndex (1,2,4),true,(430977/1000000)⟩, ⟨areaIndex (1,2,3),true,(413619/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(17549/40000)⟩, ⟨areaIndex (3,5,6),false,(156981/250000)⟩, ⟨areaIndex (0,3,5),true,(173637/250000)⟩,
   ⟨areaIndex (1,5,9),true,(367549/500000)⟩, ⟨areaIndex (1,4,9),true,(367549/500000)⟩, ⟨areaIndex (0,5,9),true,(704103/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704103/1000000)⟩, ⟨areaIndex (1,2,7),true,(83079/500000)⟩, ⟨areaIndex (0,2,7),true,(38837/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[303, 12, 51],⟨areaIndex (3,5,9),true,(343611/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 16, 289],⟨areaIndex (3,6,9),true,(365397/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[354, 33, 345, 328, 280],⟨areaIndex (0,3,7),true,(141547/1000000)⟩⟩, .regular ⟨.polynomial 56,[330, 304, 47, 306, 7],⟨areaIndex (1,3,8),true,(35793/250000)⟩⟩,
   .regular ⟨.polynomial 57,[307, 2, 3, 305, 8],⟨areaIndex (3,8,9),true,(105009/1000000)⟩⟩, .regular ⟨.polynomial 58,[344, 297, 14, 301, 233],⟨areaIndex (4,5,9),true,(60973/500000)⟩⟩,
   .regular ⟨.polynomial 66,[355, 38, 347, 330, 24],⟨areaIndex (0,4,6),true,(65543/500000)⟩⟩, .regular ⟨.polynomial 14,[42, 308, 7, 311, 277],⟨areaIndex (4,6,8),true,(122199/500000)⟩⟩,
   .regular ⟨.polynomial 15,[318, 309, 8, 311, 278],⟨areaIndex (5,6,8),true,(259323/1000000)⟩⟩, .regular ⟨.polynomial 16,[356, 43, 18, 338, 283],⟨areaIndex (0,2,9),true,(106397/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[306, 13, 302, 15, 4, 266, 296],⟨areaIndex (5,8,9),true,(18269/125000)⟩⟩, .regular ⟨.polynomial 20,[13, 4, 330, 360, 12, 352, 289],⟨areaIndex (0,2,6),true,(177673/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(177673/1000000)⟩, ⟨areaIndex (5,8,9),true,(18269/125000)⟩, ⟨areaIndex (0,2,9),true,(106397/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(259323/1000000)⟩, ⟨areaIndex (4,6,8),true,(122199/500000)⟩, ⟨areaIndex (0,4,6),true,(65543/500000)⟩,
   ⟨areaIndex (4,5,9),true,(60973/500000)⟩, ⟨areaIndex (3,8,9),true,(105009/1000000)⟩, ⟨areaIndex (1,3,8),true,(35793/250000)⟩,
   ⟨areaIndex (0,3,7),true,(141547/1000000)⟩, ⟨areaIndex (3,6,9),true,(365397/1000000)⟩, ⟨areaIndex (3,5,9),true,(343611/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[325, 8, 320, 340, 47, 338, 293],⟨areaIndex (4,7,8),true,(164431/1000000)⟩⟩, .regular ⟨.polynomial 73,[59, 9, 321, 340, 323, 339, 294],⟨areaIndex (5,7,8),true,(90667/500000)⟩⟩,
   .regular ⟨.polynomial 23,[302, 342, 56, 58, 42, 340, 290],⟨areaIndex (4,6,7),true,(21721/125000)⟩⟩, .regular ⟨.polynomial 24,[303, 342, 305, 59, 42, 341, 291],⟨areaIndex (5,6,7),true,(21937/125000)⟩⟩,
   .regular ⟨.polynomial 69,[322, 27, 355, 61, 21, 329, 302],⟨areaIndex (2,5,7),true,(117877/1000000)⟩⟩, .regular ⟨.polynomial 27,[360, 325, 321, 28, 273, 330, 245],⟨areaIndex (2,3,7),true,(77283/500000)⟩⟩,
   .regular ⟨.polynomial 29,[370, 45, 359, 24, 367, 17, 300],⟨areaIndex (1,3,6),true,(93587/500000)⟩⟩, .regular ⟨.polynomial 31,[364, 307, 53, 39, 9, 4, 303],⟨areaIndex (2,6,7),true,(28503/250000)⟩⟩,
   .regular ⟨.polynomial 32,[363, 310, 326, 61, 359, 35, 305],⟨areaIndex (4,7,9),true,(52529/500000)⟩⟩, .regular ⟨.polynomial 33,[364, 309, 14, 36, 362, 0, 288],⟨areaIndex (0,7,9),true,(155177/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[350, 310, 346, 37, 3, 1, 289],⟨areaIndex (1,7,9),true,(168763/1000000)⟩⟩, .regular ⟨.polynomial 74,[309, 364, 16],⟨areaIndex (3,4,6),false,(598947/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(598947/1000000)⟩, ⟨areaIndex (1,7,9),true,(168763/1000000)⟩, ⟨areaIndex (0,7,9),true,(155177/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(52529/500000)⟩, ⟨areaIndex (2,6,7),true,(28503/250000)⟩, ⟨areaIndex (1,3,6),true,(93587/500000)⟩,
   ⟨areaIndex (2,3,7),true,(77283/500000)⟩, ⟨areaIndex (2,5,7),true,(117877/1000000)⟩, ⟨areaIndex (5,6,7),true,(21937/125000)⟩,
   ⟨areaIndex (4,6,7),true,(21721/125000)⟩, ⟨areaIndex (5,7,8),true,(90667/500000)⟩, ⟨areaIndex (4,7,8),true,(164431/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 70,[40, 44, 8],⟨areaIndex (0,5,7),true,(87257/200000)⟩⟩, .regular ⟨.polynomial 37,[35, 351, 7],⟨areaIndex (1,2,3),true,(103431/250000)⟩⟩,
   .regular ⟨.polynomial 67,[350, 50, 11],⟨areaIndex (1,4,7),true,(12563/31250)⟩⟩, .regular ⟨.polynomial 40,[340, 335, 14],⟨areaIndex (2,4,8),true,(350431/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[341, 335, 7],⟨areaIndex (2,4,9),true,(145529/500000)⟩⟩, .regular ⟨.polynomial 75,[12, 337, 15],⟨areaIndex (2,5,8),true,(392211/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 338, 49],⟨areaIndex (2,6,8),true,(33197/100000)⟩⟩, .regular ⟨.polynomial 43,[335, 332, 23],⟨areaIndex (3,4,6),true,(215199/500000)⟩⟩,
   .regular ⟨.polynomial 44,[336, 331, 19],⟨areaIndex (3,4,7),true,(350431/1000000)⟩⟩, .regular ⟨.polynomial 45,[336, 334, 24],⟨areaIndex (3,5,6),true,(445323/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[337, 29, 23],⟨areaIndex (3,5,9),true,(344161/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 14, 323],⟨areaIndex (4,6,9),true,(185913/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(185913/500000)⟩, ⟨areaIndex (3,5,9),true,(344161/1000000)⟩, ⟨areaIndex (3,5,6),true,(445323/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(350431/1000000)⟩, ⟨areaIndex (3,4,6),true,(215199/500000)⟩, ⟨areaIndex (2,6,8),true,(33197/100000)⟩,
   ⟨areaIndex (2,5,8),true,(392211/1000000)⟩, ⟨areaIndex (2,4,9),true,(145529/500000)⟩, ⟨areaIndex (2,4,8),true,(350431/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(12563/31250)⟩, ⟨areaIndex (1,2,3),true,(103431/250000)⟩, ⟨areaIndex (0,5,7),true,(87257/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[20, 326, 324],⟨areaIndex (5,6,9),true,(45187/125000)⟩⟩, .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 51] ⟨areaIndex (2,4,6),true,(154399/1000000)⟩,
   .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(103431/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[325, 7, 32, 380, 111, 365, 12],⟨areaIndex (1,6,7),true,(16923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[325, 6, 56, 381, 393, 14, 1],⟨areaIndex (1,2,6),true,(11513/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[62, 26, 61, 34, 388, 48, 18],⟨areaIndex (1,6,9),true,(27933/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[324, 332, 20, 17, 381, 326],⟨areaIndex (0,4,7),false,(307363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[324, 25, 369, 53, 392, 31, 384],⟨areaIndex (0,6,7),true,(52173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[325, 26, 370, 54, 364, 13, 345],⟨areaIndex (6,7,8),true,(125023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[323, 13, 369, 26, 323],⟨areaIndex (1,3,6),false,(74123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[259, 38, 366, 370, 372, 13, 345],⟨areaIndex (3,6,7),true,(64963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[321, 11, 5, 371, 397, 386, 55],⟨areaIndex (0,5,6),true,(15657/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(15657/100000)⟩, ⟨areaIndex (3,6,7),true,(64963/500000)⟩, ⟨areaIndex (1,3,6),false,(74123/200000)⟩,
   ⟨areaIndex (6,7,8),true,(125023/1000000)⟩, ⟨areaIndex (0,6,7),true,(52173/500000)⟩, ⟨areaIndex (0,4,7),false,(307363/500000)⟩,
   ⟨areaIndex (1,6,9),true,(27933/125000)⟩, ⟨areaIndex (1,2,6),true,(11513/62500)⟩, ⟨areaIndex (1,6,7),true,(16923/125000)⟩,
   ⟨areaIndex (1,2,5),true,(103431/250000)⟩, ⟨areaIndex (2,4,6),true,(154399/1000000)⟩, ⟨areaIndex (5,6,9),true,(45187/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[322, 12, 6, 372, 324, 314],⟨areaIndex (3,6,9),false,(78507/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[62, 4, 357, 29, 363, 47, 44],⟨areaIndex (3,7,9),true,(142727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[26, 42, 351, 354, 393, 391],⟨areaIndex (0,3,8),true,(122199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[55, 42, 352, 354, 323, 301, 13],⟨areaIndex (2,4,8),false,(273563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[56, 43, 353, 355, 323, 320],⟨areaIndex (2,6,8),false,(536951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[57, 44, 354, 356, 18, 51],⟨areaIndex (3,8,9),true,(10509/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[5, 342, 4, 7, 406, 403, 401],⟨areaIndex (0,1,7),true,(107279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[320, 343, 34, 40, 400, 43, 45],⟨areaIndex (0,2,7),true,(12151/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[321, 344, 35, 41, 57, 15, 385],⟨areaIndex (1,2,7),true,(166479/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 345],⟨areaIndex (0,4,9),true,(176049/250000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 346],⟨areaIndex (0,5,9),true,(176049/250000)⟩⟩, .regular ⟨.polynomial 72,[19, 347],⟨areaIndex (1,4,9),true,(367617/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(367617/500000)⟩, ⟨areaIndex (0,5,9),true,(176049/250000)⟩, ⟨areaIndex (0,4,9),true,(176049/250000)⟩,
   ⟨areaIndex (1,2,7),true,(166479/1000000)⟩, ⟨areaIndex (0,2,7),true,(12151/62500)⟩, ⟨areaIndex (0,1,7),true,(107279/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(10509/100000)⟩, ⟨areaIndex (2,6,8),false,(536951/1000000)⟩, ⟨areaIndex (2,4,8),false,(273563/500000)⟩,
   ⟨areaIndex (0,3,8),true,(122199/1000000)⟩, ⟨areaIndex (3,7,9),true,(142727/1000000)⟩, ⟨areaIndex (3,6,9),false,(78507/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[20, 348],⟨areaIndex (1,5,9),true,(367617/500000)⟩⟩, .regular ⟨.polynomial 0,[347, 10, 365],⟨areaIndex (0,4,8),false,(303917/500000)⟩⟩,
   .regular ⟨.polynomial 51,[403, 14, 28],⟨areaIndex (0,3,5),true,(694893/1000000)⟩⟩, .regular ⟨.polynomial 51,[348, 404, 15],⟨areaIndex (3,5,6),false,(62789/100000)⟩⟩,
   .regular ⟨.polynomial 52,[61, 42, 14],⟨areaIndex (0,3,9),true,(439451/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 391, 47],⟨areaIndex (1,2,3),true,(82809/200000)⟩⟩,
   .regular ⟨.polynomial 68,[25, 390, 28],⟨areaIndex (1,2,4),true,(431607/1000000)⟩⟩, .regular ⟨.polynomial 53,[47, 375, 22],⟨areaIndex (2,6,8),true,(66407/200000)⟩⟩,
   .regular ⟨.polynomial 65,[371, 14, 57],⟨areaIndex (3,5,9),true,(172121/500000)⟩⟩, .regular ⟨.polynomial 54,[22, 19, 357],⟨areaIndex (3,6,9),true,(365653/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[422, 37, 413, 396, 348],⟨areaIndex (0,3,7),true,(3539/25000)⟩⟩, .regular ⟨.polynomial 56,[398, 372, 52, 374, 7],⟨areaIndex (1,3,8),true,(28649/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(28649/200000)⟩, ⟨areaIndex (0,3,7),true,(3539/25000)⟩, ⟨areaIndex (3,6,9),true,(365653/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(172121/500000)⟩, ⟨areaIndex (2,6,8),true,(66407/200000)⟩, ⟨areaIndex (1,2,4),true,(431607/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(82809/200000)⟩, ⟨areaIndex (0,3,9),true,(439451/1000000)⟩, ⟨areaIndex (3,5,6),false,(62789/100000)⟩,
   ⟨areaIndex (0,3,5),true,(694893/1000000)⟩, ⟨areaIndex (0,4,8),false,(303917/500000)⟩, ⟨areaIndex (1,5,9),true,(367617/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 57,[375, 2, 3, 373, 8],⟨areaIndex (3,8,9),true,(52573/500000)⟩⟩, .regular ⟨.polynomial 58,[412, 365, 15, 369, 11],⟨areaIndex (4,5,9),true,(30493/250000)⟩⟩,
   .regular ⟨.polynomial 66,[423, 42, 415, 398, 28],⟨areaIndex (0,4,6),true,(65669/500000)⟩⟩, .regular ⟨.polynomial 14,[47, 376, 7, 379, 345],⟨areaIndex (4,6,8),true,(61137/250000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 377, 8, 379, 346],⟨areaIndex (5,6,8),true,(259519/1000000)⟩⟩, .regular ⟨.polynomial 16,[424, 48, 19, 406, 351],⟨areaIndex (0,2,9),true,(26609/250000)⟩⟩,
   .regular ⟨.polynomial 59,[374, 13, 370, 15, 4, 27, 364],⟨areaIndex (5,8,9),true,(73143/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 4, 398, 428, 12, 420, 357],⟨areaIndex (0,2,6),true,(88959/500000)⟩⟩,
   .regular ⟨.polynomial 22,[393, 8, 388, 408, 52, 406, 361],⟨areaIndex (4,7,8),true,(164449/1000000)⟩⟩, .regular ⟨.polynomial 73,[64, 9, 389, 408, 51, 407, 362],⟨areaIndex (5,7,8),true,(90703/500000)⟩⟩,
   .regular ⟨.polynomial 23,[370, 410, 61, 63, 46, 408, 358],⟨areaIndex (4,6,7),true,(17403/100000)⟩⟩, .regular ⟨.polynomial 24,[371, 410, 373, 64, 46, 409, 359],⟨areaIndex (5,6,7),true,(35119/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(35119/200000)⟩, ⟨areaIndex (4,6,7),true,(17403/100000)⟩, ⟨areaIndex (5,7,8),true,(90703/500000)⟩,
   ⟨areaIndex (4,7,8),true,(164449/1000000)⟩, ⟨areaIndex (0,2,6),true,(88959/500000)⟩, ⟨areaIndex (5,8,9),true,(73143/500000)⟩,
   ⟨areaIndex (0,2,9),true,(26609/250000)⟩, ⟨areaIndex (5,6,8),true,(259519/1000000)⟩, ⟨areaIndex (4,6,8),true,(61137/250000)⟩,
   ⟨areaIndex (0,4,6),true,(65669/500000)⟩, ⟨areaIndex (4,5,9),true,(30493/250000)⟩, ⟨areaIndex (3,8,9),true,(52573/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 69,[390, 28, 423, 66, 21, 397, 370],⟨areaIndex (2,5,7),true,(58977/500000)⟩⟩, .regular ⟨.polynomial 27,[428, 393, 389, 29, 34, 398, 23],⟨areaIndex (2,3,7),true,(77313/500000)⟩⟩,
   .regular ⟨.polynomial 29,[438, 49, 427, 25, 435, 17, 368],⟨areaIndex (1,3,6),true,(93659/500000)⟩⟩, .regular ⟨.polynomial 31,[432, 375, 58, 43, 9, 4, 371],⟨areaIndex (2,6,7),true,(114113/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[431, 378, 394, 66, 427, 38, 373],⟨areaIndex (4,7,9),true,(105129/1000000)⟩⟩, .regular ⟨.polynomial 33,[432, 377, 14, 39, 430, 0, 65],⟨areaIndex (0,7,9),true,(7769/50000)⟩⟩,
   .regular ⟨.polynomial 34,[418, 378, 414, 40, 3, 1, 66],⟨areaIndex (1,7,9),true,(168933/1000000)⟩⟩, .regular ⟨.polynomial 74,[377, 432, 16],⟨areaIndex (3,4,6),false,(119739/200000)⟩⟩,
   .regular ⟨.polynomial 70,[44, 48, 8],⟨areaIndex (0,5,7),true,(436511/1000000)⟩⟩, .regular ⟨.polynomial 37,[36, 419, 7],⟨areaIndex (1,2,3),true,(82821/200000)⟩⟩,
   .regular ⟨.polynomial 67,[418, 54, 11],⟨areaIndex (1,4,7),true,(201207/500000)⟩⟩, .regular ⟨.polynomial 40,[408, 403, 14],⟨areaIndex (2,4,8),true,(350449/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(350449/1000000)⟩, ⟨areaIndex (1,4,7),true,(201207/500000)⟩, ⟨areaIndex (1,2,3),true,(82821/200000)⟩,
   ⟨areaIndex (0,5,7),true,(436511/1000000)⟩, ⟨areaIndex (3,4,6),false,(119739/200000)⟩, ⟨areaIndex (1,7,9),true,(168933/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(7769/50000)⟩, ⟨areaIndex (4,7,9),true,(105129/1000000)⟩, ⟨areaIndex (2,6,7),true,(114113/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(93659/500000)⟩, ⟨areaIndex (2,3,7),true,(77313/500000)⟩, ⟨areaIndex (2,5,7),true,(58977/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 41,[409, 403, 7],⟨areaIndex (2,4,9),true,(291129/1000000)⟩⟩, .regular ⟨.polynomial 75,[12, 405, 15],⟨areaIndex (2,5,8),true,(9809/25000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 406, 53],⟨areaIndex (2,6,8),true,(41517/125000)⟩⟩, .regular ⟨.polynomial 43,[403, 400, 23],⟨areaIndex (3,4,6),true,(107637/250000)⟩⟩,
   .regular ⟨.polynomial 44,[404, 399, 19],⟨areaIndex (3,4,7),true,(350449/1000000)⟩⟩, .regular ⟨.polynomial 45,[404, 402, 24],⟨areaIndex (3,5,6),true,(445519/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[405, 29, 23],⟨areaIndex (3,5,9),true,(21527/62500)⟩⟩, .regular ⟨.polynomial 46,[20, 14, 391],⟨areaIndex (4,6,9),true,(372159/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 394, 392],⟨areaIndex (5,6,9),true,(72319/200000)⟩⟩, .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 53] ⟨areaIndex (2,4,6),true,(154501/1000000)⟩,
   .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(82821/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[393, 7, 32, 448, 52, 433, 12],⟨areaIndex (1,6,7),true,(16929/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(16929/125000)⟩, ⟨areaIndex (1,2,5),true,(82821/200000)⟩, ⟨areaIndex (2,4,6),true,(154501/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(72319/200000)⟩, ⟨areaIndex (4,6,9),true,(372159/1000000)⟩, ⟨areaIndex (3,5,9),true,(21527/62500)⟩,
   ⟨areaIndex (3,5,6),true,(445519/1000000)⟩, ⟨areaIndex (3,4,7),true,(350449/1000000)⟩, ⟨areaIndex (3,4,6),true,(107637/250000)⟩,
   ⟨areaIndex (2,6,8),true,(41517/125000)⟩, ⟨areaIndex (2,5,8),true,(9809/25000)⟩, ⟨areaIndex (2,4,9),true,(291129/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[394, 8, 33, 449, 393, 414],⟨areaIndex (3,5,6),false,(313889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[395, 413, 447, 58, 460, 387],⟨areaIndex (1,4,8),false,(648279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[395, 8, 62, 451, 463, 16, 3],⟨areaIndex (1,2,6),true,(184329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[68, 28, 67, 36, 458, 51, 20],⟨areaIndex (1,6,9),true,(223739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[394, 402, 22, 19, 451, 396],⟨areaIndex (0,4,7),false,(614501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[394, 27, 439, 56, 462, 33, 454],⟨areaIndex (0,6,7),true,(104379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[395, 28, 440, 57, 434, 15, 415],⟨areaIndex (6,7,8),true,(25009/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[393, 15, 439, 28, 393],⟨areaIndex (1,3,6),false,(74093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 436, 440, 442, 15, 415],⟨areaIndex (3,6,7),true,(32483/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[391, 13, 5, 441, 467, 456, 58],⟨areaIndex (0,5,6),true,(156579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[65, 3, 426, 30, 432, 48, 45],⟨areaIndex (3,7,9),true,(35701/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[27, 43, 420, 423, 462, 460],⟨areaIndex (0,3,8),true,(489/4000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(489/4000)⟩, ⟨areaIndex (3,7,9),true,(35701/250000)⟩, ⟨areaIndex (0,5,6),true,(156579/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(32483/250000)⟩, ⟨areaIndex (1,3,6),false,(74093/200000)⟩, ⟨areaIndex (6,7,8),true,(25009/200000)⟩,
   ⟨areaIndex (0,6,7),true,(104379/1000000)⟩, ⟨areaIndex (0,4,7),false,(614501/1000000)⟩, ⟨areaIndex (1,6,9),true,(223739/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(184329/1000000)⟩, ⟨areaIndex (1,4,8),false,(648279/1000000)⟩, ⟨areaIndex (3,5,6),false,(313889/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[11, 43, 421, 423, 447, 33],⟨areaIndex (1,3,8),true,(35823/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[12, 44, 422, 424, 393, 371, 15],⟨areaIndex (2,4,8),false,(547043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[13, 45, 423, 425, 393, 390],⟨areaIndex (2,6,8),false,(268459/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[14, 46, 424, 426, 20, 53],⟨areaIndex (3,8,9),true,(105193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[389, 412, 35, 41, 469, 44, 46],⟨areaIndex (0,2,7),true,(194497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[390, 413, 36, 42, 58, 14, 454],⟨areaIndex (1,2,7),true,(83309/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 414],⟨areaIndex (0,4,9),true,(704229/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 415],⟨areaIndex (0,5,9),true,(704229/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 416],⟨areaIndex (1,4,9),true,(367641/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 417],⟨areaIndex (1,5,9),true,(367641/500000)⟩⟩,
   .regular ⟨.polynomial 0,[416, 10, 434],⟨areaIndex (0,4,8),false,(607783/1000000)⟩⟩, .regular ⟨.polynomial 51,[472, 13, 29],⟨areaIndex (0,3,5),true,(347549/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(347549/500000)⟩, ⟨areaIndex (0,4,8),false,(607783/1000000)⟩, ⟨areaIndex (1,5,9),true,(367641/500000)⟩,
   ⟨areaIndex (1,4,9),true,(367641/500000)⟩, ⟨areaIndex (0,5,9),true,(704229/1000000)⟩, ⟨areaIndex (0,4,9),true,(704229/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(83309/500000)⟩, ⟨areaIndex (0,2,7),true,(194497/1000000)⟩, ⟨areaIndex (3,8,9),true,(105193/1000000)⟩,
   ⟨areaIndex (2,6,8),false,(268459/500000)⟩, ⟨areaIndex (2,4,8),false,(547043/1000000)⟩, ⟨areaIndex (1,3,8),true,(35823/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 52,[61, 42, 13],⟨areaIndex (0,3,9),true,(6871/15625)⟩⟩, .regular ⟨.polynomial 1,[7, 459, 47],⟨areaIndex (1,2,3),true,(103561/250000)⟩⟩,
   .regular ⟨.polynomial 68,[23, 458, 28],⟨areaIndex (1,2,4),true,(43183/100000)⟩⟩, .regular ⟨.polynomial 53,[47, 443, 20],⟨areaIndex (2,6,8),true,(166079/500000)⟩⟩,
   .regular ⟨.polynomial 65,[439, 12, 57],⟨areaIndex (3,5,9),true,(344479/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 18, 425],⟨areaIndex (3,6,9),true,(45717/125000)⟩⟩,
   .regular ⟨.polynomial 6,[490, 37, 481, 464, 416],⟨areaIndex (0,3,7),true,(141563/1000000)⟩⟩, .regular ⟨.polynomial 57,[442, 1, 2, 440, 30],⟨areaIndex (3,8,9),true,(26303/250000)⟩⟩,
   .regular ⟨.polynomial 58,[479, 432, 13, 436, 9],⟨areaIndex (4,5,9),true,(30497/250000)⟩⟩, .regular ⟨.polynomial 66,[490, 41, 482, 465, 25],⟨areaIndex (0,4,6),true,(131429/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 443, 6, 446, 412],⟨areaIndex (4,6,8),true,(244599/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 444, 7, 446, 413],⟨areaIndex (5,6,8),true,(259617/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(259617/1000000)⟩, ⟨areaIndex (4,6,8),true,(244599/1000000)⟩, ⟨areaIndex (0,4,6),true,(131429/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(30497/250000)⟩, ⟨areaIndex (3,8,9),true,(26303/250000)⟩, ⟨areaIndex (0,3,7),true,(141563/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(45717/125000)⟩, ⟨areaIndex (3,5,9),true,(344479/1000000)⟩, ⟨areaIndex (2,6,8),true,(166079/500000)⟩,
   ⟨areaIndex (1,2,4),true,(43183/100000)⟩, ⟨areaIndex (1,2,3),true,(103561/250000)⟩, ⟨areaIndex (0,3,9),true,(6871/15625)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 16,[491, 47, 17, 473, 418],⟨areaIndex (0,2,9),true,(106447/1000000)⟩⟩, .regular ⟨.polynomial 59,[441, 12, 437, 13, 4, 25, 431],⟨areaIndex (5,8,9),true,(146353/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 4, 465, 495, 11, 487, 424],⟨areaIndex (0,2,6),true,(44503/250000)⟩⟩, .regular ⟨.polynomial 22,[460, 26, 455, 475, 51, 473, 428],⟨areaIndex (4,7,8),true,(82229/500000)⟩⟩,
   .regular ⟨.polynomial 73,[63, 27, 456, 475, 50, 474, 429],⟨areaIndex (5,7,8),true,(3629/20000)⟩⟩, .regular ⟨.polynomial 23,[437, 477, 60, 62, 45, 475, 425],⟨areaIndex (4,6,7),true,(87057/500000)⟩⟩,
   .regular ⟨.polynomial 24,[438, 477, 440, 63, 45, 476, 426],⟨areaIndex (5,6,7),true,(175627/1000000)⟩⟩, .regular ⟨.polynomial 69,[457, 26, 490, 65, 19, 464, 437],⟨areaIndex (2,5,7),true,(117993/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[495, 460, 456, 27, 32, 465, 21],⟨areaIndex (2,3,7),true,(154659/1000000)⟩⟩, .regular ⟨.polynomial 29,[505, 48, 494, 23, 502, 16, 435],⟨areaIndex (1,3,6),true,(23421/125000)⟩⟩,
   .regular ⟨.polynomial 31,[499, 442, 57, 40, 9, 4, 438],⟨areaIndex (2,6,7),true,(3567/31250)⟩⟩, .regular ⟨.polynomial 32,[498, 445, 461, 65, 494, 36, 440],⟨areaIndex (4,7,9),true,(105159/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(105159/1000000)⟩, ⟨areaIndex (2,6,7),true,(3567/31250)⟩, ⟨areaIndex (1,3,6),true,(23421/125000)⟩,
   ⟨areaIndex (2,3,7),true,(154659/1000000)⟩, ⟨areaIndex (2,5,7),true,(117993/1000000)⟩, ⟨areaIndex (5,6,7),true,(175627/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(87057/500000)⟩, ⟨areaIndex (5,7,8),true,(3629/20000)⟩, ⟨areaIndex (4,7,8),true,(82229/500000)⟩,
   ⟨areaIndex (0,2,6),true,(44503/250000)⟩, ⟨areaIndex (5,8,9),true,(146353/1000000)⟩, ⟨areaIndex (0,2,9),true,(106447/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[499, 444, 14, 37, 497, 0, 64],⟨areaIndex (0,7,9),true,(4859/31250)⟩⟩, .regular ⟨.polynomial 34,[485, 445, 481, 38, 3, 1, 65],⟨areaIndex (1,7,9),true,(33807/200000)⟩⟩,
   .regular ⟨.polynomial 74,[444, 499, 16],⟨areaIndex (3,4,6),false,(149651/250000)⟩⟩, .regular ⟨.polynomial 70,[41, 45, 8],⟨areaIndex (0,5,7),true,(87317/200000)⟩⟩,
   .regular ⟨.polynomial 37,[34, 486, 7],⟨areaIndex (1,2,3),true,(414277/1000000)⟩⟩, .regular ⟨.polynomial 67,[485, 53, 11],⟨areaIndex (1,4,7),true,(201273/500000)⟩⟩,
   .regular ⟨.polynomial 40,[475, 470, 14],⟨areaIndex (2,4,8),true,(175229/500000)⟩⟩, .regular ⟨.polynomial 41,[476, 470, 7],⟨areaIndex (2,4,9),true,(291159/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 472, 15],⟨areaIndex (2,5,8),true,(392443/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 473, 50],⟨areaIndex (2,6,8),true,(332189/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[470, 467, 23],⟨areaIndex (3,4,6),true,(430599/1000000)⟩⟩, .regular ⟨.polynomial 44,[471, 466, 19],⟨areaIndex (3,4,7),true,(175229/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(175229/500000)⟩, ⟨areaIndex (3,4,6),true,(430599/1000000)⟩, ⟨areaIndex (2,6,8),true,(332189/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(392443/1000000)⟩, ⟨areaIndex (2,4,9),true,(291159/1000000)⟩, ⟨areaIndex (2,4,8),true,(175229/500000)⟩,
   ⟨areaIndex (1,4,7),true,(201273/500000)⟩, ⟨areaIndex (1,2,3),true,(414277/1000000)⟩, ⟨areaIndex (0,5,7),true,(87317/200000)⟩,
   ⟨areaIndex (3,4,6),false,(149651/250000)⟩, ⟨areaIndex (1,7,9),true,(33807/200000)⟩, ⟨areaIndex (0,7,9),true,(4859/31250)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 45,[471, 469, 24],⟨areaIndex (3,5,6),true,(445617/1000000)⟩⟩, .regular ⟨.polynomial 61,[472, 29, 23],⟨areaIndex (3,5,9),true,(68913/200000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 14, 458],⟨areaIndex (4,6,9),true,(372273/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 461, 459],⟨areaIndex (5,6,9),true,(361627/1000000)⟩⟩,
   .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 50] ⟨areaIndex (2,4,6),true,(19319/125000)⟩, .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(414277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[460, 7, 32, 515, 119, 500, 12],⟨areaIndex (1,6,7),true,(16931/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[461, 8, 33, 516, 460, 481],⟨areaIndex (3,5,6),false,(627681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[462, 480, 514, 56, 527, 454],⟨areaIndex (1,4,8),false,(20257/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[462, 8, 59, 518, 530, 16, 3],⟨areaIndex (1,2,6),true,(184381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[65, 28, 64, 36, 525, 49, 20],⟨areaIndex (1,6,9),true,(111929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[461, 469, 22, 19, 518, 463],⟨areaIndex (0,4,7),false,(614381/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(614381/1000000)⟩, ⟨areaIndex (1,6,9),true,(111929/500000)⟩, ⟨areaIndex (1,2,6),true,(184381/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(20257/31250)⟩, ⟨areaIndex (3,5,6),false,(627681/1000000)⟩, ⟨areaIndex (1,6,7),true,(16931/125000)⟩,
   ⟨areaIndex (1,2,5),true,(414277/1000000)⟩, ⟨areaIndex (2,4,6),true,(19319/125000)⟩, ⟨areaIndex (5,6,9),true,(361627/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(372273/1000000)⟩, ⟨areaIndex (3,5,9),true,(68913/200000)⟩, ⟨areaIndex (3,5,6),true,(445617/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[461, 27, 506, 54, 529, 33, 521],⟨areaIndex (0,6,7),true,(13049/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[462, 28, 507, 55, 501, 15, 482],⟨areaIndex (6,7,8),true,(31263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[460, 15, 506, 28, 460],⟨areaIndex (1,3,6),false,(185207/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 503, 507, 509, 15, 482],⟨areaIndex (3,6,7),true,(129937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[458, 13, 5, 508, 534, 523, 56],⟨areaIndex (0,5,6),true,(156583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[62, 3, 493, 30, 499, 47, 45],⟨areaIndex (3,7,9),true,(35709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[27, 43, 487, 490, 529, 527],⟨areaIndex (0,3,8),true,(122269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[11, 43, 488, 490, 514, 33],⟨areaIndex (1,3,8),true,(71661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[12, 44, 489, 491, 460, 438, 15],⟨areaIndex (2,4,8),false,(54699/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[13, 45, 490, 492, 460, 457],⟨areaIndex (2,6,8),false,(8389/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[14, 46, 491, 493, 20, 52],⟨areaIndex (3,8,9),true,(105241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[456, 479, 35, 41, 536, 44, 46],⟨areaIndex (0,2,7),true,(7781/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7781/40000)⟩, ⟨areaIndex (3,8,9),true,(105241/1000000)⟩, ⟨areaIndex (2,6,8),false,(8389/15625)⟩,
   ⟨areaIndex (2,4,8),false,(54699/100000)⟩, ⟨areaIndex (1,3,8),true,(71661/500000)⟩, ⟨areaIndex (0,3,8),true,(122269/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(35709/250000)⟩, ⟨areaIndex (0,5,6),true,(156583/1000000)⟩, ⟨areaIndex (3,6,7),true,(129937/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(185207/500000)⟩, ⟨areaIndex (6,7,8),true,(31263/250000)⟩, ⟨areaIndex (0,6,7),true,(13049/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[457, 480, 36, 42, 57, 14, 521],⟨areaIndex (1,2,7),true,(16667/100000)⟩⟩, .regular ⟨.polynomial 48,[12, 481],⟨areaIndex (0,4,9),true,(352121/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 482],⟨areaIndex (0,5,9),true,(352121/500000)⟩⟩, .regular ⟨.polynomial 72,[20, 483],⟨areaIndex (1,4,9),true,(367649/500000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 484],⟨areaIndex (1,5,9),true,(367649/500000)⟩⟩, .regular ⟨.polynomial 0,[483, 10, 501],⟨areaIndex (0,4,8),false,(151941/250000)⟩⟩,
   .regular ⟨.polynomial 51,[539, 13, 29],⟨areaIndex (0,3,5),true,(869/1250)⟩⟩, .regular ⟨.polynomial 52,[60, 42, 13],⟨areaIndex (0,3,9),true,(439887/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 526, 47],⟨areaIndex (1,2,3),true,(414329/1000000)⟩⟩, .regular ⟨.polynomial 68,[23, 525, 28],⟨areaIndex (1,2,4),true,(431933/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[47, 510, 20],⟨areaIndex (2,6,8),true,(83049/250000)⟩⟩, .regular ⟨.polynomial 65,[506, 12, 57],⟨areaIndex (3,5,9),true,(172297/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(172297/500000)⟩, ⟨areaIndex (2,6,8),true,(83049/250000)⟩, ⟨areaIndex (1,2,4),true,(431933/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(414329/1000000)⟩, ⟨areaIndex (0,3,9),true,(439887/1000000)⟩, ⟨areaIndex (0,3,5),true,(869/1250)⟩,
   ⟨areaIndex (0,4,8),false,(151941/250000)⟩, ⟨areaIndex (1,5,9),true,(367649/500000)⟩, ⟨areaIndex (1,4,9),true,(367649/500000)⟩,
   ⟨areaIndex (0,5,9),true,(352121/500000)⟩, ⟨areaIndex (0,4,9),true,(352121/500000)⟩, ⟨areaIndex (1,2,7),true,(16667/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 54,[20, 18, 492],⟨areaIndex (3,6,9),true,(365773/1000000)⟩⟩, .regular ⟨.polynomial 57,[508, 0, 1, 506, 29],⟨areaIndex (3,8,9),true,(105251/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[545, 498, 12, 502, 8],⟨areaIndex (4,5,9),true,(121993/1000000)⟩⟩, .regular ⟨.polynomial 66,[556, 40, 548, 531, 24],⟨areaIndex (0,4,6),true,(6573/50000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 509, 5, 512, 478],⟨areaIndex (4,6,8),true,(48923/200000)⟩⟩, .regular ⟨.polynomial 15,[44, 510, 6, 512, 479],⟨areaIndex (5,6,8),true,(12983/50000)⟩⟩,
   .regular ⟨.polynomial 16,[557, 46, 16, 539, 484],⟨areaIndex (0,2,9),true,(26613/250000)⟩⟩, .regular ⟨.polynomial 59,[507, 11, 503, 12, 4, 24, 497],⟨areaIndex (5,8,9),true,(9149/62500)⟩⟩,
   .regular ⟨.polynomial 20,[11, 4, 531, 561, 10, 553, 490],⟨areaIndex (0,2,6),true,(3561/20000)⟩⟩, .regular ⟨.polynomial 22,[526, 25, 521, 541, 50, 539, 494],⟨areaIndex (4,7,8),true,(164463/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[62, 26, 522, 541, 49, 540, 495],⟨areaIndex (5,7,8),true,(90737/500000)⟩⟩, .regular ⟨.polynomial 23,[503, 543, 59, 61, 44, 541, 491],⟨areaIndex (4,6,7),true,(2721/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(2721/15625)⟩, ⟨areaIndex (5,7,8),true,(90737/500000)⟩, ⟨areaIndex (4,7,8),true,(164463/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(3561/20000)⟩, ⟨areaIndex (5,8,9),true,(9149/62500)⟩, ⟨areaIndex (0,2,9),true,(26613/250000)⟩,
   ⟨areaIndex (5,6,8),true,(12983/50000)⟩, ⟨areaIndex (4,6,8),true,(48923/200000)⟩, ⟨areaIndex (0,4,6),true,(6573/50000)⟩,
   ⟨areaIndex (4,5,9),true,(121993/1000000)⟩, ⟨areaIndex (3,8,9),true,(105251/1000000)⟩, ⟨areaIndex (3,6,9),true,(365773/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 24,[504, 543, 506, 62, 44, 542, 492],⟨areaIndex (5,6,7),true,(87819/500000)⟩⟩, .regular ⟨.polynomial 69,[523, 25, 556, 64, 18, 530, 503],⟨areaIndex (2,5,7),true,(118011/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[561, 526, 522, 26, 31, 531, 20],⟨areaIndex (2,3,7),true,(154671/1000000)⟩⟩, .regular ⟨.polynomial 29,[571, 47, 560, 22, 568, 15, 501],⟨areaIndex (1,3,6),true,(46847/250000)⟩⟩,
   .regular ⟨.polynomial 31,[565, 508, 56, 39, 9, 4, 504],⟨areaIndex (2,6,7),true,(114157/1000000)⟩⟩, .regular ⟨.polynomial 32,[564, 511, 527, 64, 560, 35, 506],⟨areaIndex (4,7,9),true,(52587/500000)⟩⟩,
   .regular ⟨.polynomial 33,[565, 510, 14, 36, 563, 0, 63],⟨areaIndex (0,7,9),true,(155529/1000000)⟩⟩, .regular ⟨.polynomial 34,[551, 511, 547, 37, 3, 1, 64],⟨areaIndex (1,7,9),true,(84537/500000)⟩⟩,
   .regular ⟨.polynomial 74,[510, 565, 16],⟨areaIndex (3,4,6),false,(598573/1000000)⟩⟩, .regular ⟨.polynomial 70,[40, 44, 8],⟨areaIndex (0,5,7),true,(436613/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[33, 552, 7],⟨areaIndex (1,2,3),true,(414341/1000000)⟩⟩, .regular ⟨.polynomial 67,[551, 52, 11],⟨areaIndex (1,4,7),true,(12581/31250)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(12581/31250)⟩, ⟨areaIndex (1,2,3),true,(414341/1000000)⟩, ⟨areaIndex (0,5,7),true,(436613/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(598573/1000000)⟩, ⟨areaIndex (1,7,9),true,(84537/500000)⟩, ⟨areaIndex (0,7,9),true,(155529/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(52587/500000)⟩, ⟨areaIndex (2,6,7),true,(114157/1000000)⟩, ⟨areaIndex (1,3,6),true,(46847/250000)⟩,
   ⟨areaIndex (2,3,7),true,(154671/1000000)⟩, ⟨areaIndex (2,5,7),true,(118011/1000000)⟩, ⟨areaIndex (5,6,7),true,(87819/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[541, 536, 14],⟨areaIndex (2,4,8),true,(350463/1000000)⟩⟩, .regular ⟨.polynomial 41,[542, 536, 7],⟨areaIndex (2,4,9),true,(145587/500000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 538, 15],⟨areaIndex (2,5,8),true,(78497/200000)⟩⟩, .regular ⟨.polynomial 42,[10, 539, 49],⟨areaIndex (2,6,8),true,(332209/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[536, 533, 23],⟨areaIndex (3,4,6),true,(86123/200000)⟩⟩, .regular ⟨.polynomial 44,[537, 532, 19],⟨areaIndex (3,4,7),true,(350463/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[537, 535, 24],⟨areaIndex (3,5,6),true,(22283/50000)⟩⟩, .regular ⟨.polynomial 61,[538, 29, 23],⟨areaIndex (3,5,9),true,(68927/200000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 14, 524],⟨areaIndex (4,6,9),true,(186159/500000)⟩⟩, .regular ⟨.polynomial 47,[20, 527, 525],⟨areaIndex (5,6,9),true,(180819/500000)⟩⟩,
   .support 62 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 49] ⟨areaIndex (2,4,6),true,(154579/1000000)⟩, .regular ⟨.polynomial 64,[12],⟨areaIndex (1,2,5),true,(414341/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(414341/1000000)⟩, ⟨areaIndex (2,4,6),true,(154579/1000000)⟩, ⟨areaIndex (5,6,9),true,(180819/500000)⟩,
   ⟨areaIndex (4,6,9),true,(186159/500000)⟩, ⟨areaIndex (3,5,9),true,(68927/200000)⟩, ⟨areaIndex (3,5,6),true,(22283/50000)⟩,
   ⟨areaIndex (3,4,7),true,(350463/1000000)⟩, ⟨areaIndex (3,4,6),true,(86123/200000)⟩, ⟨areaIndex (2,6,8),true,(332209/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(78497/200000)⟩, ⟨areaIndex (2,4,9),true,(145587/500000)⟩, ⟨areaIndex (2,4,8),true,(350463/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[526, 7, 32, 581, 185, 566, 12],⟨areaIndex (1,6,7),true,(135453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[527, 8, 33, 582, 526, 547],⟨areaIndex (3,5,6),false,(9807/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[528, 546, 580, 55, 593, 520],⟨areaIndex (1,4,8),false,(648203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[528, 8, 58, 584, 596, 16, 3],⟨areaIndex (1,2,6),true,(184401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[64, 28, 63, 36, 591, 48, 20],⟨areaIndex (1,6,9),true,(223909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[527, 535, 22, 19, 584, 529],⟨areaIndex (0,4,7),false,(9599/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[527, 27, 572, 53, 595, 33, 587],⟨areaIndex (0,6,7),true,(104397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[528, 28, 573, 54, 567, 15, 548],⟨areaIndex (6,7,8),true,(25011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[526, 15, 572, 28, 526],⟨areaIndex (1,3,6),false,(185199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 569, 573, 575, 15, 548],⟨areaIndex (3,6,7),true,(129939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[524, 13, 5, 574, 600, 589, 55],⟨areaIndex (0,5,6),true,(19573/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[61, 3, 559, 30, 565, 46, 45],⟨areaIndex (3,7,9),true,(71427/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(71427/500000)⟩, ⟨areaIndex (0,5,6),true,(19573/125000)⟩, ⟨areaIndex (3,6,7),true,(129939/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(185199/500000)⟩, ⟨areaIndex (6,7,8),true,(25011/200000)⟩, ⟨areaIndex (0,6,7),true,(104397/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(9599/15625)⟩, ⟨areaIndex (1,6,9),true,(223909/1000000)⟩, ⟨areaIndex (1,2,6),true,(184401/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(648203/1000000)⟩, ⟨areaIndex (3,5,6),false,(9807/15625)⟩, ⟨areaIndex (1,6,7),true,(135453/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[27, 43, 553, 556, 595, 593],⟨areaIndex (0,3,8),true,(4891/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[11, 43, 554, 556, 580, 33],⟨areaIndex (1,3,8),true,(35833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[12, 44, 555, 557, 525, 522],⟨areaIndex (2,6,8),false,(536889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[13, 45, 556, 558, 19, 50],⟨areaIndex (3,8,9),true,(52631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[521, 544, 34, 40, 601, 43, 45],⟨areaIndex (0,2,7),true,(97269/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[522, 545, 35, 41, 55, 13, 586],⟨areaIndex (1,2,7),true,(83347/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 546],⟨areaIndex (0,4,9),true,(704247/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 547],⟨areaIndex (0,5,9),true,(704247/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 548],⟨areaIndex (1,4,9),true,(735303/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 549],⟨areaIndex (1,5,9),true,(735303/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[548, 9, 566],⟨areaIndex (0,4,8),false,(303879/500000)⟩⟩, .regular ⟨.polynomial 51,[604, 12, 28],⟨areaIndex (0,3,5),true,(173811/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(173811/250000)⟩, ⟨areaIndex (0,4,8),false,(303879/500000)⟩, ⟨areaIndex (1,5,9),true,(735303/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(735303/1000000)⟩, ⟨areaIndex (0,5,9),true,(704247/1000000)⟩, ⟨areaIndex (0,4,9),true,(704247/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(83347/500000)⟩, ⟨areaIndex (0,2,7),true,(97269/500000)⟩, ⟨areaIndex (3,8,9),true,(52631/500000)⟩,
   ⟨areaIndex (2,6,8),false,(536889/1000000)⟩, ⟨areaIndex (1,3,8),true,(35833/250000)⟩, ⟨areaIndex (0,3,8),true,(4891/40000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 1,[6, 590, 45],⟨areaIndex (1,2,3),true,(82873/200000)⟩⟩, .regular ⟨.polynomial 68,[21, 589, 26],⟨areaIndex (1,2,4),true,(21599/50000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 574, 18],⟨areaIndex (2,6,8),true,(83053/250000)⟩⟩, .regular ⟨.polynomial 65,[570, 11, 55],⟨areaIndex (3,5,9),true,(172323/500000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 16, 556],⟨areaIndex (3,6,9),true,(365793/1000000)⟩⟩, .regular ⟨.polynomial 57,[572, 0, 1, 570, 27],⟨areaIndex (3,8,9),true,(105267/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[619, 37, 611, 594, 21],⟨areaIndex (0,4,6),true,(131469/1000000)⟩⟩, .regular ⟨.polynomial 14,[42, 572, 4, 575, 541],⟨areaIndex (4,6,8),true,(244623/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 573, 5, 575, 542],⟨areaIndex (5,6,8),true,(259681/1000000)⟩⟩, .regular ⟨.polynomial 16,[620, 43, 14, 602, 547],⟨areaIndex (0,2,9),true,(53227/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 3, 593, 623, 8, 615, 552],⟨areaIndex (0,2,6),true,(11129/62500)⟩⟩, .regular ⟨.polynomial 22,[588, 21, 583, 603, 46, 601, 556],⟨areaIndex (4,7,8),true,(32893/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(32893/200000)⟩, ⟨areaIndex (0,2,6),true,(11129/62500)⟩, ⟨areaIndex (0,2,9),true,(53227/500000)⟩,
   ⟨areaIndex (5,6,8),true,(259681/1000000)⟩, ⟨areaIndex (4,6,8),true,(244623/1000000)⟩, ⟨areaIndex (0,4,6),true,(131469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(105267/1000000)⟩, ⟨areaIndex (3,6,9),true,(365793/1000000)⟩, ⟨areaIndex (3,5,9),true,(172323/500000)⟩,
   ⟨areaIndex (2,6,8),true,(83053/250000)⟩, ⟨areaIndex (1,2,4),true,(21599/50000)⟩, ⟨areaIndex (1,2,3),true,(82873/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 73,[58, 22, 584, 603, 45, 602, 557],⟨areaIndex (5,7,8),true,(90743/500000)⟩⟩, .regular ⟨.polynomial 23,[565, 605, 55, 57, 40, 603, 553],⟨areaIndex (4,6,7),true,(174157/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[566, 605, 568, 58, 40, 604, 554],⟨areaIndex (5,6,7),true,(87821/500000)⟩⟩, .regular ⟨.polynomial 69,[585, 22, 618, 60, 15, 592, 565],⟨areaIndex (2,5,7),true,(118019/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[623, 588, 584, 23, 27, 593, 17],⟨areaIndex (2,3,7),true,(38669/250000)⟩⟩, .regular ⟨.polynomial 29,[633, 43, 622, 19, 630, 13, 563],⟨areaIndex (1,3,6),true,(187397/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[627, 570, 52, 35, 8, 4, 566],⟨areaIndex (2,6,7),true,(57081/500000)⟩⟩, .regular ⟨.polynomial 32,[626, 573, 589, 60, 622, 31, 568],⟨areaIndex (4,7,9),true,(5259/50000)⟩⟩,
   .regular ⟨.polynomial 33,[627, 572, 13, 32, 625, 0, 59],⟨areaIndex (0,7,9),true,(19443/125000)⟩⟩, .regular ⟨.polynomial 34,[613, 573, 609, 33, 3, 1, 60],⟨areaIndex (1,7,9),true,(169089/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[572, 627, 15],⟨areaIndex (3,4,6),false,(149641/250000)⟩⟩, .regular ⟨.polynomial 67,[611, 46, 9],⟨areaIndex (1,4,7),true,(40261/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(40261/100000)⟩, ⟨areaIndex (3,4,6),false,(149641/250000)⟩, ⟨areaIndex (1,7,9),true,(169089/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(19443/125000)⟩, ⟨areaIndex (4,7,9),true,(5259/50000)⟩, ⟨areaIndex (2,6,7),true,(57081/500000)⟩,
   ⟨areaIndex (1,3,6),true,(187397/1000000)⟩, ⟨areaIndex (2,3,7),true,(38669/250000)⟩, ⟨areaIndex (2,5,7),true,(118019/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(87821/500000)⟩, ⟨areaIndex (4,6,7),true,(174157/1000000)⟩, ⟨areaIndex (5,7,8),true,(90743/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 40,[601, 596, 12],⟨areaIndex (2,4,8),true,(70093/200000)⟩⟩, .regular ⟨.polynomial 41,[602, 596, 5],⟨areaIndex (2,4,9),true,(14559/50000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 598, 13],⟨areaIndex (2,5,8),true,(78501/200000)⟩⟩, .regular ⟨.polynomial 42,[8, 599, 43],⟨areaIndex (2,6,8),true,(332217/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[596, 593, 20],⟨areaIndex (3,4,6),true,(430623/1000000)⟩⟩, .regular ⟨.polynomial 45,[596, 594, 20],⟨areaIndex (3,5,6),true,(445681/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 10, 582],⟨areaIndex (4,6,9),true,(372337/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 585, 583],⟨areaIndex (5,6,9),true,(180821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[582, 3, 25, 637, 241, 622, 8],⟨areaIndex (1,6,7),true,(27091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[51, 19, 50, 26, 644, 36, 11],⟨areaIndex (1,6,9),true,(223929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[579, 17, 624, 40, 647, 23, 639],⟨areaIndex (0,6,7),true,(104399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[580, 18, 625, 41, 619, 7, 600],⟨areaIndex (6,7,8),true,(1954/15625)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(1954/15625)⟩, ⟨areaIndex (0,6,7),true,(104399/1000000)⟩, ⟨areaIndex (1,6,9),true,(223929/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(27091/200000)⟩, ⟨areaIndex (5,6,9),true,(180821/500000)⟩, ⟨areaIndex (4,6,9),true,(372337/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(445681/1000000)⟩, ⟨areaIndex (3,4,6),true,(430623/1000000)⟩, ⟨areaIndex (2,6,8),true,(332217/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(78501/200000)⟩, ⟨areaIndex (2,4,9),true,(14559/50000)⟩, ⟨areaIndex (2,4,8),true,(70093/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[578, 7, 624, 18, 578],⟨areaIndex (1,3,6),false,(37039/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[575, 6, 3, 625, 651, 640, 41],⟨areaIndex (0,5,6),true,(31317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[47, 2, 610, 19, 616, 33, 32],⟨areaIndex (3,7,9),true,(142861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[16, 31, 604, 607, 646, 644],⟨areaIndex (0,3,8),true,(122277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[569, 592, 20, 26, 649, 29, 30],⟨areaIndex (0,2,7),true,(97271/500000)⟩⟩, .regular ⟨.polynomial 48,[6, 593],⟨areaIndex (0,4,9),true,(704249/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 594],⟨areaIndex (0,5,9),true,(704249/1000000)⟩⟩, .regular ⟨.polynomial 0,[593, 3, 611],⟨areaIndex (0,4,8),false,(151939/250000)⟩⟩,
   .regular ⟨.polynomial 51,[649, 6, 14],⟨areaIndex (0,3,5),true,(347633/500000)⟩⟩, .regular ⟨.polynomial 53,[26, 617, 9],⟨areaIndex (2,6,8),true,(166109/500000)⟩⟩,
   .regular ⟨.polynomial 58,[649, 602, 4, 606, 2],⟨areaIndex (4,5,9),true,(30499/250000)⟩⟩, .regular ⟨.polynomial 66,[660, 18, 652, 635, 10],⟨areaIndex (0,4,6),true,(65737/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(65737/500000)⟩, ⟨areaIndex (4,5,9),true,(30499/250000)⟩, ⟨areaIndex (2,6,8),true,(166109/500000)⟩,
   ⟨areaIndex (0,3,5),true,(347633/500000)⟩, ⟨areaIndex (0,4,8),false,(151939/250000)⟩, ⟨areaIndex (0,5,9),true,(704249/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704249/1000000)⟩, ⟨areaIndex (0,2,7),true,(97271/500000)⟩, ⟨areaIndex (0,3,8),true,(122277/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(142861/1000000)⟩, ⟨areaIndex (0,5,6),true,(31317/200000)⟩, ⟨areaIndex (1,3,6),false,(37039/100000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 14,[23, 613, 2, 616, 582],⟨areaIndex (4,6,8),true,(122313/500000)⟩⟩, .regular ⟨.polynomial 15,[22, 614, 3, 616, 583],⟨areaIndex (5,6,8),true,(25969/100000)⟩⟩,
   .regular ⟨.polynomial 16,[661, 24, 8, 643, 588],⟨areaIndex (0,2,9),true,(21291/200000)⟩⟩, .regular ⟨.polynomial 23,[603, 643, 31, 33, 20, 641, 591],⟨areaIndex (4,6,7),true,(174163/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[604, 643, 606, 34, 20, 642, 592],⟨areaIndex (5,6,7),true,(43911/250000)⟩⟩, .regular ⟨.polynomial 76,[656, 19, 6, 666, 10, 641, 601],⟨areaIndex (1,5,6),true,(27743/250000)⟩⟩,
   .regular ⟨.polynomial 69,[624, 13, 657, 37, 9, 631, 604],⟨areaIndex (2,5,7),true,(118023/1000000)⟩⟩, .regular ⟨.polynomial 27,[662, 627, 623, 14, 15, 632, 11],⟨areaIndex (2,3,7),true,(154677/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[665, 608, 30, 21, 5, 4, 604],⟨areaIndex (2,6,7),true,(22833/200000)⟩⟩, .regular ⟨.polynomial 32,[664, 611, 627, 36, 660, 18, 606],⟨areaIndex (4,7,9),true,(52591/500000)⟩⟩,
   .regular ⟨.polynomial 33,[665, 610, 10, 19, 663, 0, 35],⟨areaIndex (0,7,9),true,(155549/1000000)⟩⟩, .regular ⟨.polynomial 74,[609, 664, 11],⟨areaIndex (3,4,6),false,(598559/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(598559/1000000)⟩, ⟨areaIndex (0,7,9),true,(155549/1000000)⟩, ⟨areaIndex (4,7,9),true,(52591/500000)⟩,
   ⟨areaIndex (2,6,7),true,(22833/200000)⟩, ⟨areaIndex (2,3,7),true,(154677/1000000)⟩, ⟨areaIndex (2,5,7),true,(118023/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(27743/250000)⟩, ⟨areaIndex (5,6,7),true,(43911/250000)⟩, ⟨areaIndex (4,6,7),true,(174163/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(21291/200000)⟩, ⟨areaIndex (5,6,8),true,(25969/100000)⟩, ⟨areaIndex (4,6,8),true,(122313/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 70,[22, 25, 7],⟨areaIndex (0,5,7),true,(109157/250000)⟩⟩, .regular ⟨.polynomial 67,[649, 28, 9],⟨areaIndex (1,4,7),true,(201309/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 29, 9],⟨areaIndex (1,5,7),true,(422071/1000000)⟩⟩, .regular ⟨.polynomial 77,[7, 6, 77],⟨areaIndex (2,3,6),true,(398781/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[641, 635, 6],⟨areaIndex (2,4,9),true,(145591/500000)⟩⟩, .regular ⟨.polynomial 78,[10, 636, 619],⟨areaIndex (2,5,9),true,(304023/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 638, 30],⟨areaIndex (2,6,8),true,(332221/1000000)⟩⟩, .regular ⟨.polynomial 43,[635, 632, 18],⟨areaIndex (3,4,6),true,(215313/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 622, 620],⟨areaIndex (5,6,9),true,(90411/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[619, 1, 21, 674, 278, 659, 7],⟨areaIndex (1,6,7),true,(4233/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[620, 2, 22, 675, 619, 640],⟨areaIndex (3,5,6),false,(627633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[617, 625, 12, 10, 686, 660, 609],⟨areaIndex (1,4,7),false,(305377/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(305377/500000)⟩, ⟨areaIndex (3,5,6),false,(627633/1000000)⟩, ⟨areaIndex (1,6,7),true,(4233/31250)⟩,
   ⟨areaIndex (5,6,9),true,(90411/250000)⟩, ⟨areaIndex (3,4,6),true,(215313/500000)⟩, ⟨areaIndex (2,6,8),true,(332221/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(304023/1000000)⟩, ⟨areaIndex (2,4,9),true,(145591/500000)⟩, ⟨areaIndex (2,3,6),true,(398781/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(422071/1000000)⟩, ⟨areaIndex (1,4,7),true,(201309/500000)⟩, ⟨areaIndex (0,5,7),true,(109157/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[0, 20, 2, 660, 665, 7, 643],⟨areaIndex (2,6,9),true,(136953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[13, 24, 638, 641, 656, 9],⟨areaIndex (2,3,8),true,(42447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[3, 24, 639, 641, 664, 11, 4],⟨areaIndex (1,7,8),true,(148051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[4, 25, 640, 642, 653, 9, 2],⟨areaIndex (2,8,9),true,(130781/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(130781/1000000)⟩, ⟨areaIndex (1,7,8),true,(148051/1000000)⟩, ⟨areaIndex (2,3,8),true,(42447/250000)⟩,
   ⟨areaIndex (2,6,9),true,(136953/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(77559/100000)⟩, ⟨areaIndex (1,4,7),true,(201309/500000)⟩, ⟨areaIndex (1,7,8),true,(148051/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(42447/250000)⟩, ⟨areaIndex (2,6,8),true,(332221/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(130781/1000000)⟩, ⟨areaIndex (5,6,9),true,(90411/250000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpmStage1
