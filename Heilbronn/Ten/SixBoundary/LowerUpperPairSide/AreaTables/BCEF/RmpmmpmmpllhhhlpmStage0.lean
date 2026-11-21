module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHLpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((23981/200000),(937353/4000000)), ((105987/1000000),(266491/1000000)), ((1382651/2000000),(881577/1000000)), ((131659/200000),(907/1000)), ((105987/1000000),(266491/1000000)), ((162781/200000),(199473/200000)), ((198987/1000000),(505449/1000000)), ((320037/1000000),(2667/4000)), ((459049/1000000),(769289/1000000)), ((42581/200000),(111141/200000)), ((352143/500000),(87867/100000)), ((118417/200000),(416869/500000)), ((840151/1000000),(1)), ((23981/200000),(680741/2000000))]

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
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,6,8) false,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(1093189270857/2000000000000)⟩, ⟨areaIndex (4,6,9),false,(558168913047/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,6),false,(599246761519/1000000000000)⟩, ⟨areaIndex (2,5,6),false,(398654117001/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(129768346087/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩, ⟨areaIndex (1,5,9),false,(1855464247857/2000000000000)⟩, ⟨areaIndex (1,4,9),false,(894013/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140734632447/200000000000)⟩, ⟨areaIndex (1,3,5),false,(197557496949/200000000000)⟩, ⟨areaIndex (1,3,4),false,(894013/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(32331942771/50000000000)⟩, ⟨areaIndex (1,2,4),false,(77559/100000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(43873/50000)⟩, ⟨areaIndex (0,5,7),false,(33751016297/50000000000)⟩, ⟨areaIndex (0,4,9),false,(176019/200000)⟩,
   ⟨areaIndex (0,3,9),false,(157419/200000)⟩, ⟨areaIndex (0,3,5),false,(43873/50000)⟩, ⟨areaIndex (0,3,4),false,(82303265907/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(635849/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,6),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(34514467983/100000000000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(87559/200000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105987/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(77243633549/100000000000)⟩, ⟨areaIndex (1,3,4),true,(733509/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(271925517753/2000000000000)⟩, ⟨areaIndex (1,2,4),true,(849669/2000000)⟩,
   ⟨areaIndex (1,2,3),true,(111866570871/400000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(816361496181/2000000000000)⟩, ⟨areaIndex (0,5,6),true,(461304995529/4000000000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(1518040849933/4000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(20543874371/50000000000)⟩, ⟨areaIndex (0,2,4),true,(4433266402019/8000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(98421547189/200000000000)⟩, ⟨areaIndex (0,1,9),true,(20147661131/200000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105987/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(17696734093/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (129768346087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 8]), ((-1),[0, 8])] (33751016297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (157419/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (635849/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (34514467983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (77243633549/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (271925517753/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (111866570871/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (816361496181/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (461304995529/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (20543874371/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20147661131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,6,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,5,6,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 1 4 5 6

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 4 6 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 6 1 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 6 1 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 2 4 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 2 4 6 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 3 2 5 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 3 4 6 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 3 5 6 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 4 0 3 5 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 7 0 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 7 1 3 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 6 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 1 3 6

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 6 7 0 1 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 6 7 0 2 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 0 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 0 3 4 6

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 1 3 4 6

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,6,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,6,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,6,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,6,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,4,6,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,4,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,6,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (4,6,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (5,6,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,3,5) 6

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,3,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,6,8) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (3,4,6) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,6,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (6,8,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨0,3,5,6,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,5,6,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 0 3 4 5 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 7 0 3 4 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 5 9 0 1 4 6

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,4,6,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,5,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def terms71 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms72 : SignedPoly := [((-1),[(6,8,9),(5,6,9)]), ((1023/1000),[(6,8,9)]), ((-1023/1000),[(5,8,9)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 4) (d := 5) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms73 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .fan (3,5,9) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨6,0,1,3,4⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def terms76 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation77 : Relation := .fan (1,2,4) 6

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,5,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,3,4,6)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,5,6,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 1 6 0 4 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (2,5,7,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   clause71_holds S hs,
   clause72_holds S hs,
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   clause76_holds S hs,
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 78, 40],⟨areaIndex (0,4,8),false,(637033/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 53, 41],⟨areaIndex (2,4,8),false,(653577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 72, 74, 73, 18],⟨areaIndex (0,6,9),true,(111503/1000000)⟩⟩, .regular ⟨.polynomial 3,[86, 48, 85, 53, 1],⟨areaIndex (0,2,7),true,(68659/500000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 46, 83, 69, 24],⟨areaIndex (1,3,6),true,(71437/500000)⟩⟩, .regular ⟨.polynomial 5,[95, 46, 86, 68, 16],⟨areaIndex (0,3,7),true,(6371/50000)⟩⟩,
   .regular ⟨.polynomial 6,[87, 41, 85, 46, 9],⟨areaIndex (0,3,8),true,(61069/500000)⟩⟩, .regular ⟨.polynomial 7,[72, 42, 2, 47, 10],⟨areaIndex (1,3,8),true,(13601/100000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 43, 61, 48, 13],⟨areaIndex (3,4,6),true,(69731/200000)⟩⟩, .regular ⟨.polynomial 9,[63, 44, 62, 47, 14],⟨areaIndex (3,5,6),true,(69731/200000)⟩⟩,
   .regular ⟨.polynomial 10,[99, 1, 91, 70, 21],⟨areaIndex (0,4,6),true,(113527/1000000)⟩⟩, .regular ⟨.polynomial 11,[94, 54, 88, 66, 31],⟨areaIndex (2,4,5),true,(141037/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(141037/1000000)⟩, ⟨areaIndex (0,4,6),true,(113527/1000000)⟩, ⟨areaIndex (3,5,6),true,(69731/200000)⟩,
   ⟨areaIndex (3,4,6),true,(69731/200000)⟩, ⟨areaIndex (1,3,8),true,(13601/100000)⟩, ⟨areaIndex (0,3,8),true,(61069/500000)⟩,
   ⟨areaIndex (0,3,7),true,(6371/50000)⟩, ⟨areaIndex (1,3,6),true,(71437/500000)⟩, ⟨areaIndex (0,2,7),true,(68659/500000)⟩,
   ⟨areaIndex (0,6,9),true,(111503/1000000)⟩, ⟨areaIndex (2,4,8),false,(653577/1000000)⟩, ⟨areaIndex (0,4,8),false,(637033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 47, 58, 52, 17],⟨areaIndex (4,6,8),true,(49987/250000)⟩⟩, .regular ⟨.polynomial 13,[60, 48, 59, 51, 18],⟨areaIndex (5,6,8),true,(4473/20000)⟩⟩,
   .regular ⟨.polynomial 14,[99, 62, 89, 80, 22],⟨areaIndex (0,2,9),true,(103631/1000000)⟩⟩, .regular ⟨.polynomial 15,[87, 37, 12, 39, 15],⟨areaIndex (0,7,9),true,(137051/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 38, 50, 40, 16],⟨areaIndex (3,7,9),true,(101563/1000000)⟩⟩, .regular ⟨.polynomial 17,[78, 96, 48, 107, 77, 97, 37],⟨areaIndex (1,5,6),true,(13799/125000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 99, 45, 97, 46, 12, 36],⟨areaIndex (4,6,7),true,(27631/200000)⟩⟩, .regular ⟨.polynomial 19,[88, 8, 74, 106, 87, 98, 30],⟨areaIndex (0,2,6),true,(1519/10000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 107, 78, 99, 82, 9, 31],⟨areaIndex (0,6,9),true,(27329/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 5, 51, 6, 71, 93, 38],⟨areaIndex (2,5,7),true,(13281/125000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 88, 44, 90, 49, 89, 23],⟨areaIndex (1,2,7),true,(14557/125000)⟩⟩, .regular ⟨.polynomial 23,[73, 15, 68, 88, 72, 86, 37],⟨areaIndex (4,7,8),true,(38477/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(38477/250000)⟩, ⟨areaIndex (1,2,7),true,(14557/125000)⟩, ⟨areaIndex (2,5,7),true,(13281/125000)⟩,
   ⟨areaIndex (0,6,9),true,(27329/200000)⟩, ⟨areaIndex (0,2,6),true,(1519/10000)⟩, ⟨areaIndex (4,6,7),true,(27631/200000)⟩,
   ⟨areaIndex (1,5,6),true,(13799/125000)⟩, ⟨areaIndex (3,7,9),true,(101563/1000000)⟩, ⟨areaIndex (0,7,9),true,(137051/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(103631/1000000)⟩, ⟨areaIndex (5,6,8),true,(4473/20000)⟩, ⟨areaIndex (4,6,8),true,(49987/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2, 16, 69, 88, 71, 87, 38],⟨areaIndex (5,7,8),true,(21323/125000)⟩⟩, .regular ⟨.polynomial 25,[47, 90, 52, 20, 53, 88, 34],⟨areaIndex (4,6,7),true,(152699/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 90, 50, 21, 51, 89, 35],⟨areaIndex (5,6,7),true,(39461/250000)⟩⟩, .regular ⟨.polynomial 27,[107, 87, 17, 116, 106, 88, 38],⟨areaIndex (0,5,6),true,(15569/125000)⟩⟩,
   .regular ⟨.polynomial 28,[109, 73, 68, 24, 21, 78, 27],⟨areaIndex (2,3,7),true,(69597/500000)⟩⟩, .regular ⟨.polynomial 29,[72, 6, 90, 0, 93, 79, 40],⟨areaIndex (2,5,7),true,(108969/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[120, 61, 110, 90, 118, 21, 40],⟨areaIndex (0,4,6),true,(114827/1000000)⟩⟩, .regular ⟨.polynomial 31,[121, 56, 110, 88, 118, 68, 46],⟨areaIndex (1,3,6),true,(511/3125)⟩⟩,
   .regular ⟨.polynomial 32,[121, 54, 90, 103, 117, 6, 49],⟨areaIndex (1,6,7),true,(102013/1000000)⟩⟩, .regular ⟨.polynomial 33,[116, 55, 81, 104, 18, 7, 50],⟨areaIndex (2,6,7),true,(5301/50000)⟩⟩,
   .regular ⟨.polynomial 34,[115, 58, 77, 18, 111, 17, 53],⟨areaIndex (4,7,9),true,(19769/200000)⟩⟩, .regular ⟨.polynomial 35,[116, 57, 4, 18, 114, 0, 38],⟨areaIndex (0,7,9),true,(71253/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(71253/500000)⟩, ⟨areaIndex (4,7,9),true,(19769/200000)⟩, ⟨areaIndex (2,6,7),true,(5301/50000)⟩,
   ⟨areaIndex (1,6,7),true,(102013/1000000)⟩, ⟨areaIndex (1,3,6),true,(511/3125)⟩, ⟨areaIndex (0,4,6),true,(114827/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(108969/1000000)⟩, ⟨areaIndex (2,3,7),true,(69597/500000)⟩, ⟨areaIndex (0,5,6),true,(15569/125000)⟩,
   ⟨areaIndex (5,6,7),true,(39461/250000)⟩, ⟨areaIndex (4,6,7),true,(152699/1000000)⟩, ⟨areaIndex (5,7,8),true,(21323/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[101, 58, 96, 19, 4, 1, 39],⟨areaIndex (1,7,9),true,(156571/1000000)⟩⟩, .regular ⟨.polynomial 37,[57, 30, 77],⟨areaIndex (0,4,8),false,(121579/200000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 109, 12],⟨areaIndex (0,4,7),true,(180263/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 102, 10],⟨areaIndex (1,2,3),true,(6973/20000)⟩⟩,
   .regular ⟨.polynomial 40,[103, 3, 23],⟨areaIndex (1,3,9),true,(175567/500000)⟩⟩, .regular ⟨.polynomial 41,[23, 8, 14],⟨areaIndex (1,5,7),true,(370249/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 8, 78],⟨areaIndex (2,3,6),true,(169107/500000)⟩⟩, .regular ⟨.polynomial 43,[93, 88, 19],⟨areaIndex (2,4,8),true,(84977/250000)⟩⟩,
   .regular ⟨.polynomial 44,[94, 88, 9],⟨areaIndex (2,4,9),true,(56969/200000)⟩⟩, .regular ⟨.polynomial 45,[15, 90, 20],⟨areaIndex (2,5,8),true,(372553/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 91, 69],⟨areaIndex (2,6,8),true,(14601/50000)⟩⟩, .regular ⟨.polynomial 47,[87, 82, 34],⟨areaIndex (3,4,6),true,(96487/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(96487/250000)⟩, ⟨areaIndex (2,6,8),true,(14601/50000)⟩, ⟨areaIndex (2,5,8),true,(372553/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(56969/200000)⟩, ⟨areaIndex (2,4,8),true,(84977/250000)⟩, ⟨areaIndex (2,3,6),true,(169107/500000)⟩,
   ⟨areaIndex (1,5,7),true,(370249/1000000)⟩, ⟨areaIndex (1,3,9),true,(175567/500000)⟩, ⟨areaIndex (1,2,3),true,(6973/20000)⟩,
   ⟨areaIndex (0,4,7),true,(180263/500000)⟩, ⟨areaIndex (0,4,8),false,(121579/200000)⟩, ⟨areaIndex (1,7,9),true,(156571/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[88, 81, 24],⟨areaIndex (3,4,7),true,(84977/250000)⟩⟩, .regular ⟨.polynomial 49,[87, 84, 35],⟨areaIndex (3,5,6),true,(8193/20000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 15, 72],⟨areaIndex (4,6,9),true,(10767/31250)⟩⟩, .regular ⟨.polynomial 51,[24, 75, 73],⟨areaIndex (5,6,9),true,(85961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[72, 4, 21, 131, 143, 12, 120],⟨areaIndex (1,2,6),true,(166163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,3, false⟩,[73, 5, 22, 132, 143, 118],⟨areaIndex (1,3,6),true,(16587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,9, false⟩,[74, 6, 23, 133, 139, 13, 112],⟨areaIndex (1,6,9),true,(202709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[75, 95, 131, 48, 144, 66],⟨areaIndex (1,4,8),false,(129669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[76, 96, 132, 49, 140, 111],⟨areaIndex (2,3,8),true,(39649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[76, 7, 29, 136, 143, 120, 15],⟨areaIndex (1,6,7),true,(7649/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[77, 96, 131, 51, 144, 121, 16],⟨areaIndex (1,7,8),true,(131591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[78, 97, 132, 52, 142, 65, 47],⟨areaIndex (2,4,8),false,(277681/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(277681/500000)⟩, ⟨areaIndex (1,7,8),true,(131591/1000000)⟩, ⟨areaIndex (1,6,7),true,(7649/62500)⟩,
   ⟨areaIndex (2,3,8),true,(39649/250000)⟩, ⟨areaIndex (1,4,8),false,(129669/200000)⟩, ⟨areaIndex (1,6,9),true,(202709/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(16587/100000)⟩, ⟨areaIndex (1,2,6),true,(166163/1000000)⟩, ⟨areaIndex (5,6,9),true,(85961/250000)⟩,
   ⟨areaIndex (4,6,9),true,(10767/31250)⟩, ⟨areaIndex (3,5,6),true,(8193/20000)⟩, ⟨areaIndex (3,4,7),true,(84977/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[77, 25, 24, 21, 151, 128, 126],⟨areaIndex (1,2,7),true,(146731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[76, 9, 40, 33, 137, 90, 87],⟨areaIndex (4,6,8),true,(25659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[76, 33, 125, 1, 149, 42, 141],⟨areaIndex (0,6,7),true,(25223/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[77, 34, 126, 2, 119, 16, 98],⟨areaIndex (6,7,8),true,(119669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[76, 109, 5, 3, 23, 115, 96],⟨areaIndex (3,7,9),true,(32531/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[77, 110, 6, 4, 126, 53, 94],⟨areaIndex (4,5,7),true,(104643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[77, 18, 126, 12, 154, 146, 143],⟨areaIndex (0,5,6),true,(155519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[11, 5, 123, 127, 79, 7],⟨areaIndex (2,6,8),false,(540791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[12, 6, 124, 128, 131, 19, 101],⟨areaIndex (3,6,7),true,(128417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[77, 18, 14, 129, 78, 71],⟨areaIndex (3,6,9),false,(628281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[77, 18, 15, 52, 129, 99, 96],⟨areaIndex (4,6,8),true,(22079/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[11, 47, 116, 121, 126, 14],⟨areaIndex (2,3,7),true,(71387/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(71387/500000)⟩, ⟨areaIndex (4,6,8),true,(22079/100000)⟩, ⟨areaIndex (3,6,9),false,(628281/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(128417/1000000)⟩, ⟨areaIndex (2,6,8),false,(540791/1000000)⟩, ⟨areaIndex (0,5,6),true,(155519/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(104643/1000000)⟩, ⟨areaIndex (3,7,9),true,(32531/250000)⟩, ⟨areaIndex (6,7,8),true,(119669/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(25223/250000)⟩, ⟨areaIndex (4,6,8),true,(25659/125000)⟩, ⟨areaIndex (1,2,7),true,(146731/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[75, 1, 107, 112, 127, 29],⟨areaIndex (2,3,8),true,(80097/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[3, 95, 8, 4, 163, 160, 158],⟨areaIndex (0,1,7),true,(10701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[75, 96, 39, 48, 157, 54, 59],⟨areaIndex (0,2,7),true,(46811/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[76, 97, 40, 49, 143, 22, 141],⟨areaIndex (1,2,7),true,(32249/200000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 98],⟨areaIndex (0,4,9),true,(350371/500000)⟩⟩, .regular ⟨.polynomial 53,[14, 99],⟨areaIndex (0,5,9),true,(350371/500000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 100],⟨areaIndex (1,5,9),true,(361117/500000)⟩⟩, .regular ⟨.polynomial 55,[98, 158, 12],⟨areaIndex (3,5,6),false,(628941/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[74, 44, 15],⟨areaIndex (0,3,9),true,(8001/20000)⟩⟩, .regular ⟨.polynomial 57,[5, 144, 9],⟨areaIndex (1,2,3),true,(397019/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[48, 127, 18],⟨areaIndex (2,6,8),true,(318689/1000000)⟩⟩, .regular ⟨.polynomial 59,[123, 118, 12],⟨areaIndex (3,4,6),true,(40679/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(40679/100000)⟩, ⟨areaIndex (2,6,8),true,(318689/1000000)⟩, ⟨areaIndex (1,2,3),true,(397019/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(8001/20000)⟩, ⟨areaIndex (3,5,6),false,(628941/1000000)⟩, ⟨areaIndex (1,5,9),true,(361117/500000)⟩,
   ⟨areaIndex (0,5,9),true,(350371/500000)⟩, ⟨areaIndex (0,4,9),true,(350371/500000)⟩, ⟨areaIndex (1,2,7),true,(32249/200000)⟩,
   ⟨areaIndex (0,2,7),true,(46811/250000)⟩, ⟨areaIndex (0,1,7),true,(10701/100000)⟩, ⟨areaIndex (2,3,8),true,(80097/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[15, 19, 106],⟨areaIndex (3,6,9),true,(351541/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 107, 106],⟨areaIndex (6,8,9),true,(305669/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[165, 8, 5, 19, 105],⟨areaIndex (0,6,9),true,(72587/500000)⟩⟩, .regular ⟨.polynomial 63,[142, 132, 14, 137, 27],⟨areaIndex (2,3,7),true,(143041/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[178, 4, 167, 153, 108],⟨areaIndex (1,3,6),true,(170351/1000000)⟩⟩, .regular ⟨.polynomial 5,[179, 40, 170, 152, 100],⟨areaIndex (0,3,7),true,(139477/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[155, 125, 1, 130, 93],⟨areaIndex (1,3,8),true,(70137/500000)⟩⟩, .regular ⟨.polynomial 64,[129, 6, 128, 126, 11],⟨areaIndex (3,8,9),true,(6187/62500)⟩⟩,
   .regular ⟨.polynomial 10,[181, 8, 173, 152, 103],⟨areaIndex (0,4,6),true,(120419/1000000)⟩⟩, .regular ⟨.polynomial 65,[170, 119, 16, 122, 55],⟨areaIndex (4,5,9),true,(15179/125000)⟩⟩,
   .regular ⟨.polynomial 12,[50, 129, 11, 134, 99],⟨areaIndex (4,6,8),true,(47199/200000)⟩⟩, .regular ⟨.polynomial 13,[49, 130, 12, 133, 100],⟨areaIndex (5,6,8),true,(247693/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(247693/1000000)⟩, ⟨areaIndex (4,6,8),true,(47199/200000)⟩, ⟨areaIndex (4,5,9),true,(15179/125000)⟩,
   ⟨areaIndex (0,4,6),true,(120419/1000000)⟩, ⟨areaIndex (3,8,9),true,(6187/62500)⟩, ⟨areaIndex (1,3,8),true,(70137/500000)⟩,
   ⟨areaIndex (0,3,7),true,(139477/1000000)⟩, ⟨areaIndex (1,3,6),true,(170351/1000000)⟩, ⟨areaIndex (2,3,7),true,(143041/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(72587/500000)⟩, ⟨areaIndex (6,8,9),true,(305669/1000000)⟩, ⟨areaIndex (3,6,9),true,(351541/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[181, 51, 19, 162, 104],⟨areaIndex (0,2,9),true,(104991/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 119, 10, 121, 97],⟨areaIndex (0,7,9),true,(143927/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[127, 17, 124, 178, 4, 91, 118],⟨areaIndex (5,8,9),true,(35411/250000)⟩⟩, .regular ⟨.polynomial 19,[17, 6, 154, 186, 167, 178, 110],⟨areaIndex (0,2,6),true,(169863/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 2, 34, 3, 150, 22, 117],⟨areaIndex (2,5,7),true,(21919/200000)⟩⟩, .regular ⟨.polynomial 23,[151, 10, 146, 166, 57, 164, 115],⟨areaIndex (4,7,8),true,(162641/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 11, 147, 166, 56, 165, 116],⟨areaIndex (5,7,8),true,(87793/500000)⟩⟩, .regular ⟨.polynomial 25,[125, 168, 68, 14, 52, 166, 112],⟨areaIndex (4,6,7),true,(20801/125000)⟩⟩,
   .regular ⟨.polynomial 26,[126, 168, 128, 15, 52, 167, 113],⟨areaIndex (5,6,7),true,(34009/200000)⟩⟩, .regular ⟨.polynomial 67,[148, 30, 182, 17, 185, 155, 125],⟨areaIndex (2,5,7),true,(5787/50000)⟩⟩,
   .regular ⟨.polynomial 28,[187, 151, 146, 31, 99, 156, 68],⟨areaIndex (2,3,7),true,(4797/31250)⟩⟩, .regular ⟨.polynomial 31,[197, 55, 186, 28, 194, 144, 122],⟨areaIndex (1,3,6),true,(17959/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(17959/100000)⟩, ⟨areaIndex (2,3,7),true,(4797/31250)⟩, ⟨areaIndex (2,5,7),true,(5787/50000)⟩,
   ⟨areaIndex (5,6,7),true,(34009/200000)⟩, ⟨areaIndex (4,6,7),true,(20801/125000)⟩, ⟨areaIndex (5,7,8),true,(87793/500000)⟩,
   ⟨areaIndex (4,7,8),true,(162641/1000000)⟩, ⟨areaIndex (2,5,7),true,(21919/200000)⟩, ⟨areaIndex (0,2,6),true,(169863/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(35411/250000)⟩, ⟨areaIndex (0,7,9),true,(143927/1000000)⟩, ⟨areaIndex (0,2,9),true,(104991/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 68,[197, 56, 168, 30, 195, 14, 115],⟨areaIndex (0,4,6),true,(1217/10000)⟩⟩, .regular ⟨.polynomial 33,[192, 131, 64, 46, 12, 5, 126],⟨areaIndex (2,6,7),true,(111063/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[191, 134, 153, 12, 187, 45, 129],⟨areaIndex (4,7,9),true,(102601/1000000)⟩⟩, .regular ⟨.polynomial 35,[192, 133, 2, 46, 190, 0, 114],⟨areaIndex (0,7,9),true,(30011/200000)⟩⟩,
   .regular ⟨.polynomial 36,[177, 134, 172, 47, 4, 1, 115],⟨areaIndex (1,7,9),true,(8239/50000)⟩⟩, .regular ⟨.polynomial 39,[37, 176, 6],⟨areaIndex (1,2,3),true,(407749/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[177, 1, 49],⟨areaIndex (1,3,9),true,(6061/15625)⟩⟩, .regular ⟨.polynomial 69,[175, 57, 11],⟨areaIndex (1,4,7),true,(11931/31250)⟩⟩,
   .regular ⟨.polynomial 43,[166, 161, 14],⟨areaIndex (2,4,8),true,(348641/1000000)⟩⟩, .regular ⟨.polynomial 44,[167, 161, 6],⟨areaIndex (2,4,9),true,(288601/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 163, 15],⟨areaIndex (2,5,8),true,(192163/500000)⟩⟩, .regular ⟨.polynomial 46,[9, 164, 55],⟨areaIndex (2,6,8),true,(80933/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(80933/250000)⟩, ⟨areaIndex (2,5,8),true,(192163/500000)⟩, ⟨areaIndex (2,4,9),true,(288601/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(348641/1000000)⟩, ⟨areaIndex (1,4,7),true,(11931/31250)⟩, ⟨areaIndex (1,3,9),true,(6061/15625)⟩,
   ⟨areaIndex (1,2,3),true,(407749/1000000)⟩, ⟨areaIndex (1,7,9),true,(8239/50000)⟩, ⟨areaIndex (0,7,9),true,(30011/200000)⟩,
   ⟨areaIndex (4,7,9),true,(102601/1000000)⟩, ⟨areaIndex (2,6,7),true,(111063/1000000)⟩, ⟨areaIndex (0,4,6),true,(1217/10000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[160, 155, 25],⟨areaIndex (3,4,6),true,(84399/200000)⟩⟩, .regular ⟨.polynomial 48,[161, 154, 19],⟨areaIndex (3,4,7),true,(348641/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[160, 157, 26],⟨areaIndex (3,5,6),true,(433693/1000000)⟩⟩, .regular ⟨.polynomial 70,[161, 31, 24],⟨areaIndex (3,5,9),true,(83409/250000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 13, 146],⟨areaIndex (4,6,9),true,(362009/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 149, 147],⟨areaIndex (5,6,9),true,(71209/200000)⟩⟩,
   .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 66] ⟨areaIndex (2,4,6),true,(29597/200000)⟩, .support 72 ⟨areaIndex (6,8,9), areaIndex (5,6,9), areaIndex (5,8,9), (1023/1000)⟩ [41, 127] ⟨areaIndex (5,8,9),true,(35587/250000)⟩,
   .regular ⟨.polynomial 73,[14],⟨areaIndex (1,2,5),true,(407749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[149, 8, 20, 208, 55, 192, 13],⟨areaIndex (1,6,7),true,(26563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[149, 7, 63, 209, 221, 16, 1],⟨areaIndex (1,2,6),true,(2846/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[150, 8, 64, 210, 216, 16, 52],⟨areaIndex (1,6,9),true,(43501/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(43501/200000)⟩, ⟨areaIndex (1,2,6),true,(2846/15625)⟩, ⟨areaIndex (1,6,7),true,(26563/200000)⟩,
   ⟨areaIndex (1,2,5),true,(407749/1000000)⟩, ⟨areaIndex (5,8,9),true,(35587/250000)⟩, ⟨areaIndex (2,4,6),true,(29597/200000)⟩,
   ⟨areaIndex (5,6,9),true,(71209/200000)⟩, ⟨areaIndex (4,6,9),true,(362009/1000000)⟩, ⟨areaIndex (3,5,9),true,(83409/250000)⟩,
   ⟨areaIndex (3,5,6),true,(433693/1000000)⟩, ⟨areaIndex (3,4,7),true,(348641/1000000)⟩, ⟨areaIndex (3,4,6),true,(84399/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[146, 25, 195, 56, 219, 32, 211],⟨areaIndex (0,6,7),true,(1033/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[147, 26, 196, 57, 189, 13, 168],⟨areaIndex (6,7,8),true,(123919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[145, 13, 194, 26, 145],⟨areaIndex (1,3,6),false,(189509/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[79, 40, 191, 195, 198, 13, 168],⟨areaIndex (3,6,7),true,(129669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[144, 11, 4, 196, 224, 213, 58],⟨areaIndex (0,5,6),true,(7811/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[145, 12, 5, 197, 146, 139],⟨areaIndex (3,6,9),false,(15703/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[70, 4, 183, 28, 189, 53, 46],⟨areaIndex (3,7,9),true,(138691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[142, 44, 174, 179, 204, 31],⟨areaIndex (1,3,8),true,(35427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[60, 44, 175, 178, 146, 128, 13],⟨areaIndex (2,4,8),false,(137137/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[61, 45, 176, 179, 17, 56],⟨areaIndex (3,8,9),true,(20263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[4, 164, 3, 6, 232, 229, 227],⟨areaIndex (0,1,7),true,(107029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[144, 165, 32, 39, 226, 43, 46],⟨areaIndex (0,2,7),true,(95877/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(95877/500000)⟩, ⟨areaIndex (0,1,7),true,(107029/1000000)⟩, ⟨areaIndex (3,8,9),true,(20263/200000)⟩,
   ⟨areaIndex (2,4,8),false,(137137/250000)⟩, ⟨areaIndex (1,3,8),true,(35427/250000)⟩, ⟨areaIndex (3,7,9),true,(138691/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(15703/25000)⟩, ⟨areaIndex (0,5,6),true,(7811/50000)⟩, ⟨areaIndex (3,6,7),true,(129669/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(189509/500000)⟩, ⟨areaIndex (6,7,8),true,(123919/1000000)⟩, ⟨areaIndex (0,6,7),true,(1033/10000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[145, 166, 33, 40, 212, 13, 210],⟨areaIndex (1,2,7),true,(6587/40000)⟩⟩, .regular ⟨.polynomial 52,[12, 167],⟨areaIndex (0,4,9),true,(14063/20000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 168],⟨areaIndex (0,5,9),true,(14063/20000)⟩⟩, .regular ⟨.polynomial 54,[17, 169],⟨areaIndex (1,5,9),true,(146533/200000)⟩⟩,
   .regular ⟨.polynomial 55,[167, 227, 11],⟨areaIndex (3,5,6),false,(7853/12500)⟩⟩, .regular ⟨.polynomial 56,[59, 37, 10],⟨areaIndex (0,3,9),true,(428223/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 213, 43],⟨areaIndex (1,2,3),true,(411179/1000000)⟩⟩, .regular ⟨.polynomial 58,[41, 196, 17],⟨areaIndex (2,6,8),true,(163991/500000)⟩⟩,
   .regular ⟨.polynomial 74,[190, 10, 24],⟨areaIndex (3,5,9),true,(336663/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 14, 175],⟨areaIndex (3,6,9),true,(4517/12500)⟩⟩,
   .regular ⟨.polynomial 5,[244, 32, 235, 217, 165],⟨areaIndex (0,3,7),true,(70603/500000)⟩⟩, .regular ⟨.polynomial 64,[193, 1, 2, 190, 6],⟨areaIndex (3,8,9),true,(10333/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(10333/100000)⟩, ⟨areaIndex (0,3,7),true,(70603/500000)⟩, ⟨areaIndex (3,6,9),true,(4517/12500)⟩,
   ⟨areaIndex (3,5,9),true,(336663/1000000)⟩, ⟨areaIndex (2,6,8),true,(163991/500000)⟩, ⟨areaIndex (1,2,3),true,(411179/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(428223/1000000)⟩, ⟨areaIndex (3,5,6),false,(7853/12500)⟩, ⟨areaIndex (1,5,9),true,(146533/200000)⟩,
   ⟨areaIndex (0,5,9),true,(14063/20000)⟩, ⟨areaIndex (0,4,9),true,(14063/20000)⟩, ⟨areaIndex (1,2,7),true,(6587/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 65,[233, 182, 10, 185, 118],⟨areaIndex (4,5,9),true,(609/5000)⟩⟩, .regular ⟨.polynomial 75,[244, 36, 236, 217, 22],⟨areaIndex (0,4,6),true,(31591/250000)⟩⟩,
   .regular ⟨.polynomial 12,[41, 193, 6, 198, 163],⟨areaIndex (4,6,8),true,(121227/500000)⟩⟩, .regular ⟨.polynomial 13,[40, 194, 7, 197, 164],⟨areaIndex (5,6,8),true,(255241/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[245, 42, 14, 226, 168],⟨areaIndex (0,2,9),true,(21133/200000)⟩⟩, .regular ⟨.polynomial 66,[190, 11, 187, 241, 4, 154, 181],⟨areaIndex (5,8,9),true,(72441/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 4, 217, 249, 230, 241, 173],⟨areaIndex (0,2,6),true,(34901/200000)⟩⟩, .regular ⟨.polynomial 23,[213, 23, 208, 228, 46, 226, 177],⟨areaIndex (4,7,8),true,(41001/250000)⟩⟩,
   .regular ⟨.polynomial 24,[58, 24, 209, 228, 45, 227, 178],⟨areaIndex (5,7,8),true,(35729/200000)⟩⟩, .regular ⟨.polynomial 25,[187, 230, 54, 57, 40, 228, 174],⟨areaIndex (4,6,7),true,(170973/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[188, 230, 190, 58, 40, 229, 175],⟨areaIndex (5,6,7),true,(172879/1000000)⟩⟩, .regular ⟨.polynomial 67,[210, 23, 244, 60, 247, 217, 187],⟨areaIndex (2,5,7),true,(14679/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14679/125000)⟩, ⟨areaIndex (5,6,7),true,(172879/1000000)⟩, ⟨areaIndex (4,6,7),true,(170973/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(35729/200000)⟩, ⟨areaIndex (4,7,8),true,(41001/250000)⟩, ⟨areaIndex (0,2,6),true,(34901/200000)⟩,
   ⟨areaIndex (5,8,9),true,(72441/500000)⟩, ⟨areaIndex (0,2,9),true,(21133/200000)⟩, ⟨areaIndex (5,6,8),true,(255241/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(121227/500000)⟩, ⟨areaIndex (0,4,6),true,(31591/250000)⟩, ⟨areaIndex (4,5,9),true,(609/5000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[249, 213, 208, 24, 161, 218, 130],⟨areaIndex (2,3,7),true,(77097/500000)⟩⟩, .regular ⟨.polynomial 31,[259, 43, 248, 21, 256, 16, 184],⟨areaIndex (1,3,6),true,(185143/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[253, 192, 52, 37, 9, 4, 187],⟨areaIndex (2,6,7),true,(112959/1000000)⟩⟩, .regular ⟨.polynomial 34,[252, 195, 214, 59, 248, 32, 190],⟨areaIndex (4,7,9),true,(104159/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[253, 194, 14, 33, 251, 0, 175],⟨areaIndex (0,7,9),true,(38279/250000)⟩⟩, .regular ⟨.polynomial 36,[238, 195, 233, 34, 3, 1, 176],⟨areaIndex (1,7,9),true,(167541/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 237, 5],⟨areaIndex (1,2,3),true,(411869/1000000)⟩⟩, .regular ⟨.polynomial 40,[238, 1, 36],⟨areaIndex (1,3,9),true,(6238/15625)⟩⟩,
   .regular ⟨.polynomial 69,[236, 46, 10],⟨areaIndex (1,4,7),true,(99197/250000)⟩⟩, .regular ⟨.polynomial 43,[227, 222, 13],⟨areaIndex (2,4,8),true,(87501/250000)⟩⟩,
   .regular ⟨.polynomial 44,[228, 222, 6],⟨areaIndex (2,4,9),true,(290159/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 224, 14],⟨areaIndex (2,5,8),true,(389077/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(389077/1000000)⟩, ⟨areaIndex (2,4,9),true,(290159/1000000)⟩, ⟨areaIndex (2,4,8),true,(87501/250000)⟩,
   ⟨areaIndex (1,4,7),true,(99197/250000)⟩, ⟨areaIndex (1,3,9),true,(6238/15625)⟩, ⟨areaIndex (1,2,3),true,(411869/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(167541/1000000)⟩, ⟨areaIndex (0,7,9),true,(38279/250000)⟩, ⟨areaIndex (4,7,9),true,(104159/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(112959/1000000)⟩, ⟨areaIndex (1,3,6),true,(185143/1000000)⟩, ⟨areaIndex (2,3,7),true,(77097/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[9, 225, 46],⟨areaIndex (2,6,8),true,(164939/500000)⟩⟩, .regular ⟨.polynomial 47,[221, 216, 22],⟨areaIndex (3,4,6),true,(214227/500000)⟩⟩,
   .regular ⟨.polynomial 48,[222, 215, 18],⟨areaIndex (3,4,7),true,(87501/250000)⟩⟩, .regular ⟨.polynomial 49,[221, 218, 23],⟨areaIndex (3,5,6),true,(441241/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[222, 28, 22],⟨areaIndex (3,5,9),true,(85303/250000)⟩⟩, .regular ⟨.polynomial 50,[19, 13, 207],⟨areaIndex (4,6,9),true,(92033/250000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 210, 208],⟨areaIndex (5,6,9),true,(358879/1000000)⟩⟩, .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 46] ⟨areaIndex (2,4,6),true,(4781/31250)⟩,
   .regular ⟨.polynomial 73,[13],⟨areaIndex (1,2,5),true,(411869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[209, 7, 31, 268, 46, 252, 12],⟨areaIndex (1,6,7),true,(13463/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[209, 6, 53, 269, 281, 15, 1],⟨areaIndex (1,2,6),true,(91783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,9, false⟩,[210, 7, 54, 270, 276, 15, 43],⟨areaIndex (1,6,9),true,(220857/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(220857/1000000)⟩, ⟨areaIndex (1,2,6),true,(91783/500000)⟩, ⟨areaIndex (1,6,7),true,(13463/100000)⟩,
   ⟨areaIndex (1,2,5),true,(411869/1000000)⟩, ⟨areaIndex (2,4,6),true,(4781/31250)⟩, ⟨areaIndex (5,6,9),true,(358879/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(92033/250000)⟩, ⟨areaIndex (3,5,9),true,(85303/250000)⟩, ⟨areaIndex (3,5,6),true,(441241/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(87501/250000)⟩, ⟨areaIndex (3,4,6),true,(214227/500000)⟩, ⟨areaIndex (2,6,8),true,(164939/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[206, 23, 255, 47, 279, 29, 271],⟨areaIndex (0,6,7),true,(51961/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[207, 24, 256, 48, 249, 12, 228],⟨areaIndex (6,7,8),true,(124743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[205, 12, 254, 24, 205],⟨areaIndex (1,3,6),false,(372559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[206, 13, 255, 25, 209, 201],⟨areaIndex (2,3,6),false,(682473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[140, 37, 252, 256, 208, 55],⟨areaIndex (2,6,8),false,(269907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[141, 38, 253, 257, 260, 14, 230],⟨areaIndex (3,6,7),true,(25973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[206, 12, 6, 258, 286, 275, 51],⟨areaIndex (0,5,6),true,(156471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[207, 13, 7, 259, 208, 201],⟨areaIndex (3,6,9),false,(157021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[3, 6, 245, 29, 251, 46, 44],⟨areaIndex (3,7,9),true,(28279/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[204, 42, 236, 241, 266, 31],⟨areaIndex (1,3,8),true,(14257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[53, 42, 237, 240, 208, 190, 14],⟨areaIndex (2,4,8),false,(273741/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[54, 43, 238, 241, 7, 207],⟨areaIndex (2,6,8),false,(539431/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(539431/1000000)⟩, ⟨areaIndex (2,4,8),false,(273741/500000)⟩, ⟨areaIndex (1,3,8),true,(14257/100000)⟩,
   ⟨areaIndex (3,7,9),true,(28279/200000)⟩, ⟨areaIndex (3,6,9),false,(157021/250000)⟩, ⟨areaIndex (0,5,6),true,(156471/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(25973/200000)⟩, ⟨areaIndex (2,6,8),false,(269907/500000)⟩, ⟨areaIndex (2,3,6),false,(682473/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(372559/1000000)⟩, ⟨areaIndex (6,7,8),true,(124743/1000000)⟩, ⟨areaIndex (0,6,7),true,(51961/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[55, 44, 239, 242, 19, 50],⟨areaIndex (3,8,9),true,(104003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[5, 227, 4, 7, 295, 292, 290],⟨areaIndex (0,1,7),true,(13379/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[207, 228, 34, 40, 289, 43, 45],⟨areaIndex (0,2,7),true,(193237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[208, 229, 35, 41, 275, 16, 273],⟨areaIndex (1,2,7),true,(165189/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 230],⟨areaIndex (0,4,9),true,(175943/250000)⟩⟩, .regular ⟨.polynomial 53,[16, 231],⟨areaIndex (0,5,9),true,(175943/250000)⟩⟩,
   .regular ⟨.polynomial 76,[20, 232],⟨areaIndex (1,4,9),true,(9181/12500)⟩⟩, .regular ⟨.polynomial 54,[21, 233],⟨areaIndex (1,5,9),true,(9181/12500)⟩⟩,
   .regular ⟨.polynomial 55,[231, 291, 13],⟨areaIndex (3,5,6),false,(627989/1000000)⟩⟩, .regular ⟨.polynomial 56,[58, 40, 12],⟨areaIndex (0,3,9),true,(435717/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 277, 45],⟨areaIndex (1,2,3),true,(412383/1000000)⟩⟩, .regular ⟨.polynomial 77,[24, 275, 27],⟨areaIndex (1,2,4),true,(214779/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(214779/500000)⟩, ⟨areaIndex (1,2,3),true,(412383/1000000)⟩, ⟨areaIndex (0,3,9),true,(435717/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(627989/1000000)⟩, ⟨areaIndex (1,5,9),true,(9181/12500)⟩, ⟨areaIndex (1,4,9),true,(9181/12500)⟩,
   ⟨areaIndex (0,5,9),true,(175943/250000)⟩, ⟨areaIndex (0,4,9),true,(175943/250000)⟩, ⟨areaIndex (1,2,7),true,(165189/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(193237/1000000)⟩, ⟨areaIndex (0,1,7),true,(13379/125000)⟩, ⟨areaIndex (3,8,9),true,(104003/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[45, 261, 22],⟨areaIndex (2,6,8),true,(165351/500000)⟩⟩, .regular ⟨.polynomial 74,[255, 12, 55],⟨areaIndex (3,5,9),true,(68377/200000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 17, 240],⟨areaIndex (3,6,9),true,(18213/50000)⟩⟩, .regular ⟨.polynomial 78,[310, 8, 308, 285, 232],⟨areaIndex (0,1,9),true,(100779/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[310, 37, 301, 283, 231],⟨areaIndex (0,3,7),true,(5659/40000)⟩⟩, .regular ⟨.polynomial 64,[259, 2, 3, 256, 8],⟨areaIndex (3,8,9),true,(52287/500000)⟩⟩,
   .regular ⟨.polynomial 65,[299, 248, 13, 251, 184],⟨areaIndex (4,5,9),true,(24379/200000)⟩⟩, .regular ⟨.polynomial 75,[310, 41, 302, 283, 28],⟨areaIndex (0,4,6),true,(130167/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[46, 259, 7, 264, 229],⟨areaIndex (4,6,8),true,(243917/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 260, 8, 263, 230],⟨areaIndex (5,6,8),true,(257919/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 47, 17, 292, 234],⟨areaIndex (0,2,9),true,(52959/500000)⟩⟩, .regular ⟨.polynomial 66,[256, 13, 253, 307, 4, 220, 247],⟨areaIndex (5,8,9),true,(145743/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(145743/1000000)⟩, ⟨areaIndex (0,2,9),true,(52959/500000)⟩, ⟨areaIndex (5,6,8),true,(257919/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(243917/1000000)⟩, ⟨areaIndex (0,4,6),true,(130167/1000000)⟩, ⟨areaIndex (4,5,9),true,(24379/200000)⟩,
   ⟨areaIndex (3,8,9),true,(52287/500000)⟩, ⟨areaIndex (0,3,7),true,(5659/40000)⟩, ⟨areaIndex (0,1,9),true,(100779/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(18213/50000)⟩, ⟨areaIndex (3,5,9),true,(68377/200000)⟩, ⟨areaIndex (2,6,8),true,(165351/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 19,[13, 4, 283, 315, 12, 307, 239],⟨areaIndex (0,2,6),true,(4423/25000)⟩⟩, .regular ⟨.polynomial 23,[279, 27, 274, 294, 51, 292, 243],⟨areaIndex (4,7,8),true,(82151/500000)⟩⟩,
   .regular ⟨.polynomial 24,[62, 28, 275, 294, 50, 293, 244],⟨areaIndex (5,7,8),true,(179773/1000000)⟩⟩, .regular ⟨.polynomial 25,[253, 296, 59, 61, 45, 294, 240],⟨areaIndex (4,6,7),true,(86501/500000)⟩⟩,
   .regular ⟨.polynomial 26,[254, 296, 256, 62, 45, 295, 241],⟨areaIndex (5,6,7),true,(173987/1000000)⟩⟩, .regular ⟨.polynomial 67,[276, 26, 310, 64, 313, 283, 253],⟨areaIndex (2,5,7),true,(58839/500000)⟩⟩,
   .regular ⟨.polynomial 28,[315, 279, 274, 27, 227, 284, 196],⟨areaIndex (2,3,7),true,(154421/1000000)⟩⟩, .regular ⟨.polynomial 31,[325, 48, 314, 23, 322, 17, 250],⟨areaIndex (1,3,6),true,(9323/50000)⟩⟩,
   .regular ⟨.polynomial 33,[319, 258, 57, 43, 9, 4, 253],⟨areaIndex (2,6,7),true,(2841/25000)⟩⟩, .regular ⟨.polynomial 34,[318, 261, 280, 64, 314, 36, 256],⟨areaIndex (4,7,9),true,(10477/100000)⟩⟩,
   .regular ⟨.polynomial 35,[319, 260, 14, 37, 317, 0, 241],⟨areaIndex (0,7,9),true,(77339/500000)⟩⟩, .regular ⟨.polynomial 36,[304, 261, 299, 38, 3, 1, 242],⟨areaIndex (1,7,9),true,(8419/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(8419/50000)⟩, ⟨areaIndex (0,7,9),true,(77339/500000)⟩, ⟨areaIndex (4,7,9),true,(10477/100000)⟩,
   ⟨areaIndex (2,6,7),true,(2841/25000)⟩, ⟨areaIndex (1,3,6),true,(9323/50000)⟩, ⟨areaIndex (2,3,7),true,(154421/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(58839/500000)⟩, ⟨areaIndex (5,6,7),true,(173987/1000000)⟩, ⟨areaIndex (4,6,7),true,(86501/500000)⟩,
   ⟨areaIndex (5,7,8),true,(179773/1000000)⟩, ⟨areaIndex (4,7,8),true,(82151/500000)⟩, ⟨areaIndex (0,2,6),true,(4423/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 79,[255, 1, 264],⟨areaIndex (0,5,7),false,(314891/500000)⟩⟩, .regular ⟨.polynomial 39,[33, 304, 6],⟨areaIndex (1,2,3),true,(41261/100000)⟩⟩,
   .regular ⟨.polynomial 69,[302, 52, 10],⟨areaIndex (1,4,7),true,(50079/125000)⟩⟩, .regular ⟨.polynomial 43,[293, 288, 13],⟨areaIndex (2,4,8),true,(175151/500000)⟩⟩,
   .regular ⟨.polynomial 44,[294, 288, 6],⟨areaIndex (2,4,9),true,(29077/100000)⟩⟩, .regular ⟨.polynomial 45,[11, 290, 14],⟨areaIndex (2,5,8),true,(390451/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 291, 52],⟨areaIndex (2,6,8),true,(331383/1000000)⟩⟩, .regular ⟨.polynomial 47,[287, 282, 22],⟨areaIndex (3,4,6),true,(429917/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[288, 281, 18],⟨areaIndex (3,4,7),true,(175151/500000)⟩⟩, .regular ⟨.polynomial 49,[287, 284, 23],⟨areaIndex (3,5,6),true,(443919/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[288, 28, 22],⟨areaIndex (3,5,9),true,(343317/1000000)⟩⟩, .regular ⟨.polynomial 50,[19, 13, 273],⟨areaIndex (4,6,9),true,(92693/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(92693/250000)⟩, ⟨areaIndex (3,5,9),true,(343317/1000000)⟩, ⟨areaIndex (3,5,6),true,(443919/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(175151/500000)⟩, ⟨areaIndex (3,4,6),true,(429917/1000000)⟩, ⟨areaIndex (2,6,8),true,(331383/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(390451/1000000)⟩, ⟨areaIndex (2,4,9),true,(29077/100000)⟩, ⟨areaIndex (2,4,8),true,(175151/500000)⟩,
   ⟨areaIndex (1,4,7),true,(50079/125000)⟩, ⟨areaIndex (1,2,3),true,(41261/100000)⟩, ⟨areaIndex (0,5,7),false,(314891/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 51,[19, 276, 274],⟨areaIndex (5,6,9),true,(359987/1000000)⟩⟩, .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 50] ⟨areaIndex (2,4,6),true,(30807/200000)⟩,
   .regular ⟨.polynomial 73,[12],⟨areaIndex (1,2,5),true,(41261/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[275, 7, 31, 334, 49, 318, 12],⟨areaIndex (1,6,7),true,(135091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[275, 6, 57, 335, 347, 14, 1],⟨areaIndex (1,2,6),true,(45967/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[16, 24, 64, 58, 37, 45, 17],⟨areaIndex (1,6,9),true,(222143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[272, 23, 321, 50, 345, 29, 337],⟨areaIndex (0,6,7),true,(20849/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[273, 24, 322, 51, 315, 12, 294],⟨areaIndex (6,7,8),true,(7809/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[271, 12, 320, 24, 271],⟨areaIndex (1,3,6),false,(46387/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[205, 36, 317, 321, 324, 12, 294],⟨areaIndex (3,6,7),true,(129907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[270, 10, 4, 322, 350, 339, 52],⟨areaIndex (0,5,6),true,(31307/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[271, 11, 5, 323, 277, 269, 314],⟨areaIndex (2,3,6),false,(682191/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(682191/1000000)⟩, ⟨areaIndex (0,5,6),true,(31307/200000)⟩, ⟨areaIndex (3,6,7),true,(129907/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(46387/125000)⟩, ⟨areaIndex (6,7,8),true,(7809/62500)⟩, ⟨areaIndex (0,6,7),true,(20849/200000)⟩,
   ⟨areaIndex (1,6,9),true,(222143/1000000)⟩, ⟨areaIndex (1,2,6),true,(45967/250000)⟩, ⟨areaIndex (1,6,7),true,(135091/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(41261/100000)⟩, ⟨areaIndex (2,4,6),true,(30807/200000)⟩, ⟨areaIndex (5,6,9),true,(359987/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[272, 12, 6, 324, 273, 266],⟨areaIndex (3,6,9),false,(62807/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[61, 5, 310, 28, 316, 46, 43],⟨areaIndex (3,7,9),true,(35551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[269, 41, 301, 306, 331, 30],⟨areaIndex (1,3,8),true,(71387/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[54, 41, 302, 305, 273, 255, 13],⟨areaIndex (2,4,8),false,(547211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[55, 42, 303, 306, 4, 272],⟨areaIndex (2,6,8),false,(21567/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[56, 43, 304, 307, 18, 50],⟨areaIndex (3,8,9),true,(52393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[5, 292, 4, 8, 360, 357, 50],⟨areaIndex (0,1,7),true,(53521/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[272, 293, 33, 39, 354, 42, 44],⟨areaIndex (0,2,7),true,(193929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[273, 294, 34, 40, 56, 15, 338],⟨areaIndex (1,2,7),true,(41533/250000)⟩⟩, .regular ⟨.polynomial 52,[14, 295],⟨areaIndex (0,4,9),true,(140819/200000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 296],⟨areaIndex (0,5,9),true,(140819/200000)⟩⟩, .regular ⟨.polynomial 76,[19, 297],⟨areaIndex (1,4,9),true,(734941/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(734941/1000000)⟩, ⟨areaIndex (0,5,9),true,(140819/200000)⟩, ⟨areaIndex (0,4,9),true,(140819/200000)⟩,
   ⟨areaIndex (1,2,7),true,(41533/250000)⟩, ⟨areaIndex (0,2,7),true,(193929/1000000)⟩, ⟨areaIndex (0,1,7),true,(53521/500000)⟩,
   ⟨areaIndex (3,8,9),true,(52393/500000)⟩, ⟨areaIndex (2,6,8),false,(21567/40000)⟩, ⟨areaIndex (2,4,8),false,(547211/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(71387/500000)⟩, ⟨areaIndex (3,7,9),true,(35551/250000)⟩, ⟨areaIndex (3,6,9),false,(62807/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[20, 298],⟨areaIndex (1,5,9),true,(734941/1000000)⟩⟩, .regular ⟨.polynomial 55,[296, 356, 14],⟨areaIndex (3,5,6),false,(25117/40000)⟩⟩,
   .regular ⟨.polynomial 56,[57, 39, 12],⟨areaIndex (0,3,9),true,(438357/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 342, 44],⟨areaIndex (1,2,3),true,(413553/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 340, 26],⟨areaIndex (1,2,4),true,(430903/1000000)⟩⟩, .regular ⟨.polynomial 58,[44, 326, 21],⟨areaIndex (2,6,8),true,(5181/15625)⟩⟩,
   .regular ⟨.polynomial 74,[320, 12, 54],⟨areaIndex (3,5,9),true,(343529/1000000)⟩⟩, .regular ⟨.polynomial 60,[21, 17, 305],⟨areaIndex (3,6,9),true,(365111/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[375, 8, 373, 350, 297],⟨areaIndex (0,1,9),true,(50417/500000)⟩⟩, .regular ⟨.polynomial 5,[375, 36, 366, 348, 296],⟨areaIndex (0,3,7),true,(70767/500000)⟩⟩,
   .regular ⟨.polynomial 64,[324, 2, 3, 321, 8],⟨areaIndex (3,8,9),true,(52477/500000)⟩⟩, .regular ⟨.polynomial 65,[364, 313, 13, 316, 249],⟨areaIndex (4,5,9),true,(24389/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(24389/200000)⟩, ⟨areaIndex (3,8,9),true,(52477/500000)⟩, ⟨areaIndex (0,3,7),true,(70767/500000)⟩,
   ⟨areaIndex (0,1,9),true,(50417/500000)⟩, ⟨areaIndex (3,6,9),true,(365111/1000000)⟩, ⟨areaIndex (3,5,9),true,(343529/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(5181/15625)⟩, ⟨areaIndex (1,2,4),true,(430903/1000000)⟩, ⟨areaIndex (1,2,3),true,(413553/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(438357/1000000)⟩, ⟨areaIndex (3,5,6),false,(25117/40000)⟩, ⟨areaIndex (1,5,9),true,(734941/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 75,[375, 40, 367, 348, 27],⟨areaIndex (0,4,6),true,(131047/1000000)⟩⟩, .regular ⟨.polynomial 12,[45, 324, 7, 329, 294],⟨areaIndex (4,6,8),true,(12217/50000)⟩⟩,
   .regular ⟨.polynomial 13,[44, 325, 8, 328, 295],⟨areaIndex (5,6,8),true,(258727/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 46, 17, 357, 299],⟨areaIndex (0,2,9),true,(106039/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[321, 13, 318, 372, 4, 285, 312],⟨areaIndex (5,8,9),true,(146049/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 4, 348, 380, 12, 372, 304],⟨areaIndex (0,2,6),true,(88819/500000)⟩⟩,
   .regular ⟨.polynomial 23,[344, 27, 339, 359, 50, 357, 308],⟨areaIndex (4,7,8),true,(164369/1000000)⟩⟩, .regular ⟨.polynomial 24,[61, 28, 340, 359, 49, 358, 309],⟨areaIndex (5,7,8),true,(180043/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[318, 361, 58, 60, 44, 359, 305],⟨areaIndex (4,6,7),true,(173707/1000000)⟩⟩, .regular ⟨.polynomial 26,[319, 361, 321, 61, 44, 360, 306],⟨areaIndex (5,6,7),true,(43577/250000)⟩⟩,
   .regular ⟨.polynomial 67,[341, 26, 375, 63, 378, 348, 318],⟨areaIndex (2,5,7),true,(58891/500000)⟩⟩, .regular ⟨.polynomial 28,[380, 344, 339, 27, 292, 349, 261],⟨areaIndex (2,3,7),true,(154527/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(154527/1000000)⟩, ⟨areaIndex (2,5,7),true,(58891/500000)⟩, ⟨areaIndex (5,6,7),true,(43577/250000)⟩,
   ⟨areaIndex (4,6,7),true,(173707/1000000)⟩, ⟨areaIndex (5,7,8),true,(180043/1000000)⟩, ⟨areaIndex (4,7,8),true,(164369/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(88819/500000)⟩, ⟨areaIndex (5,8,9),true,(146049/1000000)⟩, ⟨areaIndex (0,2,9),true,(106039/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(258727/1000000)⟩, ⟨areaIndex (4,6,8),true,(12217/50000)⟩, ⟨areaIndex (0,4,6),true,(131047/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[390, 47, 379, 23, 387, 17, 315],⟨areaIndex (1,3,6),true,(186907/1000000)⟩⟩, .regular ⟨.polynomial 33,[384, 323, 56, 42, 9, 4, 318],⟨areaIndex (2,6,7),true,(14241/125000)⟩⟩,
   .regular ⟨.polynomial 34,[383, 326, 345, 63, 379, 36, 321],⟨areaIndex (4,7,9),true,(105021/1000000)⟩⟩, .regular ⟨.polynomial 35,[384, 325, 14, 37, 382, 0, 306],⟨areaIndex (0,7,9),true,(155101/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[369, 326, 364, 38, 3, 1, 307],⟨areaIndex (1,7,9),true,(84331/500000)⟩⟩, .regular ⟨.polynomial 80,[325, 384, 16],⟨areaIndex (3,4,6),false,(299493/500000)⟩⟩,
   .regular ⟨.polynomial 81,[43, 47, 8],⟨areaIndex (0,5,7),true,(27193/62500)⟩⟩, .regular ⟨.polynomial 79,[322, 3, 331],⟨areaIndex (0,5,7),false,(629359/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 371, 8],⟨areaIndex (1,2,3),true,(413659/1000000)⟩⟩, .regular ⟨.polynomial 69,[369, 53, 12],⟨areaIndex (1,4,7),true,(200899/500000)⟩⟩,
   .regular ⟨.polynomial 43,[360, 355, 15],⟨areaIndex (2,4,8),true,(350369/1000000)⟩⟩, .regular ⟨.polynomial 44,[361, 355, 8],⟨areaIndex (2,4,9),true,(291021/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(291021/1000000)⟩, ⟨areaIndex (2,4,8),true,(350369/1000000)⟩, ⟨areaIndex (1,4,7),true,(200899/500000)⟩,
   ⟨areaIndex (1,2,3),true,(413659/1000000)⟩, ⟨areaIndex (0,5,7),false,(629359/1000000)⟩, ⟨areaIndex (0,5,7),true,(27193/62500)⟩,
   ⟨areaIndex (3,4,6),false,(299493/500000)⟩, ⟨areaIndex (1,7,9),true,(84331/500000)⟩, ⟨areaIndex (0,7,9),true,(155101/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(105021/1000000)⟩, ⟨areaIndex (2,6,7),true,(14241/125000)⟩, ⟨areaIndex (1,3,6),true,(186907/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[13, 357, 16],⟨areaIndex (2,5,8),true,(15633/40000)⟩⟩, .regular ⟨.polynomial 46,[11, 358, 53],⟨areaIndex (2,6,8),true,(10371/31250)⟩⟩,
   .regular ⟨.polynomial 47,[354, 349, 24],⟨areaIndex (3,4,6),true,(21517/50000)⟩⟩, .regular ⟨.polynomial 48,[355, 348, 20],⟨areaIndex (3,4,7),true,(350369/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[354, 351, 25],⟨areaIndex (3,5,6),true,(444727/1000000)⟩⟩, .regular ⟨.polynomial 70,[355, 30, 24],⟨areaIndex (3,5,9),true,(344003/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 15, 340],⟨areaIndex (4,6,9),true,(23233/62500)⟩⟩, .regular ⟨.polynomial 51,[21, 343, 341],⟨areaIndex (5,6,9),true,(90077/250000)⟩⟩,
   .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 52] ⟨areaIndex (2,4,6),true,(3087/20000)⟩, .regular ⟨.polynomial 73,[12],⟨areaIndex (1,2,5),true,(413659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[342, 7, 33, 401, 51, 385, 12],⟨areaIndex (1,6,7),true,(27047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[342, 6, 60, 402, 414, 14, 1],⟨areaIndex (1,2,6),true,(18419/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(18419/100000)⟩, ⟨areaIndex (1,6,7),true,(27047/200000)⟩, ⟨areaIndex (1,2,5),true,(413659/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(3087/20000)⟩, ⟨areaIndex (5,6,9),true,(90077/250000)⟩, ⟨areaIndex (4,6,9),true,(23233/62500)⟩,
   ⟨areaIndex (3,5,9),true,(344003/1000000)⟩, ⟨areaIndex (3,5,6),true,(444727/1000000)⟩, ⟨areaIndex (3,4,7),true,(350369/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(21517/50000)⟩, ⟨areaIndex (2,6,8),true,(10371/31250)⟩, ⟨areaIndex (2,5,8),true,(15633/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[16, 26, 65, 61, 39, 47, 19],⟨areaIndex (1,6,9),true,(44547/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[340, 349, 21, 18, 402, 342],⟨areaIndex (0,4,7),false,(614811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[340, 26, 389, 53, 413, 32, 405],⟨areaIndex (0,6,7),true,(104341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[341, 27, 390, 54, 383, 13, 362],⟨areaIndex (6,7,8),true,(12501/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[339, 13, 388, 27, 339],⟨areaIndex (1,3,6),false,(370673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[273, 39, 385, 389, 392, 13, 362],⟨areaIndex (3,6,7),true,(129917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[338, 11, 5, 390, 418, 407, 55],⟨areaIndex (0,5,6),true,(156569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[339, 12, 6, 391, 345, 337, 382],⟨areaIndex (2,3,6),false,(136407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[340, 13, 7, 392, 341, 334],⟨areaIndex (3,6,9),false,(19627/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[64, 5, 378, 31, 384, 49, 46],⟨areaIndex (3,7,9),true,(142461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[28, 44, 369, 374, 415, 413],⟨areaIndex (0,3,8),true,(122191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[29, 45, 370, 375, 400, 34],⟨areaIndex (1,3,8),true,(28581/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(28581/200000)⟩, ⟨areaIndex (0,3,8),true,(122191/1000000)⟩, ⟨areaIndex (3,7,9),true,(142461/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(19627/31250)⟩, ⟨areaIndex (2,3,6),false,(136407/200000)⟩, ⟨areaIndex (0,5,6),true,(156569/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(129917/1000000)⟩, ⟨areaIndex (1,3,6),false,(370673/1000000)⟩, ⟨areaIndex (6,7,8),true,(12501/100000)⟩,
   ⟨areaIndex (0,6,7),true,(104341/1000000)⟩, ⟨areaIndex (0,4,7),false,(614811/1000000)⟩, ⟨areaIndex (1,6,9),true,(44547/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[58, 45, 371, 374, 342, 324, 15],⟨areaIndex (2,4,8),false,(273567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[59, 46, 372, 375, 5, 341],⟨areaIndex (2,6,8),false,(539051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[60, 47, 373, 376, 20, 54],⟨areaIndex (3,8,9),true,(1641/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[6, 361, 5, 9, 429, 426, 54],⟨areaIndex (0,1,7),true,(107053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[341, 362, 37, 43, 423, 46, 48],⟨areaIndex (0,2,7),true,(97087/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[342, 363, 38, 44, 60, 17, 407],⟨areaIndex (1,2,7),true,(166457/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 364],⟨areaIndex (0,4,9),true,(704191/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 365],⟨areaIndex (0,5,9),true,(704191/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[21, 366],⟨areaIndex (1,4,9),true,(147017/200000)⟩⟩, .regular ⟨.polynomial 54,[22, 367],⟨areaIndex (1,5,9),true,(147017/200000)⟩⟩,
   .regular ⟨.polynomial 0,[366, 11, 386],⟨areaIndex (0,4,8),false,(303921/500000)⟩⟩, .regular ⟨.polynomial 55,[426, 16, 30],⟨areaIndex (0,3,5),true,(86787/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(86787/125000)⟩, ⟨areaIndex (0,4,8),false,(303921/500000)⟩, ⟨areaIndex (1,5,9),true,(147017/200000)⟩,
   ⟨areaIndex (1,4,9),true,(147017/200000)⟩, ⟨areaIndex (0,5,9),true,(704191/1000000)⟩, ⟨areaIndex (0,4,9),true,(704191/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(166457/1000000)⟩, ⟨areaIndex (0,2,7),true,(97087/500000)⟩, ⟨areaIndex (0,1,7),true,(107053/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(1641/15625)⟩, ⟨areaIndex (2,6,8),false,(539051/1000000)⟩, ⟨areaIndex (2,4,8),false,(273567/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 55,[367, 427, 17],⟨areaIndex (3,5,6),false,(627891/1000000)⟩⟩, .regular ⟨.polynomial 56,[63, 45, 15],⟨areaIndex (0,3,9),true,(54887/125000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 413, 50],⟨areaIndex (1,2,3),true,(12937/31250)⟩⟩, .regular ⟨.polynomial 77,[27, 411, 30],⟨areaIndex (1,2,4),true,(21577/50000)⟩⟩,
   .regular ⟨.polynomial 58,[50, 397, 24],⟨areaIndex (2,6,8),true,(165969/500000)⟩⟩, .regular ⟨.polynomial 74,[391, 14, 60],⟨areaIndex (3,5,9),true,(344073/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[24, 20, 376],⟨areaIndex (3,6,9),true,(182689/500000)⟩⟩, .regular ⟨.polynomial 78,[446, 10, 444, 421, 368],⟨areaIndex (0,1,9),true,(100851/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[446, 40, 437, 419, 367],⟨areaIndex (0,3,7),true,(35387/250000)⟩⟩, .regular ⟨.polynomial 64,[395, 2, 3, 392, 8],⟨areaIndex (3,8,9),true,(2627/25000)⟩⟩,
   .regular ⟨.polynomial 65,[435, 384, 15, 387, 11],⟨areaIndex (4,5,9),true,(12197/100000)⟩⟩, .regular ⟨.polynomial 75,[446, 44, 438, 419, 30],⟨areaIndex (0,4,6),true,(131303/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(131303/1000000)⟩, ⟨areaIndex (4,5,9),true,(12197/100000)⟩, ⟨areaIndex (3,8,9),true,(2627/25000)⟩,
   ⟨areaIndex (0,3,7),true,(35387/250000)⟩, ⟨areaIndex (0,1,9),true,(100851/1000000)⟩, ⟨areaIndex (3,6,9),true,(182689/500000)⟩,
   ⟨areaIndex (3,5,9),true,(344073/1000000)⟩, ⟨areaIndex (2,6,8),true,(165969/500000)⟩, ⟨areaIndex (1,2,4),true,(21577/50000)⟩,
   ⟨areaIndex (1,2,3),true,(12937/31250)⟩, ⟨areaIndex (0,3,9),true,(54887/125000)⟩, ⟨areaIndex (3,5,6),false,(627891/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 12,[49, 395, 7, 400, 365],⟨areaIndex (4,6,8),true,(244491/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 396, 8, 399, 366],⟨areaIndex (5,6,8),true,(64747/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 50, 19, 428, 370],⟨areaIndex (0,2,9),true,(53041/500000)⟩⟩, .regular ⟨.polynomial 66,[392, 13, 389, 15, 4, 28, 383],⟨areaIndex (5,8,9),true,(146177/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 4, 419, 451, 12, 443, 375],⟨areaIndex (0,2,6),true,(88943/500000)⟩⟩, .regular ⟨.polynomial 23,[415, 29, 410, 430, 54, 428, 379],⟨areaIndex (4,7,8),true,(32879/200000)⟩⟩,
   .regular ⟨.polynomial 24,[67, 30, 411, 430, 53, 429, 380],⟨areaIndex (5,7,8),true,(22517/125000)⟩⟩, .regular ⟨.polynomial 25,[389, 432, 64, 66, 48, 430, 376],⟨areaIndex (4,6,7),true,(173967/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[390, 432, 392, 67, 48, 431, 377],⟨areaIndex (5,6,7),true,(174409/1000000)⟩⟩, .regular ⟨.polynomial 67,[412, 28, 446, 69, 21, 419, 389],⟨areaIndex (2,5,7),true,(23571/200000)⟩⟩,
   .regular ⟨.polynomial 28,[451, 415, 410, 29, 35, 420, 23],⟨areaIndex (2,3,7),true,(77293/500000)⟩⟩, .regular ⟨.polynomial 31,[461, 51, 450, 25, 458, 17, 386],⟨areaIndex (1,3,6),true,(46761/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(46761/250000)⟩, ⟨areaIndex (2,3,7),true,(77293/500000)⟩, ⟨areaIndex (2,5,7),true,(23571/200000)⟩,
   ⟨areaIndex (5,6,7),true,(174409/1000000)⟩, ⟨areaIndex (4,6,7),true,(173967/1000000)⟩, ⟨areaIndex (5,7,8),true,(22517/125000)⟩,
   ⟨areaIndex (4,7,8),true,(32879/200000)⟩, ⟨areaIndex (0,2,6),true,(88943/500000)⟩, ⟨areaIndex (5,8,9),true,(146177/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(53041/500000)⟩, ⟨areaIndex (5,6,8),true,(64747/250000)⟩, ⟨areaIndex (4,6,8),true,(244491/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[455, 394, 60, 45, 9, 4, 389],⟨areaIndex (2,6,7),true,(114029/1000000)⟩⟩, .regular ⟨.polynomial 34,[454, 397, 416, 69, 450, 39, 392],⟨areaIndex (4,7,9),true,(105093/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[455, 396, 14, 40, 453, 0, 68],⟨areaIndex (0,7,9),true,(155297/1000000)⟩⟩, .regular ⟨.polynomial 36,[440, 397, 435, 41, 3, 1, 69],⟨areaIndex (1,7,9),true,(84411/500000)⟩⟩,
   .regular ⟨.polynomial 80,[396, 455, 16],⟨areaIndex (3,4,6),false,(59873/100000)⟩⟩, .regular ⟨.polynomial 81,[46, 50, 8],⟨areaIndex (0,5,7),true,(435319/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[36, 441, 7],⟨areaIndex (1,2,3),true,(414043/1000000)⟩⟩, .regular ⟨.polynomial 69,[439, 56, 11],⟨areaIndex (1,4,7),true,(201101/500000)⟩⟩,
   .regular ⟨.polynomial 43,[430, 425, 14],⟨areaIndex (2,4,8),true,(70079/200000)⟩⟩, .regular ⟨.polynomial 44,[431, 425, 7],⟨areaIndex (2,4,9),true,(291093/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 427, 15],⟨areaIndex (2,5,8),true,(390991/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 428, 55],⟨areaIndex (2,6,8),true,(332039/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(332039/1000000)⟩, ⟨areaIndex (2,5,8),true,(390991/1000000)⟩, ⟨areaIndex (2,4,9),true,(291093/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70079/200000)⟩, ⟨areaIndex (1,4,7),true,(201101/500000)⟩, ⟨areaIndex (1,2,3),true,(414043/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(435319/1000000)⟩, ⟨areaIndex (3,4,6),false,(59873/100000)⟩, ⟨areaIndex (1,7,9),true,(84411/500000)⟩,
   ⟨areaIndex (0,7,9),true,(155297/1000000)⟩, ⟨areaIndex (4,7,9),true,(105093/1000000)⟩, ⟨areaIndex (2,6,7),true,(114029/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 47,[424, 419, 23],⟨areaIndex (3,4,6),true,(430491/1000000)⟩⟩, .regular ⟨.polynomial 48,[425, 418, 19],⟨areaIndex (3,4,7),true,(70079/200000)⟩⟩,
   .regular ⟨.polynomial 49,[424, 421, 24],⟨areaIndex (3,5,6),true,(111247/250000)⟩⟩, .regular ⟨.polynomial 70,[425, 29, 23],⟨areaIndex (3,5,9),true,(344257/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 14, 410],⟨areaIndex (4,6,9),true,(18603/50000)⟩⟩, .regular ⟨.polynomial 51,[20, 413, 411],⟨areaIndex (5,6,9),true,(360409/1000000)⟩⟩,
   .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 53] ⟨areaIndex (2,4,6),true,(154453/1000000)⟩, .regular ⟨.polynomial 73,[12],⟨areaIndex (1,2,5),true,(414043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[412, 7, 32, 471, 52, 455, 12],⟨areaIndex (1,6,7),true,(135289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[413, 8, 33, 472, 412, 436],⟨areaIndex (3,5,6),false,(78477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[414, 434, 470, 59, 483, 405],⟨areaIndex (1,4,8),false,(20259/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[414, 8, 64, 474, 486, 16, 3],⟨areaIndex (1,2,6),true,(184311/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(184311/1000000)⟩, ⟨areaIndex (1,4,8),false,(20259/31250)⟩, ⟨areaIndex (3,5,6),false,(78477/125000)⟩,
   ⟨areaIndex (1,6,7),true,(135289/1000000)⟩, ⟨areaIndex (1,2,5),true,(414043/1000000)⟩, ⟨areaIndex (2,4,6),true,(154453/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(360409/1000000)⟩, ⟨areaIndex (4,6,9),true,(18603/50000)⟩, ⟨areaIndex (3,5,9),true,(344257/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(111247/250000)⟩, ⟨areaIndex (3,4,7),true,(70079/200000)⟩, ⟨areaIndex (3,4,6),true,(430491/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[70, 28, 69, 36, 40, 51, 20],⟨areaIndex (1,6,9),true,(55751/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[412, 421, 22, 19, 474, 414],⟨areaIndex (0,4,7),false,(614593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[412, 27, 461, 56, 485, 33, 477],⟨areaIndex (0,6,7),true,(167/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[413, 28, 462, 57, 455, 15, 434],⟨areaIndex (6,7,8),true,(15629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[411, 15, 460, 28, 411],⟨areaIndex (1,3,6),false,(185261/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 457, 461, 464, 15, 434],⟨areaIndex (3,6,7),true,(32481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[410, 13, 5, 462, 490, 479, 58],⟨areaIndex (0,5,6),true,(156579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[411, 14, 6, 463, 417, 409, 454],⟨areaIndex (2,3,6),false,(681981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[412, 15, 7, 464, 413, 406],⟨areaIndex (3,6,9),false,(628061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[67, 5, 450, 32, 456, 50, 47],⟨areaIndex (3,7,9),true,(142547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[29, 45, 441, 446, 487, 485],⟨areaIndex (0,3,8),true,(122243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[30, 46, 442, 447, 472, 35],⟨areaIndex (1,3,8),true,(35747/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(35747/250000)⟩, ⟨areaIndex (0,3,8),true,(122243/1000000)⟩, ⟨areaIndex (3,7,9),true,(142547/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(628061/1000000)⟩, ⟨areaIndex (2,3,6),false,(681981/1000000)⟩, ⟨areaIndex (0,5,6),true,(156579/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(32481/250000)⟩, ⟨areaIndex (1,3,6),false,(185261/500000)⟩, ⟨areaIndex (6,7,8),true,(15629/125000)⟩,
   ⟨areaIndex (0,6,7),true,(167/1600)⟩, ⟨areaIndex (0,4,7),false,(614593/1000000)⟩, ⟨areaIndex (1,6,9),true,(55751/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[14, 46, 443, 446, 414, 396, 17],⟨areaIndex (2,4,8),false,(136767/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[15, 47, 444, 447, 5, 413],⟨areaIndex (2,6,8),false,(134747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[16, 48, 445, 448, 22, 55],⟨areaIndex (3,8,9),true,(657/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[6, 433, 5, 9, 501, 498, 55],⟨areaIndex (0,1,7),true,(107057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[413, 434, 38, 44, 495, 47, 49],⟨areaIndex (0,2,7),true,(97129/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[414, 435, 39, 45, 61, 17, 479],⟨areaIndex (1,2,7),true,(83299/500000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 436],⟨areaIndex (0,4,9),true,(28169/40000)⟩⟩, .regular ⟨.polynomial 53,[16, 437],⟨areaIndex (0,5,9),true,(28169/40000)⟩⟩,
   .regular ⟨.polynomial 76,[23, 438],⟨areaIndex (1,4,9),true,(735139/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 439],⟨areaIndex (1,5,9),true,(735139/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[438, 11, 458],⟨areaIndex (0,4,8),false,(60779/100000)⟩⟩, .regular ⟨.polynomial 55,[498, 16, 32],⟨areaIndex (0,3,5),true,(694567/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(694567/1000000)⟩, ⟨areaIndex (0,4,8),false,(60779/100000)⟩, ⟨areaIndex (1,5,9),true,(735139/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(735139/1000000)⟩, ⟨areaIndex (0,5,9),true,(28169/40000)⟩, ⟨areaIndex (0,4,9),true,(28169/40000)⟩,
   ⟨areaIndex (1,2,7),true,(83299/500000)⟩, ⟨areaIndex (0,2,7),true,(97129/500000)⟩, ⟨areaIndex (0,1,7),true,(107057/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(657/6250)⟩, ⟨areaIndex (2,6,8),false,(134747/250000)⟩, ⟨areaIndex (2,4,8),false,(136767/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 56,[63, 45, 14],⟨areaIndex (0,3,9),true,(13731/31250)⟩⟩, .regular ⟨.polynomial 57,[7, 484, 50],⟨areaIndex (1,2,3),true,(51773/125000)⟩⟩,
   .regular ⟨.polynomial 77,[26, 482, 31],⟨areaIndex (1,2,4),true,(107941/250000)⟩⟩, .regular ⟨.polynomial 58,[50, 468, 23],⟨areaIndex (2,6,8),true,(332061/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[462, 13, 60],⟨areaIndex (3,5,9),true,(344297/1000000)⟩⟩, .regular ⟨.polynomial 60,[23, 19, 447],⟨areaIndex (3,6,9),true,(365471/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[517, 9, 515, 492, 439],⟨areaIndex (0,1,9),true,(50429/500000)⟩⟩, .regular ⟨.polynomial 5,[517, 41, 508, 490, 438],⟨areaIndex (0,3,7),true,(141553/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[466, 2, 3, 463, 34],⟨areaIndex (3,8,9),true,(105139/1000000)⟩⟩, .regular ⟨.polynomial 65,[506, 455, 14, 458, 10],⟨areaIndex (4,5,9),true,(60993/500000)⟩⟩,
   .regular ⟨.polynomial 75,[517, 45, 509, 490, 29],⟨areaIndex (0,4,6),true,(65697/500000)⟩⟩, .regular ⟨.polynomial 12,[50, 466, 7, 471, 436],⟨areaIndex (4,6,8),true,(48909/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(48909/200000)⟩, ⟨areaIndex (0,4,6),true,(65697/500000)⟩, ⟨areaIndex (4,5,9),true,(60993/500000)⟩,
   ⟨areaIndex (3,8,9),true,(105139/1000000)⟩, ⟨areaIndex (0,3,7),true,(141553/1000000)⟩, ⟨areaIndex (0,1,9),true,(50429/500000)⟩,
   ⟨areaIndex (3,6,9),true,(365471/1000000)⟩, ⟨areaIndex (3,5,9),true,(344297/1000000)⟩, ⟨areaIndex (2,6,8),true,(332061/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(107941/250000)⟩, ⟨areaIndex (1,2,3),true,(51773/125000)⟩, ⟨areaIndex (0,3,9),true,(13731/31250)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 13,[49, 467, 8, 470, 437],⟨areaIndex (5,6,8),true,(259091/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 51, 18, 499, 441],⟨areaIndex (0,2,9),true,(6631/62500)⟩⟩,
   .regular ⟨.polynomial 66,[463, 13, 460, 14, 4, 27, 454],⟨areaIndex (5,8,9),true,(146251/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 4, 490, 522, 12, 514, 446],⟨areaIndex (0,2,6),true,(177981/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[486, 28, 481, 501, 55, 499, 450],⟨areaIndex (4,7,8),true,(16441/100000)⟩⟩, .regular ⟨.polynomial 24,[67, 29, 482, 501, 54, 500, 451],⟨areaIndex (5,7,8),true,(45047/250000)⟩⟩,
   .regular ⟨.polynomial 25,[460, 503, 64, 66, 49, 501, 447],⟨areaIndex (4,6,7),true,(3481/20000)⟩⟩, .regular ⟨.polynomial 26,[461, 503, 463, 67, 49, 502, 448],⟨areaIndex (5,6,7),true,(174441/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[483, 27, 517, 69, 20, 490, 460],⟨areaIndex (2,5,7),true,(58951/500000)⟩⟩, .regular ⟨.polynomial 28,[522, 486, 481, 28, 34, 491, 22],⟨areaIndex (2,3,7),true,(7731/50000)⟩⟩,
   .regular ⟨.polynomial 31,[532, 52, 521, 24, 529, 17, 457],⟨areaIndex (1,3,6),true,(93547/500000)⟩⟩, .regular ⟨.polynomial 33,[526, 465, 61, 44, 9, 4, 460],⟨areaIndex (2,6,7),true,(57031/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(57031/500000)⟩, ⟨areaIndex (1,3,6),true,(93547/500000)⟩, ⟨areaIndex (2,3,7),true,(7731/50000)⟩,
   ⟨areaIndex (2,5,7),true,(58951/500000)⟩, ⟨areaIndex (5,6,7),true,(174441/1000000)⟩, ⟨areaIndex (4,6,7),true,(3481/20000)⟩,
   ⟨areaIndex (5,7,8),true,(45047/250000)⟩, ⟨areaIndex (4,7,8),true,(16441/100000)⟩, ⟨areaIndex (0,2,6),true,(177981/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(146251/1000000)⟩, ⟨areaIndex (0,2,9),true,(6631/62500)⟩, ⟨areaIndex (5,6,8),true,(259091/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[525, 468, 487, 69, 521, 38, 463],⟨areaIndex (4,7,9),true,(105123/1000000)⟩⟩, .regular ⟨.polynomial 35,[526, 467, 14, 39, 524, 0, 68],⟨areaIndex (0,7,9),true,(155409/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[511, 468, 506, 40, 3, 1, 69],⟨areaIndex (1,7,9),true,(84463/500000)⟩⟩, .regular ⟨.polynomial 80,[467, 526, 16],⟨areaIndex (3,4,6),false,(598639/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[45, 49, 8],⟨areaIndex (0,5,7),true,(87079/200000)⟩⟩, .regular ⟨.polynomial 39,[35, 512, 7],⟨areaIndex (1,2,3),true,(207109/500000)⟩⟩,
   .regular ⟨.polynomial 69,[510, 57, 11],⟨areaIndex (1,4,7),true,(402339/1000000)⟩⟩, .regular ⟨.polynomial 43,[501, 496, 14],⟨areaIndex (2,4,8),true,(35041/100000)⟩⟩,
   .regular ⟨.polynomial 44,[502, 496, 7],⟨areaIndex (2,4,9),true,(291123/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 498, 15],⟨areaIndex (2,5,8),true,(39109/100000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 499, 54],⟨areaIndex (2,6,8),true,(166047/500000)⟩⟩, .regular ⟨.polynomial 47,[495, 490, 23],⟨areaIndex (3,4,6),true,(86109/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(86109/200000)⟩, ⟨areaIndex (2,6,8),true,(166047/500000)⟩, ⟨areaIndex (2,5,8),true,(39109/100000)⟩,
   ⟨areaIndex (2,4,9),true,(291123/1000000)⟩, ⟨areaIndex (2,4,8),true,(35041/100000)⟩, ⟨areaIndex (1,4,7),true,(402339/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(207109/500000)⟩, ⟨areaIndex (0,5,7),true,(87079/200000)⟩, ⟨areaIndex (3,4,6),false,(598639/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(84463/500000)⟩, ⟨areaIndex (0,7,9),true,(155409/1000000)⟩, ⟨areaIndex (4,7,9),true,(105123/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 48,[496, 489, 19],⟨areaIndex (3,4,7),true,(35041/100000)⟩⟩, .regular ⟨.polynomial 49,[495, 492, 24],⟨areaIndex (3,5,6),true,(445091/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[496, 29, 23],⟨areaIndex (3,5,9),true,(34439/100000)⟩⟩, .regular ⟨.polynomial 50,[20, 14, 481],⟨areaIndex (4,6,9),true,(372173/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 484, 482],⟨areaIndex (5,6,9),true,(360441/1000000)⟩⟩, .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 52] ⟨areaIndex (2,4,6),true,(309/2000)⟩,
   .regular ⟨.polynomial 73,[12],⟨areaIndex (1,2,5),true,(207109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[483, 7, 32, 542, 51, 526, 12],⟨areaIndex (1,6,7),true,(135307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[484, 8, 33, 543, 483, 507],⟨areaIndex (3,5,6),false,(627719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[485, 505, 541, 58, 554, 476],⟨areaIndex (1,4,8),false,(648231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[485, 8, 63, 545, 557, 16, 3],⟨areaIndex (1,2,6),true,(36873/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[69, 28, 68, 36, 40, 50, 20],⟨areaIndex (1,6,9),true,(27891/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(27891/125000)⟩, ⟨areaIndex (1,2,6),true,(36873/200000)⟩, ⟨areaIndex (1,4,8),false,(648231/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(627719/1000000)⟩, ⟨areaIndex (1,6,7),true,(135307/1000000)⟩, ⟨areaIndex (1,2,5),true,(207109/500000)⟩,
   ⟨areaIndex (2,4,6),true,(309/2000)⟩, ⟨areaIndex (5,6,9),true,(360441/1000000)⟩, ⟨areaIndex (4,6,9),true,(372173/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(34439/100000)⟩, ⟨areaIndex (3,5,6),true,(445091/1000000)⟩, ⟨areaIndex (3,4,7),true,(35041/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[483, 492, 22, 19, 545, 485],⟨areaIndex (0,4,7),false,(614469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[483, 27, 532, 55, 556, 33, 548],⟨areaIndex (0,6,7),true,(104387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[484, 28, 533, 56, 526, 15, 505],⟨areaIndex (6,7,8),true,(125039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[482, 15, 531, 28, 482],⟨areaIndex (1,3,6),false,(92617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 528, 532, 535, 15, 505],⟨areaIndex (3,6,7),true,(129929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[481, 13, 5, 533, 561, 550, 57],⟨areaIndex (0,5,6),true,(78291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[482, 14, 6, 534, 488, 480, 525],⟨areaIndex (2,3,6),false,(681963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[483, 15, 7, 535, 484, 477],⟨areaIndex (3,6,9),false,(31403/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[66, 5, 521, 32, 527, 50, 47],⟨areaIndex (3,7,9),true,(71291/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[29, 45, 512, 517, 558, 556],⟨areaIndex (0,3,8),true,(61131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[30, 46, 513, 518, 543, 35],⟨areaIndex (1,3,8),true,(143017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[14, 46, 514, 517, 485, 467, 17],⟨areaIndex (2,4,8),false,(68377/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(68377/125000)⟩, ⟨areaIndex (1,3,8),true,(143017/1000000)⟩, ⟨areaIndex (0,3,8),true,(61131/500000)⟩,
   ⟨areaIndex (3,7,9),true,(71291/500000)⟩, ⟨areaIndex (3,6,9),false,(31403/50000)⟩, ⟨areaIndex (2,3,6),false,(681963/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(78291/500000)⟩, ⟨areaIndex (3,6,7),true,(129929/1000000)⟩, ⟨areaIndex (1,3,6),false,(92617/250000)⟩,
   ⟨areaIndex (6,7,8),true,(125039/1000000)⟩, ⟨areaIndex (0,6,7),true,(104387/1000000)⟩, ⟨areaIndex (0,4,7),false,(614469/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[15, 47, 515, 518, 5, 484],⟨areaIndex (2,6,8),false,(538953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[16, 48, 516, 519, 22, 55],⟨areaIndex (3,8,9),true,(105169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[6, 504, 5, 9, 572, 569, 55],⟨areaIndex (0,1,7),true,(107059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[484, 505, 38, 44, 566, 47, 49],⟨areaIndex (0,2,7),true,(12143/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[485, 506, 39, 45, 61, 17, 550],⟨areaIndex (1,2,7),true,(3333/20000)⟩⟩, .regular ⟨.polynomial 52,[15, 507],⟨areaIndex (0,4,9),true,(704237/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 508],⟨areaIndex (0,5,9),true,(704237/1000000)⟩⟩, .regular ⟨.polynomial 76,[23, 509],⟨areaIndex (1,4,9),true,(735157/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 510],⟨areaIndex (1,5,9),true,(735157/1000000)⟩⟩, .regular ⟨.polynomial 0,[509, 11, 529],⟨areaIndex (0,4,8),false,(607771/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[569, 16, 32],⟨areaIndex (0,3,5),true,(694673/1000000)⟩⟩, .regular ⟨.polynomial 56,[63, 45, 14],⟨areaIndex (0,3,9),true,(54943/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(54943/125000)⟩, ⟨areaIndex (0,3,5),true,(694673/1000000)⟩, ⟨areaIndex (0,4,8),false,(607771/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(735157/1000000)⟩, ⟨areaIndex (1,4,9),true,(735157/1000000)⟩, ⟨areaIndex (0,5,9),true,(704237/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704237/1000000)⟩, ⟨areaIndex (1,2,7),true,(3333/20000)⟩, ⟨areaIndex (0,2,7),true,(12143/62500)⟩,
   ⟨areaIndex (0,1,7),true,(107059/1000000)⟩, ⟨areaIndex (3,8,9),true,(105169/1000000)⟩, ⟨areaIndex (2,6,8),false,(538953/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 57,[7, 555, 50],⟨areaIndex (1,2,3),true,(41427/100000)⟩⟩, .regular ⟨.polynomial 77,[26, 553, 31],⟨areaIndex (1,2,4),true,(86373/200000)⟩⟩,
   .regular ⟨.polynomial 58,[50, 539, 23],⟨areaIndex (2,6,8),true,(332101/1000000)⟩⟩, .regular ⟨.polynomial 74,[533, 13, 60],⟨areaIndex (3,5,9),true,(17221/50000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 19, 518],⟨areaIndex (3,6,9),true,(365511/1000000)⟩⟩, .regular ⟨.polynomial 78,[588, 9, 586, 563, 510],⟨areaIndex (0,1,9),true,(5043/50000)⟩⟩,
   .regular ⟨.polynomial 5,[588, 41, 579, 561, 509],⟨areaIndex (0,3,7),true,(35389/250000)⟩⟩, .regular ⟨.polynomial 64,[537, 2, 3, 534, 34],⟨areaIndex (3,8,9),true,(5259/50000)⟩⟩,
   .regular ⟨.polynomial 65,[577, 526, 14, 529, 10],⟨areaIndex (4,5,9),true,(121991/1000000)⟩⟩, .regular ⟨.polynomial 75,[588, 45, 580, 561, 29],⟨areaIndex (0,4,6),true,(131427/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[50, 537, 7, 542, 507],⟨areaIndex (4,6,8),true,(61141/250000)⟩⟩, .regular ⟨.polynomial 13,[49, 538, 8, 541, 508],⟨areaIndex (5,6,8),true,(259141/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(259141/1000000)⟩, ⟨areaIndex (4,6,8),true,(61141/250000)⟩, ⟨areaIndex (0,4,6),true,(131427/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(121991/1000000)⟩, ⟨areaIndex (3,8,9),true,(5259/50000)⟩, ⟨areaIndex (0,3,7),true,(35389/250000)⟩,
   ⟨areaIndex (0,1,9),true,(5043/50000)⟩, ⟨areaIndex (3,6,9),true,(365511/1000000)⟩, ⟨areaIndex (3,5,9),true,(17221/50000)⟩,
   ⟨areaIndex (2,6,8),true,(332101/1000000)⟩, ⟨areaIndex (1,2,4),true,(86373/200000)⟩, ⟨areaIndex (1,2,3),true,(41427/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 14,[6, 51, 18, 570, 512],⟨areaIndex (0,2,9),true,(53051/500000)⟩⟩, .regular ⟨.polynomial 66,[534, 13, 531, 14, 4, 27, 525],⟨areaIndex (5,8,9),true,(36571/250000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 4, 561, 593, 12, 585, 517],⟨areaIndex (0,2,6),true,(178019/1000000)⟩⟩, .regular ⟨.polynomial 23,[557, 28, 552, 572, 55, 570, 521],⟨areaIndex (4,7,8),true,(2569/15625)⟩⟩,
   .regular ⟨.polynomial 24,[67, 29, 553, 572, 54, 571, 522],⟨areaIndex (5,7,8),true,(22527/125000)⟩⟩, .regular ⟨.polynomial 25,[531, 574, 64, 66, 49, 572, 518],⟨areaIndex (4,6,7),true,(174081/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[532, 574, 534, 67, 49, 573, 519],⟨areaIndex (5,6,7),true,(43613/250000)⟩⟩, .regular ⟨.polynomial 67,[554, 27, 588, 69, 20, 561, 531],⟨areaIndex (2,5,7),true,(117921/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[593, 557, 552, 28, 34, 562, 22],⟨areaIndex (2,3,7),true,(19329/125000)⟩⟩, .regular ⟨.polynomial 31,[603, 52, 592, 24, 600, 17, 528],⟨areaIndex (1,3,6),true,(46779/250000)⟩⟩,
   .regular ⟨.polynomial 33,[597, 536, 61, 44, 9, 4, 531],⟨areaIndex (2,6,7),true,(57037/500000)⟩⟩, .regular ⟨.polynomial 34,[596, 539, 558, 69, 592, 38, 534],⟨areaIndex (4,7,9),true,(52569/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(52569/500000)⟩, ⟨areaIndex (2,6,7),true,(57037/500000)⟩, ⟨areaIndex (1,3,6),true,(46779/250000)⟩,
   ⟨areaIndex (2,3,7),true,(19329/125000)⟩, ⟨areaIndex (2,5,7),true,(117921/1000000)⟩, ⟨areaIndex (5,6,7),true,(43613/250000)⟩,
   ⟨areaIndex (4,6,7),true,(174081/1000000)⟩, ⟨areaIndex (5,7,8),true,(22527/125000)⟩, ⟨areaIndex (4,7,8),true,(2569/15625)⟩,
   ⟨areaIndex (0,2,6),true,(178019/1000000)⟩, ⟨areaIndex (5,8,9),true,(36571/250000)⟩, ⟨areaIndex (0,2,9),true,(53051/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 35,[597, 538, 14, 39, 595, 0, 68],⟨areaIndex (0,7,9),true,(3109/20000)⟩⟩, .regular ⟨.polynomial 36,[582, 539, 577, 40, 3, 1, 69],⟨areaIndex (1,7,9),true,(33793/200000)⟩⟩,
   .regular ⟨.polynomial 80,[538, 597, 16],⟨areaIndex (3,4,6),false,(299303/500000)⟩⟩, .regular ⟨.polynomial 81,[45, 49, 8],⟨areaIndex (0,5,7),true,(435421/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 583, 7],⟨areaIndex (1,2,3),true,(207141/500000)⟩⟩, .regular ⟨.polynomial 69,[581, 57, 11],⟨areaIndex (1,4,7),true,(100597/250000)⟩⟩,
   .regular ⟨.polynomial 43,[572, 567, 14],⟨areaIndex (2,4,8),true,(21901/62500)⟩⟩, .regular ⟨.polynomial 44,[573, 567, 7],⟨areaIndex (2,4,9),true,(145569/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 569, 15],⟨areaIndex (2,5,8),true,(391137/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 570, 54],⟨areaIndex (2,6,8),true,(332113/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[566, 561, 23],⟨areaIndex (3,4,6),true,(107641/250000)⟩⟩, .regular ⟨.polynomial 48,[567, 560, 19],⟨areaIndex (3,4,7),true,(21901/62500)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(21901/62500)⟩, ⟨areaIndex (3,4,6),true,(107641/250000)⟩, ⟨areaIndex (2,6,8),true,(332113/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(391137/1000000)⟩, ⟨areaIndex (2,4,9),true,(145569/500000)⟩, ⟨areaIndex (2,4,8),true,(21901/62500)⟩,
   ⟨areaIndex (1,4,7),true,(100597/250000)⟩, ⟨areaIndex (1,2,3),true,(207141/500000)⟩, ⟨areaIndex (0,5,7),true,(435421/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(299303/500000)⟩, ⟨areaIndex (1,7,9),true,(33793/200000)⟩, ⟨areaIndex (0,7,9),true,(3109/20000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 49,[566, 563, 24],⟨areaIndex (3,5,6),true,(445141/1000000)⟩⟩, .regular ⟨.polynomial 70,[567, 29, 23],⟨areaIndex (3,5,9),true,(21529/62500)⟩⟩,
   .regular ⟨.polynomial 50,[20, 14, 552],⟨areaIndex (4,6,9),true,(372219/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 555, 553],⟨areaIndex (5,6,9),true,(90113/250000)⟩⟩,
   .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 52] ⟨areaIndex (2,4,6),true,(77263/500000)⟩, .regular ⟨.polynomial 73,[12],⟨areaIndex (1,2,5),true,(207141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[554, 7, 32, 613, 51, 597, 12],⟨areaIndex (1,6,7),true,(67657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[555, 8, 33, 614, 554, 578],⟨areaIndex (3,5,6),false,(627683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[556, 576, 612, 58, 625, 547],⟨areaIndex (1,4,8),false,(648211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[556, 8, 63, 616, 628, 16, 3],⟨areaIndex (1,2,6),true,(2881/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[69, 28, 68, 36, 40, 50, 20],⟨areaIndex (1,6,9),true,(111591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[554, 563, 22, 19, 616, 556],⟨areaIndex (0,4,7),false,(76803/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(76803/125000)⟩, ⟨areaIndex (1,6,9),true,(111591/500000)⟩, ⟨areaIndex (1,2,6),true,(2881/15625)⟩,
   ⟨areaIndex (1,4,8),false,(648211/1000000)⟩, ⟨areaIndex (3,5,6),false,(627683/1000000)⟩, ⟨areaIndex (1,6,7),true,(67657/500000)⟩,
   ⟨areaIndex (1,2,5),true,(207141/500000)⟩, ⟨areaIndex (2,4,6),true,(77263/500000)⟩, ⟨areaIndex (5,6,9),true,(90113/250000)⟩,
   ⟨areaIndex (4,6,9),true,(372219/1000000)⟩, ⟨areaIndex (3,5,9),true,(21529/62500)⟩, ⟨areaIndex (3,5,6),true,(445141/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[554, 27, 603, 55, 627, 33, 619],⟨areaIndex (0,6,7),true,(104393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[555, 28, 604, 56, 597, 15, 576],⟨areaIndex (6,7,8),true,(62521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[553, 15, 602, 28, 553],⟨areaIndex (1,3,6),false,(370449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[6, 40, 599, 603, 606, 15, 576],⟨areaIndex (3,6,7),true,(129931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[552, 13, 5, 604, 632, 621, 57],⟨areaIndex (0,5,6),true,(19573/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[553, 14, 6, 605, 559, 551, 596],⟨areaIndex (2,3,6),false,(136391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[65, 4, 591, 31, 597, 49, 46],⟨areaIndex (3,7,9),true,(142601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[28, 44, 582, 587, 628, 626],⟨areaIndex (0,3,8),true,(122269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[29, 45, 583, 588, 613, 34],⟨areaIndex (1,3,8),true,(143029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[13, 45, 584, 587, 555, 537, 16],⟨areaIndex (2,4,8),false,(109399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[14, 46, 585, 588, 4, 554],⟨areaIndex (2,6,8),false,(538939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[15, 47, 586, 589, 21, 54],⟨areaIndex (3,8,9),true,(13149/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(13149/125000)⟩, ⟨areaIndex (2,6,8),false,(538939/1000000)⟩, ⟨areaIndex (2,4,8),false,(109399/200000)⟩,
   ⟨areaIndex (1,3,8),true,(143029/1000000)⟩, ⟨areaIndex (0,3,8),true,(122269/1000000)⟩, ⟨areaIndex (3,7,9),true,(142601/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(136391/200000)⟩, ⟨areaIndex (0,5,6),true,(19573/125000)⟩, ⟨areaIndex (3,6,7),true,(129931/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(370449/1000000)⟩, ⟨areaIndex (6,7,8),true,(62521/500000)⟩, ⟨areaIndex (0,6,7),true,(104393/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[553, 574, 36, 42, 635, 45, 47],⟨areaIndex (0,2,7),true,(194301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[554, 575, 37, 43, 59, 15, 619],⟨areaIndex (1,2,7),true,(166673/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 576],⟨areaIndex (0,4,9),true,(704243/1000000)⟩⟩, .regular ⟨.polynomial 76,[20, 577],⟨areaIndex (1,4,9),true,(183791/250000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 578],⟨areaIndex (1,5,9),true,(183791/250000)⟩⟩, .regular ⟨.polynomial 0,[577, 9, 597],⟨areaIndex (0,4,8),false,(151941/250000)⟩⟩,
   .regular ⟨.polynomial 55,[637, 13, 29],⟨areaIndex (0,3,5),true,(27789/40000)⟩⟩, .regular ⟨.polynomial 56,[60, 42, 12],⟨areaIndex (0,3,9),true,(439607/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 623, 47],⟨areaIndex (1,2,3),true,(82861/200000)⟩⟩, .regular ⟨.polynomial 77,[23, 621, 28],⟨areaIndex (1,2,4),true,(43191/100000)⟩⟩,
   .regular ⟨.polynomial 58,[47, 607, 20],⟨areaIndex (2,6,8),true,(83029/250000)⟩⟩, .regular ⟨.polynomial 74,[601, 11, 57],⟨areaIndex (3,5,9),true,(86119/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(86119/250000)⟩, ⟨areaIndex (2,6,8),true,(83029/250000)⟩, ⟨areaIndex (1,2,4),true,(43191/100000)⟩,
   ⟨areaIndex (1,2,3),true,(82861/200000)⟩, ⟨areaIndex (0,3,9),true,(439607/1000000)⟩, ⟨areaIndex (0,3,5),true,(27789/40000)⟩,
   ⟨areaIndex (0,4,8),false,(151941/250000)⟩, ⟨areaIndex (1,5,9),true,(183791/250000)⟩, ⟨areaIndex (1,4,9),true,(183791/250000)⟩,
   ⟨areaIndex (0,4,9),true,(704243/1000000)⟩, ⟨areaIndex (1,2,7),true,(166673/1000000)⟩, ⟨areaIndex (0,2,7),true,(194301/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 60,[20, 17, 586],⟨areaIndex (3,6,9),true,(91383/250000)⟩⟩, .regular ⟨.polynomial 78,[656, 9, 654, 631, 578],⟨areaIndex (0,1,9),true,(100861/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[656, 38, 647, 629, 577],⟨areaIndex (0,3,7),true,(141557/1000000)⟩⟩, .regular ⟨.polynomial 64,[605, 2, 3, 602, 31],⟨areaIndex (3,8,9),true,(105197/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[645, 594, 13, 597, 10],⟨areaIndex (4,5,9),true,(60997/500000)⟩⟩, .regular ⟨.polynomial 75,[656, 42, 648, 629, 26],⟨areaIndex (0,4,6),true,(131439/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[47, 605, 7, 610, 575],⟨areaIndex (4,6,8),true,(61143/250000)⟩⟩, .regular ⟨.polynomial 13,[46, 606, 8, 609, 576],⟨areaIndex (5,6,8),true,(259163/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 48, 17, 638, 580],⟨areaIndex (0,2,9),true,(13263/125000)⟩⟩, .regular ⟨.polynomial 66,[602, 13, 599, 14, 4, 25, 593],⟨areaIndex (5,8,9),true,(146299/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 4, 629, 661, 12, 653, 585],⟨areaIndex (0,2,6),true,(89017/500000)⟩⟩, .regular ⟨.polynomial 23,[625, 26, 620, 640, 52, 638, 589],⟨areaIndex (4,7,8),true,(82209/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(82209/500000)⟩, ⟨areaIndex (0,2,6),true,(89017/500000)⟩, ⟨areaIndex (5,8,9),true,(146299/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(13263/125000)⟩, ⟨areaIndex (5,6,8),true,(259163/1000000)⟩, ⟨areaIndex (4,6,8),true,(61143/250000)⟩,
   ⟨areaIndex (0,4,6),true,(131439/1000000)⟩, ⟨areaIndex (4,5,9),true,(60997/500000)⟩, ⟨areaIndex (3,8,9),true,(105197/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(141557/1000000)⟩, ⟨areaIndex (0,1,9),true,(100861/1000000)⟩, ⟨areaIndex (3,6,9),true,(91383/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 24,[64, 27, 621, 640, 51, 639, 590],⟨areaIndex (5,7,8),true,(45057/250000)⟩⟩, .regular ⟨.polynomial 25,[599, 642, 61, 63, 46, 640, 586],⟨areaIndex (4,6,7),true,(87047/500000)⟩⟩,
   .regular ⟨.polynomial 26,[600, 642, 602, 64, 46, 641, 587],⟨areaIndex (5,6,7),true,(21807/125000)⟩⟩, .regular ⟨.polynomial 67,[622, 26, 656, 66, 20, 629, 599],⟨areaIndex (2,5,7),true,(117929/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[661, 625, 620, 27, 32, 630, 22],⟨areaIndex (2,3,7),true,(154637/1000000)⟩⟩, .regular ⟨.polynomial 31,[671, 49, 660, 24, 668, 17, 596],⟨areaIndex (1,3,6),true,(1497/8000)⟩⟩,
   .regular ⟨.polynomial 33,[665, 604, 58, 41, 9, 4, 599],⟨areaIndex (2,6,7),true,(713/6250)⟩⟩, .regular ⟨.polynomial 34,[664, 607, 626, 66, 660, 36, 602],⟨areaIndex (4,7,9),true,(21029/200000)⟩⟩,
   .regular ⟨.polynomial 35,[665, 606, 14, 37, 663, 0, 65],⟨areaIndex (0,7,9),true,(155467/1000000)⟩⟩, .regular ⟨.polynomial 36,[650, 607, 645, 38, 3, 1, 66],⟨areaIndex (1,7,9),true,(168981/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[606, 665, 16],⟨areaIndex (3,4,6),false,(299297/500000)⟩⟩, .regular ⟨.polynomial 39,[33, 650, 6],⟨areaIndex (1,2,3),true,(41431/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(41431/100000)⟩, ⟨areaIndex (3,4,6),false,(299297/500000)⟩, ⟨areaIndex (1,7,9),true,(168981/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(155467/1000000)⟩, ⟨areaIndex (4,7,9),true,(21029/200000)⟩, ⟨areaIndex (2,6,7),true,(713/6250)⟩,
   ⟨areaIndex (1,3,6),true,(1497/8000)⟩, ⟨areaIndex (2,3,7),true,(154637/1000000)⟩, ⟨areaIndex (2,5,7),true,(117929/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(21807/125000)⟩, ⟨areaIndex (4,6,7),true,(87047/500000)⟩, ⟨areaIndex (5,7,8),true,(45057/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 69,[648, 53, 10],⟨areaIndex (1,4,7),true,(50301/125000)⟩⟩, .regular ⟨.polynomial 43,[639, 634, 13],⟨areaIndex (2,4,8),true,(175209/500000)⟩⟩,
   .regular ⟨.polynomial 44,[640, 634, 6],⟨areaIndex (2,4,9),true,(58229/200000)⟩⟩, .regular ⟨.polynomial 45,[11, 636, 14],⟨areaIndex (2,5,8),true,(391157/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 637, 50],⟨areaIndex (2,6,8),true,(166061/500000)⟩⟩, .regular ⟨.polynomial 47,[633, 628, 22],⟨areaIndex (3,4,6),true,(107643/250000)⟩⟩,
   .regular ⟨.polynomial 48,[634, 627, 18],⟨areaIndex (3,4,7),true,(175209/500000)⟩⟩, .regular ⟨.polynomial 49,[633, 630, 23],⟨areaIndex (3,5,6),true,(445163/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[634, 28, 22],⟨areaIndex (3,5,9),true,(21531/62500)⟩⟩, .regular ⟨.polynomial 50,[19, 13, 619],⟨areaIndex (4,6,9),true,(372239/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 622, 620],⟨areaIndex (5,6,9),true,(45057/125000)⟩⟩, .support 71 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 49] ⟨areaIndex (2,4,6),true,(154537/1000000)⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(154537/1000000)⟩, ⟨areaIndex (5,6,9),true,(45057/125000)⟩, ⟨areaIndex (4,6,9),true,(372239/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(21531/62500)⟩, ⟨areaIndex (3,5,6),true,(445163/1000000)⟩, ⟨areaIndex (3,4,7),true,(175209/500000)⟩,
   ⟨areaIndex (3,4,6),true,(107643/250000)⟩, ⟨areaIndex (2,6,8),true,(166061/500000)⟩, ⟨areaIndex (2,5,8),true,(391157/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(58229/200000)⟩, ⟨areaIndex (2,4,8),true,(175209/500000)⟩, ⟨areaIndex (1,4,7),true,(50301/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 73,[12],⟨areaIndex (1,2,5),true,(41431/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[621, 7, 31, 680, 118, 664, 12],⟨areaIndex (1,6,7),true,(135317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[622, 8, 32, 681, 621, 645],⟨areaIndex (3,5,6),false,(627671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[623, 643, 679, 55, 692, 614],⟨areaIndex (1,4,8),false,(648203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[623, 8, 59, 683, 695, 16, 3],⟨areaIndex (1,2,6),true,(184393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[65, 27, 64, 35, 39, 49, 19],⟨areaIndex (1,6,9),true,(223203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[620, 25, 669, 52, 693, 31, 685],⟨areaIndex (0,6,7),true,(20879/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[621, 26, 670, 53, 663, 14, 642],⟨areaIndex (6,7,8),true,(125043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[619, 14, 668, 26, 619],⟨areaIndex (1,3,6),false,(370441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[5, 38, 665, 669, 672, 14, 642],⟨areaIndex (3,6,7),true,(32483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[59, 2, 655, 27, 661, 45, 42],⟨areaIndex (3,7,9),true,(14261/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[24, 40, 646, 651, 692, 690],⟨areaIndex (0,3,8),true,(122271/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(122271/1000000)⟩, ⟨areaIndex (3,7,9),true,(14261/100000)⟩, ⟨areaIndex (3,6,7),true,(32483/250000)⟩,
   ⟨areaIndex (1,3,6),false,(370441/1000000)⟩, ⟨areaIndex (6,7,8),true,(125043/1000000)⟩, ⟨areaIndex (0,6,7),true,(20879/200000)⟩,
   ⟨areaIndex (1,6,9),true,(223203/1000000)⟩, ⟨areaIndex (1,2,6),true,(184393/1000000)⟩, ⟨areaIndex (1,4,8),false,(648203/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(627671/1000000)⟩, ⟨areaIndex (1,6,7),true,(135317/1000000)⟩, ⟨areaIndex (1,2,5),true,(41431/100000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[9, 40, 647, 650, 15, 47],⟨areaIndex (3,8,9),true,(52601/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[614, 635, 29, 35, 696, 38, 40],⟨areaIndex (0,2,7),true,(97153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[615, 636, 30, 36, 52, 9, 680],⟨areaIndex (1,2,7),true,(41671/250000)⟩⟩, .regular ⟨.polynomial 52,[8, 637],⟨areaIndex (0,4,9),true,(140849/200000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 638],⟨areaIndex (0,5,9),true,(140849/200000)⟩⟩, .regular ⟨.polynomial 76,[15, 639],⟨areaIndex (1,4,9),true,(735167/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[638, 6, 658],⟨areaIndex (0,4,8),false,(303881/500000)⟩⟩, .regular ⟨.polynomial 55,[698, 74, 23],⟨areaIndex (0,3,5),true,(694747/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[53, 35, 9],⟨areaIndex (0,3,9),true,(219817/500000)⟩⟩, .regular ⟨.polynomial 77,[16, 681, 21],⟨areaIndex (1,2,4),true,(43193/100000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 667, 14],⟨areaIndex (2,6,8),true,(332123/1000000)⟩⟩, .regular ⟨.polynomial 74,[661, 10, 49],⟨areaIndex (3,5,9),true,(344501/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(344501/1000000)⟩, ⟨areaIndex (2,6,8),true,(332123/1000000)⟩, ⟨areaIndex (1,2,4),true,(43193/100000)⟩,
   ⟨areaIndex (0,3,9),true,(219817/500000)⟩, ⟨areaIndex (0,3,5),true,(694747/1000000)⟩, ⟨areaIndex (0,4,8),false,(303881/500000)⟩,
   ⟨areaIndex (1,4,9),true,(735167/1000000)⟩, ⟨areaIndex (0,5,9),true,(140849/200000)⟩, ⟨areaIndex (0,4,9),true,(140849/200000)⟩,
   ⟨areaIndex (1,2,7),true,(41671/250000)⟩, ⟨areaIndex (0,2,7),true,(97153/500000)⟩, ⟨areaIndex (3,8,9),true,(52601/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 60,[14, 13, 646],⟨areaIndex (3,6,9),true,(182771/500000)⟩⟩, .regular ⟨.polynomial 64,[663, 0, 1, 660, 22],⟨areaIndex (3,8,9),true,(26301/250000)⟩⟩,
   .regular ⟨.polynomial 75,[713, 32, 705, 686, 17],⟨areaIndex (0,4,6),true,(131443/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 662, 4, 667, 632],⟨areaIndex (4,6,8),true,(9783/40000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 663, 5, 666, 633],⟨areaIndex (5,6,8),true,(259173/1000000)⟩⟩, .regular ⟨.polynomial 14,[63, 38, 13, 695, 637],⟨areaIndex (0,2,9),true,(21221/200000)⟩⟩,
   .regular ⟨.polynomial 66,[659, 9, 656, 10, 61, 18, 650],⟨areaIndex (5,8,9),true,(2286/15625)⟩⟩, .regular ⟨.polynomial 25,[653, 696, 47, 49, 33, 694, 640],⟨areaIndex (4,6,7),true,(1741/10000)⟩⟩,
   .regular ⟨.polynomial 26,[654, 696, 656, 50, 33, 695, 641],⟨areaIndex (5,6,7),true,(87229/500000)⟩⟩, .regular ⟨.polynomial 82,[710, 27, 64, 720, 16, 693, 650],⟨areaIndex (1,5,6),true,(55447/500000)⟩⟩,
   .regular ⟨.polynomial 67,[677, 20, 711, 53, 14, 684, 654],⟨areaIndex (2,5,7),true,(117933/1000000)⟩⟩, .regular ⟨.polynomial 28,[716, 680, 675, 21, 23, 685, 16],⟨areaIndex (2,3,7),true,(77319/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(77319/500000)⟩, ⟨areaIndex (2,5,7),true,(117933/1000000)⟩, ⟨areaIndex (1,5,6),true,(55447/500000)⟩,
   ⟨areaIndex (5,6,7),true,(87229/500000)⟩, ⟨areaIndex (4,6,7),true,(1741/10000)⟩, ⟨areaIndex (5,8,9),true,(2286/15625)⟩,
   ⟨areaIndex (0,2,9),true,(21221/200000)⟩, ⟨areaIndex (5,6,8),true,(259173/1000000)⟩, ⟨areaIndex (4,6,8),true,(9783/40000)⟩,
   ⟨areaIndex (0,4,6),true,(131443/1000000)⟩, ⟨areaIndex (3,8,9),true,(26301/250000)⟩, ⟨areaIndex (3,6,9),true,(182771/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 33,[719, 658, 45, 29, 6, 4, 653],⟨areaIndex (2,6,7),true,(57041/500000)⟩⟩, .regular ⟨.polynomial 34,[718, 661, 680, 52, 714, 26, 656],⟨areaIndex (4,7,9),true,(105147/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[719, 660, 11, 27, 717, 0, 51],⟨areaIndex (0,7,9),true,(155473/1000000)⟩⟩, .regular ⟨.polynomial 80,[659, 718, 12],⟨areaIndex (3,4,6),false,(59859/100000)⟩⟩,
   .regular ⟨.polynomial 81,[95, 33, 7],⟨areaIndex (0,5,7),true,(435437/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 704, 5],⟨areaIndex (1,2,3),true,(207161/500000)⟩⟩,
   .regular ⟨.polynomial 69,[702, 40, 10],⟨areaIndex (1,4,7),true,(402417/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 41, 10],⟨areaIndex (1,5,7),true,(420669/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 7, 34],⟨areaIndex (2,3,6),true,(99663/250000)⟩⟩, .regular ⟨.polynomial 44,[695, 689, 7],⟨areaIndex (2,4,9),true,(291147/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[11, 690, 670],⟨areaIndex (2,5,9),true,(303933/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 692, 39],⟨areaIndex (2,6,8),true,(2657/8000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(2657/8000)⟩, ⟨areaIndex (2,5,9),true,(303933/1000000)⟩, ⟨areaIndex (2,4,9),true,(291147/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(99663/250000)⟩, ⟨areaIndex (1,5,7),true,(420669/1000000)⟩, ⟨areaIndex (1,4,7),true,(402417/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(207161/500000)⟩, ⟨areaIndex (0,5,7),true,(435437/1000000)⟩, ⟨areaIndex (3,4,6),false,(59859/100000)⟩,
   ⟨areaIndex (0,7,9),true,(155473/1000000)⟩, ⟨areaIndex (4,7,9),true,(105147/1000000)⟩, ⟨areaIndex (2,6,7),true,(57041/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 47,[688, 683, 20],⟨areaIndex (3,4,6),true,(17223/40000)⟩⟩, .regular ⟨.polynomial 49,[687, 684, 20],⟨areaIndex (3,5,6),true,(445173/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[688, 24, 19],⟨areaIndex (3,5,9),true,(86127/250000)⟩⟩, .regular ⟨.polynomial 51,[18, 675, 673],⟨areaIndex (5,6,9),true,(180229/500000)⟩⟩,
   .regular ⟨.polynomial 73,[10],⟨areaIndex (1,2,5),true,(207161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,4, false⟩,[673, 4, 26, 732, 673],⟨areaIndex (0,4,6),false,(149729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[674, 5, 27, 733, 171, 717, 11],⟨areaIndex (1,6,7),true,(67659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[675, 6, 28, 734, 674, 698],⟨areaIndex (3,5,6),false,(313833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[675, 6, 111, 735, 747, 14, 3],⟨areaIndex (1,2,6),true,(46099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[672, 681, 18, 16, 746, 718, 665],⟨areaIndex (1,4,7),false,(15271/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 6,2,9, false⟩,[0, 26, 3, 718, 724, 12, 702],⟨areaIndex (2,6,9),true,(27379/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[19, 31, 694, 699, 740, 738],⟨areaIndex (0,3,8),true,(3821/31250)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3821/31250)⟩, ⟨areaIndex (2,6,9),true,(27379/200000)⟩, ⟨areaIndex (1,4,7),false,(15271/25000)⟩,
   ⟨areaIndex (1,2,6),true,(46099/250000)⟩, ⟨areaIndex (3,5,6),false,(313833/500000)⟩, ⟨areaIndex (1,6,7),true,(67659/500000)⟩,
   ⟨areaIndex (0,4,6),false,(149729/500000)⟩, ⟨areaIndex (1,2,5),true,(207161/500000)⟩, ⟨areaIndex (5,6,9),true,(180229/500000)⟩,
   ⟨areaIndex (3,5,9),true,(86127/250000)⟩, ⟨areaIndex (3,5,6),true,(445173/1000000)⟩, ⟨areaIndex (3,4,6),true,(17223/40000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[20, 32, 695, 700, 715, 15],⟨areaIndex (2,3,8),true,(169759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[5, 32, 696, 699, 724, 17, 6],⟨areaIndex (1,7,8),true,(7391/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[6, 33, 697, 700, 713, 15, 3],⟨areaIndex (2,8,9),true,(130757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[7, 34, 698, 701, 12, 38],⟨areaIndex (3,8,9),true,(52603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[665, 686, 26, 32, 42, 7, 730],⟨areaIndex (1,2,7),true,(5209/31250)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5209/31250)⟩, ⟨areaIndex (3,8,9),true,(52603/500000)⟩, ⟨areaIndex (2,8,9),true,(130757/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(7391/50000)⟩, ⟨areaIndex (2,3,8),true,(169759/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3821/31250)⟩, ⟨areaIndex (0,4,6),false,(149729/500000)⟩, ⟨areaIndex (0,5,7),true,(435437/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(140849/200000)⟩, ⟨areaIndex (0,7,9),true,(155473/1000000)⟩, ⟨areaIndex (1,2,4),false,(77559/100000)⟩,
   ⟨areaIndex (1,2,7),true,(5209/31250)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(402417/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(735167/1000000)⟩, ⟨areaIndex (1,7,8),true,(7391/50000)⟩, ⟨areaIndex (2,3,8),true,(169759/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(2657/8000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(130757/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(17223/40000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(52603/500000)⟩,
   ⟨areaIndex (5,6,9),true,(180229/500000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpmStage0
