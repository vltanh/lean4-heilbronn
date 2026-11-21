module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((23981/200000),(937353/4000000)), ((105987/1000000),(266491/1000000)), ((1382651/2000000),(881577/1000000)), ((131659/200000),(907/1000)), ((105987/1000000),(266491/1000000)), ((162781/200000),(199473/200000)), ((198987/1000000),(546017/1000000)), ((264851/1000000),(2667/4000)), ((227957/500000),(769289/1000000)), ((42581/200000),(280531/500000)), ((352143/500000),(87867/100000)), ((118417/200000),(416869/500000)), ((167959/200000),(1)), ((23981/200000),(680741/2000000))]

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
   Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (1,6,8) false, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩, ⟨areaIndex (1,4,9),false,(894013/1000000)⟩, ⟨areaIndex (1,3,5),false,(197557496949/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894013/1000000)⟩, ⟨areaIndex (1,2,8),false,(32331942771/50000000000)⟩, ⟨areaIndex (1,2,5),false,(15470926407/20000000000)⟩,
   ⟨areaIndex (1,2,4),false,(77559/100000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(176019/200000)⟩,
   ⟨areaIndex (0,3,5),false,(43873/50000)⟩, ⟨areaIndex (0,3,4),false,(82303265907/100000000000)⟩, ⟨areaIndex (0,2,5),false,(38677427721/50000000000)⟩,
   ⟨areaIndex (0,2,4),false,(80782511317/100000000000)⟩, ⟨areaIndex (0,2,3),false,(3309365510319/4000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(34514467983/100000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105987/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(77243633549/100000000000)⟩, ⟨areaIndex (1,3,4),true,(733509/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(849669/2000000)⟩,
   ⟨areaIndex (1,2,3),true,(111866570871/400000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(816361496181/2000000000000)⟩, ⟨areaIndex (0,5,6),true,(461304995529/4000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(1518040849933/4000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(20543874371/50000000000)⟩, ⟨areaIndex (0,2,4),true,(4433266402019/8000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(98421547189/200000000000)⟩, ⟨areaIndex (0,1,9),true,(4027824779/40000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105987/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(17696734093/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1679153039/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (15470926407/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (38677427721/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (80782511317/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (3309365510319/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (4027824779/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 4 5 6

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 2 4 5 6

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 6 1 2 3 4

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 9 2 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 1 3 6

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 7 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 1 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 4 0 2 5 6

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 6 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 6 0 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,5,6,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[(0,3,4),(3,4,7)]), ((-105741/100000),[(0,3,4)]), ((-105741/100000),[(0,4,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 0 1 7 3 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,5) 6

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,7) 6

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 7 0 3 4 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 54, 22],⟨areaIndex (0,4,8),false,(637033/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 35, 23],⟨areaIndex (2,4,8),false,(653577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 28, 60, 34, 0],⟨areaIndex (0,2,7),true,(68659/500000)⟩⟩, .regular ⟨.polynomial 3,[47, 29, 46, 35, 1],⟨areaIndex (1,2,7),true,(100151/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 27, 61, 43, 7],⟨areaIndex (0,3,7),true,(6371/50000)⟩⟩, .regular ⟨.polynomial 5,[71, 27, 59, 46, 15],⟨areaIndex (1,3,8),true,(643/6250)⟩⟩,
   .regular ⟨.polynomial 6,[65, 30, 59, 41, 16],⟨areaIndex (2,4,5),true,(141037/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 37, 57, 49, 8],⟨areaIndex (0,2,9),true,(51809/500000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 63, 26, 74, 45, 64, 18],⟨areaIndex (1,5,6),true,(13799/125000)⟩⟩, .regular ⟨.polynomial 9,[2, 64, 27, 69, 38, 66, 18],⟨areaIndex (2,4,6),true,(140661/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 62, 45, 73, 54, 65, 13],⟨areaIndex (0,2,6),true,(145479/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 57, 28, 3, 43, 58, 19],⟨areaIndex (2,5,7),true,(24797/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(24797/250000)⟩, ⟨areaIndex (0,2,6),true,(145479/1000000)⟩, ⟨areaIndex (2,4,6),true,(140661/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(13799/125000)⟩, ⟨areaIndex (0,2,9),true,(51809/500000)⟩, ⟨areaIndex (2,4,5),true,(141037/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(643/6250)⟩, ⟨areaIndex (0,3,7),true,(6371/50000)⟩, ⟨areaIndex (1,2,7),true,(100151/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(68659/500000)⟩, ⟨areaIndex (2,4,8),false,(653577/1000000)⟩, ⟨areaIndex (0,4,8),false,(637033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 6, 38, 53, 43, 51, 19],⟨areaIndex (4,7,8),true,(37367/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 7, 39, 53, 41, 52, 20],⟨areaIndex (5,7,8),true,(82233/500000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 4, 69, 58, 77, 49, 26],⟨areaIndex (1,3,6),true,(79809/500000)⟩⟩, .regular ⟨.polynomial 15,[72, 41, 37, 12, 69, 47, 14],⟨areaIndex (2,3,7),true,(6747/50000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 12, 54, 0, 56, 48, 19],⟨areaIndex (2,5,7),true,(6673/62500)⟩⟩, .regular ⟨.polynomial 17,[46, 74, 66, 52, 6, 41, 28],⟨areaIndex (3,4,6),true,(204393/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 36, 74, 55, 82, 0, 20],⟨areaIndex (0,4,6),true,(25311/250000)⟩⟩, .regular ⟨.polynomial 19,[79, 37, 54, 68, 76, 48, 31],⟨areaIndex (3,5,6),true,(377/1600)⟩⟩,
   .regular ⟨.polynomial 20,[77, 34, 44, 66, 73, 39, 29],⟨areaIndex (4,7,9),true,(93269/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 60, 5],⟨areaIndex (1,2,3),true,(328091/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 58, 37],⟨areaIndex (1,5,7),true,(37049/125000)⟩⟩, .regular ⟨.polynomial 23,[23, 7, 55],⟨areaIndex (3,4,7),false,(611637/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(611637/1000000)⟩, ⟨areaIndex (1,5,7),true,(37049/125000)⟩, ⟨areaIndex (1,2,3),true,(328091/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93269/1000000)⟩, ⟨areaIndex (3,5,6),true,(377/1600)⟩, ⟨areaIndex (0,4,6),true,(25311/250000)⟩,
   ⟨areaIndex (3,4,6),true,(204393/1000000)⟩, ⟨areaIndex (2,5,7),true,(6673/62500)⟩, ⟨areaIndex (2,3,7),true,(6747/50000)⟩,
   ⟨areaIndex (1,3,6),true,(79809/500000)⟩, ⟨areaIndex (5,7,8),true,(82233/500000)⟩, ⟨areaIndex (4,7,8),true,(37367/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 50, 11],⟨areaIndex (2,4,8),true,(83867/250000)⟩⟩, .regular ⟨.polynomial 25,[8, 51, 11],⟨areaIndex (2,5,8),true,(182117/500000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 46, 13],⟨areaIndex (3,4,7),true,(83867/250000)⟩⟩, .support 27 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (105741/100000)⟩ [84, 3] ⟨areaIndex (0,4,7),true,(29257/100000)⟩,
   .regular ⟨.polynomial 28,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[42, 13, 24, 26, 82, 22, 53],⟨areaIndex (4,5,7),true,(50199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[41, 59, 79, 19, 87, 65, 54],⟨areaIndex (3,4,6),true,(31857/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[42, 60, 80, 20, 3, 63, 1],⟨areaIndex (4,6,7),true,(7399/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[42, 1, 13, 87, 99, 10, 76],⟨areaIndex (1,2,6),true,(31883/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[43, 55, 84, 87, 92, 33],⟨areaIndex (2,4,8),false,(29361/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[43, 14, 83, 89, 96, 73, 11],⟨areaIndex (1,6,7),true,(114557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[44, 56, 83, 89, 97, 74, 12],⟨areaIndex (1,7,8),true,(114557/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(114557/1000000)⟩, ⟨areaIndex (1,6,7),true,(114557/1000000)⟩, ⟨areaIndex (2,4,8),false,(29361/50000)⟩,
   ⟨areaIndex (1,2,6),true,(31883/200000)⟩, ⟨areaIndex (4,6,7),true,(7399/62500)⟩, ⟨areaIndex (3,4,6),true,(31857/125000)⟩,
   ⟨areaIndex (4,5,7),true,(50199/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,7),true,(29257/100000)⟩,
   ⟨areaIndex (3,4,7),true,(83867/250000)⟩, ⟨areaIndex (2,5,8),true,(182117/500000)⟩, ⟨areaIndex (2,4,8),true,(83867/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 15, 82, 8, 103, 80, 78],⟨areaIndex (1,2,7),true,(25613/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[42, 66, 28, 4, 78, 72, 61],⟨areaIndex (3,4,6),true,(255773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 64, 2, 1, 76, 31, 54],⟨areaIndex (4,5,7),true,(103377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,4, true⟩,[42, 1, 76, 24, 104, 96],⟨areaIndex (0,4,6),true,(20503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[43, 2, 77, 25, 104, 96, 93],⟨areaIndex (0,5,6),true,(155519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[41, 14, 73, 25, 108, 107, 106],⟨areaIndex (0,1,7),true,(26097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[8, 29, 68, 74, 101, 100],⟨areaIndex (0,2,7),true,(30567/200000)⟩⟩, .regular ⟨.polynomial 29,[6, 82, 27],⟨areaIndex (1,2,3),true,(71201/200000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 35, 73],⟨areaIndex (1,2,5),true,(362807/1000000)⟩⟩, .regular ⟨.polynomial 31,[82, 10, 13],⟨areaIndex (1,4,7),true,(325941/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 6, 81, 109, 90, 101, 49],⟨areaIndex (0,2,6),true,(157209/1000000)⟩⟩, .regular ⟨.polynomial 12,[79, 41, 73, 88, 22, 86, 54],⟨areaIndex (4,7,8),true,(31407/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(31407/200000)⟩, ⟨areaIndex (0,2,6),true,(157209/1000000)⟩, ⟨areaIndex (1,4,7),true,(325941/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(362807/1000000)⟩, ⟨areaIndex (1,2,3),true,(71201/200000)⟩, ⟨areaIndex (0,2,7),true,(30567/200000)⟩,
   ⟨areaIndex (0,1,7),true,(26097/250000)⟩, ⟨areaIndex (0,5,6),true,(155519/1000000)⟩, ⟨areaIndex (0,4,6),true,(20503/200000)⟩,
   ⟨areaIndex (4,5,7),true,(103377/1000000)⟩, ⟨areaIndex (3,4,6),true,(255773/1000000)⟩, ⟨areaIndex (1,2,7),true,(25613/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[31, 42, 74, 88, 22, 87, 55],⟨areaIndex (5,7,8),true,(168147/1000000)⟩⟩, .regular ⟨.polynomial 32,[73, 6, 102, 33, 105, 81, 59],⟨areaIndex (2,5,7),true,(110937/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[107, 76, 72, 7, 104, 82, 49],⟨areaIndex (2,3,7),true,(27441/200000)⟩⟩, .regular ⟨.polynomial 18,[117, 69, 107, 88, 115, 13, 53],⟨areaIndex (0,4,6),true,(53041/500000)⟩⟩,
   .regular ⟨.polynomial 19,[112, 70, 87, 11, 109, 81, 64],⟨areaIndex (3,5,6),true,(54031/200000)⟩⟩, .regular ⟨.polynomial 21,[16, 92, 2],⟨areaIndex (1,2,3),true,(35827/100000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 80, 5],⟨areaIndex (2,5,8),true,(93021/250000)⟩⟩, .regular ⟨.polynomial 26,[77, 75, 7],⟨areaIndex (3,4,7),true,(68607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[67, 85, 15, 9, 113, 91, 80],⟨areaIndex (3,4,6),true,(71521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[67, 0, 5, 112, 15, 96, 11],⟨areaIndex (1,6,7),true,(1541/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[68, 80, 109, 112, 16, 97, 12],⟨areaIndex (1,7,8),true,(3769/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[68, 6, 18, 114, 126, 5, 14],⟨areaIndex (1,2,6),true,(42153/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(42153/250000)⟩, ⟨areaIndex (1,7,8),true,(3769/31250)⟩, ⟨areaIndex (1,6,7),true,(1541/12500)⟩,
   ⟨areaIndex (3,4,6),true,(71521/250000)⟩, ⟨areaIndex (3,4,7),true,(68607/200000)⟩, ⟨areaIndex (2,5,8),true,(93021/250000)⟩,
   ⟨areaIndex (1,2,3),true,(35827/100000)⟩, ⟨areaIndex (3,5,6),true,(54031/200000)⟩, ⟨areaIndex (0,4,6),true,(53041/500000)⟩,
   ⟨areaIndex (2,3,7),true,(27441/200000)⟩, ⟨areaIndex (2,5,7),true,(110937/1000000)⟩, ⟨areaIndex (5,7,8),true,(168147/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[65, 89, 51, 0, 14, 92, 21],⟨areaIndex (4,6,7),true,(123267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[65, 87, 2, 24, 99, 54, 77],⟨areaIndex (4,5,7),true,(103827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[62, 6, 94, 11, 129, 128, 127],⟨areaIndex (0,1,7),true,(104423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[63, 7, 95, 12, 34, 87],⟨areaIndex (3,5,7),false,(64311/100000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 55, 93],⟨areaIndex (1,2,5),true,(93001/250000)⟩⟩, .regular ⟨.polynomial 31,[102, 7, 4],⟨areaIndex (1,4,7),true,(339547/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 60, 92, 106, 11, 105, 73],⟨areaIndex (5,7,8),true,(169817/1000000)⟩⟩, .regular ⟨.polynomial 32,[91, 24, 120, 16, 123, 99, 77],⟨areaIndex (2,5,7),true,(111193/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[134, 86, 124, 105, 132, 11, 70],⟨areaIndex (0,4,6),true,(13617/125000)⟩⟩, .regular ⟨.polynomial 33,[1, 94, 83],⟨areaIndex (2,5,9),true,(297193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[80, 13, 1, 125, 7, 109, 4],⟨areaIndex (1,6,7),true,(124829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[81, 93, 122, 125, 8, 110, 5],⟨areaIndex (1,7,8),true,(122149/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(122149/1000000)⟩, ⟨areaIndex (1,6,7),true,(124829/1000000)⟩, ⟨areaIndex (2,5,9),true,(297193/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(13617/125000)⟩, ⟨areaIndex (2,5,7),true,(111193/1000000)⟩, ⟨areaIndex (5,7,8),true,(169817/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(339547/1000000)⟩, ⟨areaIndex (1,2,5),true,(93001/250000)⟩, ⟨areaIndex (3,5,7),false,(64311/100000)⟩,
   ⟨areaIndex (0,1,7),true,(104423/1000000)⟩, ⟨areaIndex (4,5,7),true,(103827/1000000)⟩, ⟨areaIndex (4,6,7),true,(123267/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[81, 19, 31, 127, 139, 18, 7],⟨areaIndex (1,2,6),true,(84793/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[78, 102, 64, 0, 7, 105, 11],⟨areaIndex (4,6,7),true,(62507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[78, 100, 2, 37, 112, 67, 90],⟨areaIndex (4,5,7),true,(103941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[11, 8, 95, 96, 108, 5, 100],⟨areaIndex (2,8,9),true,(3829/31250)⟩⟩,
   .regular ⟨.polynomial 30,[3, 67, 105],⟨areaIndex (1,2,5),true,(186489/500000)⟩⟩, .regular ⟨.polynomial 31,[114, 6, 3],⟨areaIndex (1,4,7),true,(342843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[88, 21, 9, 133, 15, 117, 0],⟨areaIndex (1,6,7),true,(62601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[89, 101, 130, 133, 16, 118, 1],⟨areaIndex (1,7,8),true,(61261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[89, 27, 39, 135, 147, 26, 3],⟨areaIndex (1,2,6),true,(16969/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[86, 110, 72, 0, 3, 113, 6],⟨areaIndex (4,6,7),true,(125437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[86, 108, 2, 45, 120, 75, 98],⟨areaIndex (4,5,7),true,(103969/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 74, 112],⟨areaIndex (1,2,5),true,(186541/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(186541/500000)⟩, ⟨areaIndex (4,5,7),true,(103969/1000000)⟩, ⟨areaIndex (4,6,7),true,(125437/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(16969/100000)⟩, ⟨areaIndex (1,7,8),true,(61261/500000)⟩, ⟨areaIndex (1,6,7),true,(62601/500000)⟩,
   ⟨areaIndex (1,4,7),true,(342843/1000000)⟩, ⟨areaIndex (1,2,5),true,(186489/500000)⟩, ⟨areaIndex (2,8,9),true,(3829/31250)⟩,
   ⟨areaIndex (4,5,7),true,(103941/1000000)⟩, ⟨areaIndex (4,6,7),true,(62507/500000)⟩, ⟨areaIndex (1,2,6),true,(84793/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[121, 5, 2],⟨areaIndex (1,4,7),true,(343639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[95, 28, 16, 140, 22, 124, 0],⟨areaIndex (1,6,7),true,(125291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[96, 108, 137, 140, 23, 125, 1],⟨areaIndex (1,7,8),true,(30653/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[96, 34, 46, 142, 154, 33, 3],⟨areaIndex (1,2,6),true,(169701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[93, 117, 79, 0, 3, 120, 5],⟨areaIndex (4,6,7),true,(125539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[93, 115, 2, 52, 127, 82, 105],⟨areaIndex (4,5,7),true,(12997/125000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 81, 119],⟨areaIndex (1,2,5),true,(373093/1000000)⟩⟩, .regular ⟨.polynomial 31,[128, 5, 2],⟨areaIndex (1,4,7),true,(34383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[102, 35, 23, 147, 29, 131, 0],⟨areaIndex (1,6,7),true,(125313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[103, 115, 144, 147, 30, 132, 1],⟨areaIndex (1,7,8),true,(122633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[103, 41, 53, 149, 161, 40, 3],⟨areaIndex (1,2,6),true,(84851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[100, 124, 86, 0, 3, 127, 5],⟨areaIndex (4,6,7),true,(31391/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(31391/250000)⟩, ⟨areaIndex (1,2,6),true,(84851/500000)⟩, ⟨areaIndex (1,7,8),true,(122633/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(125313/1000000)⟩, ⟨areaIndex (1,4,7),true,(34383/100000)⟩, ⟨areaIndex (1,2,5),true,(373093/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12997/125000)⟩, ⟨areaIndex (4,6,7),true,(125539/1000000)⟩, ⟨areaIndex (1,2,6),true,(169701/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(30653/250000)⟩, ⟨areaIndex (1,6,7),true,(125291/1000000)⟩, ⟨areaIndex (1,4,7),true,(343639/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[100, 122, 2, 59, 134, 89, 112],⟨areaIndex (4,5,7),true,(103977/1000000)⟩⟩, .regular ⟨.polynomial 31,[134, 4, 1],⟨areaIndex (1,4,7),true,(343877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[108, 41, 29, 153, 35, 137, 0],⟨areaIndex (1,6,7),true,(62659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[104, 128, 90, 4, 1, 131, 2],⟨areaIndex (4,6,7),true,(125569/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[137, 1, 0],⟨areaIndex (1,4,7),true,(343887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[111, 123, 152, 155, 38, 140, 0],⟨areaIndex (1,7,8),true,(1533/12500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1533/12500)⟩, ⟨areaIndex (1,4,7),true,(343887/1000000)⟩, ⟨areaIndex (4,6,7),true,(125569/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(62659/500000)⟩, ⟨areaIndex (1,4,7),true,(343877/1000000)⟩, ⟨areaIndex (4,5,7),true,(103977/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(77559/100000)⟩, ⟨areaIndex (1,7,8),true,(1533/12500)⟩,
   ⟨areaIndex (2,4,6),true,(140661/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(3829/31250)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlpStage0
