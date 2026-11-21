module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlmStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,3,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (1,6,8) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(23275501083/100000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,6),false,(648583762937/1000000000000)⟩,
   ⟨areaIndex (2,8,9),false,(511599263057/2000000000000)⟩, ⟨areaIndex (2,3,9),false,(97182462231/400000000000)⟩, ⟨areaIndex (2,3,8),false,(129768346087/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(373957348477/400000000000)⟩, ⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩, ⟨areaIndex (1,4,9),false,(894013/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140734632447/200000000000)⟩, ⟨areaIndex (1,3,5),false,(197557496949/200000000000)⟩, ⟨areaIndex (1,3,4),false,(894013/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(713833/1000000)⟩, ⟨areaIndex (0,7,8),false,(483645276737/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(43873/50000)⟩,
   ⟨areaIndex (0,4,9),false,(176019/200000)⟩, ⟨areaIndex (0,3,9),false,(157419/200000)⟩, ⟨areaIndex (0,3,7),false,(2155618139983/4000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(43873/50000)⟩, ⟨areaIndex (0,3,4),false,(82303265907/100000000000)⟩, ⟨areaIndex (0,2,8),false,(734655680991/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(38677427721/50000000000)⟩, ⟨areaIndex (0,2,4),false,(80782511317/100000000000)⟩, ⟨areaIndex (0,2,3),false,(3309365510319/4000000000000)⟩,
   ⟨areaIndex (0,1,8),false,(1462562515619/4000000000000)⟩, ⟨areaIndex (0,1,5),false,(11691759643/50000000000)⟩, ⟨areaIndex (0,1,4),false,(266491/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(1654386209677/4000000000000)⟩, ⟨areaIndex (0,1,2),false,(72700161327/400000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(34514467983/100000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(43011746779/400000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(51410886321/100000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(87559/200000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105987/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(733509/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(816361496181/2000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(1518040849933/4000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(2345613790323/4000000000000)⟩,
   ⟨areaIndex (0,2,9),true,(191828738847/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(4433266402019/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (23275501083/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (648583762937/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (511599263057/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (97182462231/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (373957348477/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (713833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,8) true false
      [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10])] (483645276737/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (43873/50000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (2155618139983/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (734655680991/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (1462562515619/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (11691759643/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (266491/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (1654386209677/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (72700161327/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (34514467983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (43011746779/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (51410886321/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (733509/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (816361496181/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2345613790323/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (191828738847/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4433266402019/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,6,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,6,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,2,6,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,3,6,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨0,4,6,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨0,5,6,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨0,6,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨1,3,4,6,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,0,3,6,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨3,1,4,6,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 2 1 3 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 3 1 4 6 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 3 1 5 6 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 3 1 6 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 3 2 4 6 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 3 2 4 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 9 1 3 6 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 9 1 4 5 6

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 8 0 3 6 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 7 0 3 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 7 0 4 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 0 4 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,2,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,6,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,2,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,6,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,6,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,5,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,6,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,6,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,3,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,4,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,6,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,5,6,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((-1),[(0,8,9),(0,2,8)]), ((897/1000),[(0,8,9)]), ((-897/1000),[(2,8,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 8) (b := 0) (c := 2) (d := 9) (sg := true) (ps := [6, 7]) (i := 2) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((-1),[(0,2,8),(0,8,9)]), ((-897/1000),[(0,2,8)]), ((897/1000),[(0,2,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 8) (c := 9) (d := 2) (sg := false) (ps := [6, 7]) (i := 2) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((1),[(0,3,9),(0,8,9)]), ((897/1000),[(0,3,9)]), ((897/1000),[(3,8,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 9) (b := 0) (c := 8) (d := 3) (sg := false) (ps := [6, 7]) (i := 2) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((105741/100000),[(0,3,9)]), ((-105741/100000),[(1,3,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((-1),[(0,8,9),(0,1,8)]), ((105741/100000),[(0,8,9)]), ((-105741/100000),[(1,8,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 8 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .fan (0,1,8) 6

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,3,7) 6

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,4,7) 6

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (0,5,7) 6

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,4,8) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (2,5,8) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,3,4,6,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨0,3,5,6,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 3 2 5 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 6 7 0 1 2 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 6 7 2 3 4 5

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 6 8 0 1 3 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,1,3,6)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,3,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,1,8,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,2,8,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,3,6,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,5,6,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (3,4,8,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (0,1,3) 6

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,3,6) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (3,5,6) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨0,1,3,6,7⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨3,2,4,6,8⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨8,1,3,6,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 1 8 0 3 6 9

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 3 5 0 2 4 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 4 7 0 2 8 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 4 7 2 3 5 6

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 4 8 2 3 5 6

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 7 9 2 3 4 5

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,3,4,8)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (0,3,5,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (1,4,6,8)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (2,3,6,7)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (2,4,7,9)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (2,5,7,9)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (3,4,7,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (0,2,4) 6

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .fan (0,7,8) 6

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 4 9 2 3 5 6

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 7 9 2 4 5 8

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .affine (0,2,3,6)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,2,4,6)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (3,4,6,8)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .fan (3,4,7) 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨3,4,6,7,8⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨6,0,2,7,8⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨6,0,3,4,7⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨8,1,2,3,6⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨6,0,3,5,7⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .six 4 7 0 1 2 8

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .affine (0,1,3,4)

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .affine (0,2,5,6)

def clause122 : Clause := [(relation122.index facts true).getD []]

def terms123 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause123 : Clause := [(terms123.index facts).getD []]

theorem clause123_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause123).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms123 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms123,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation124 : Relation := .fan (0,2,3) 7

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .six 0 2 1 3 6 8

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .six 2 7 3 4 5 6

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .six 2 7 3 4 6 8

def clause128 : Clause := [(relation128.index facts true).getD []]

def terms129 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause129 : Clause := [(terms129.index facts).getD []]

theorem clause129_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause129).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms129 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms129,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation130 : Relation := .fan (0,2,5) 6

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .fan (0,4,9) 6

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .plucker ⟨2,4,5,6,8⟩

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 4 8 0 2 3 5

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .affine (0,1,3,5)

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .affine (0,1,4,6)

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .affine (0,1,5,6)

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .affine (0,1,5,7)

def clause141 : Clause := [(relation141.index facts true).getD []]

def relation142 : Relation := .affine (0,3,5,6)

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .affine (1,3,5,6)

def clause143 : Clause := [(relation143.index facts true).getD []]

def relation144 : Relation := .fan (1,2,5) 6

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .fan (3,4,9) 8

def clause145 : Clause := [(relation145.index facts true).getD []]

def relation146 : Relation := .fan (3,5,9) 8

def clause146 : Clause := [(relation146.index facts true).getD []]

def relation147 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause147 : Clause := [(relation147.index facts true).getD []]

def relation148 : Relation := .plucker ⟨5,2,3,6,9⟩

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .plucker ⟨6,0,1,7,8⟩

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .six 0 6 2 4 7 8

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .six 0 7 1 3 6 8

def clause151 : Clause := [(relation151.index facts true).getD []]

def relation152 : Relation := .six 0 8 1 2 4 9

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .affine (0,1,2,3)

def clause153 : Clause := [(relation153.index facts true).getD []]

def relation154 : Relation := .affine (0,1,2,8)

def clause154 : Clause := [(relation154.index facts true).getD []]

def relation155 : Relation := .affine (0,2,3,7)

def clause155 : Clause := [(relation155.index facts true).getD []]

def relation156 : Relation := .affine (0,4,6,9)

def clause156 : Clause := [(relation156.index facts true).getD []]

def relation157 : Relation := .affine (0,5,6,9)

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .affine (1,2,5,6)

def clause158 : Clause := [(relation158.index facts true).getD []]

def relation159 : Relation := .affine (1,3,4,6)

def clause159 : Clause := [(relation159.index facts true).getD []]

def relation160 : Relation := .affine (2,3,5,8)

def clause160 : Clause := [(relation160.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   clause123_holds S hs,
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   clause129_holds S hs,
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 71, 35],⟨areaIndex (0,4,8),false,(637033/1000000)⟩⟩, .regular ⟨.polynomial 1,[72, 67, 35],⟨areaIndex (0,3,5),true,(29709/50000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 73, 36],⟨areaIndex (0,5,8),false,(34573/50000)⟩⟩, .regular ⟨.polynomial 2,[14, 60, 38],⟨areaIndex (1,4,8),false,(708013/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 51, 39],⟨areaIndex (2,4,8),false,(653577/1000000)⟩⟩, .regular ⟨.polynomial 4,[87, 66, 85, 80, 25],⟨areaIndex (0,1,9),true,(62139/500000)⟩⟩,
   .regular ⟨.polynomial 5,[85, 70, 83, 79, 23],⟨areaIndex (0,2,6),true,(67907/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 78, 83, 80, 30],⟨areaIndex (0,6,8),true,(93277/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[87, 70, 83, 80, 24],⟨areaIndex (0,2,7),true,(57999/500000)⟩⟩, .regular ⟨.polynomial 8,[0, 1, 85, 73, 22],⟨areaIndex (0,2,6),true,(7791/50000)⟩⟩,
   .regular ⟨.polynomial 9,[83, 72, 80, 74, 27],⟨areaIndex (0,6,9),true,(67907/500000)⟩⟩, .regular ⟨.polynomial 10,[84, 72, 82, 0, 27],⟨areaIndex (0,6,8),true,(98047/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(98047/1000000)⟩, ⟨areaIndex (0,6,9),true,(67907/500000)⟩, ⟨areaIndex (0,2,6),true,(7791/50000)⟩,
   ⟨areaIndex (0,2,7),true,(57999/500000)⟩, ⟨areaIndex (0,6,8),true,(93277/1000000)⟩, ⟨areaIndex (0,2,6),true,(67907/500000)⟩,
   ⟨areaIndex (0,1,9),true,(62139/500000)⟩, ⟨areaIndex (2,4,8),false,(653577/1000000)⟩, ⟨areaIndex (1,4,8),false,(708013/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(34573/50000)⟩, ⟨areaIndex (0,3,5),true,(29709/50000)⟩, ⟨areaIndex (0,4,8),false,(637033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[80, 1, 79, 0, 24],⟨areaIndex (0,4,6),true,(20941/125000)⟩⟩, .regular ⟨.polynomial 12,[79, 2, 78, 1, 25],⟨areaIndex (0,5,6),true,(172983/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 75, 2, 76, 27],⟨areaIndex (0,6,9),true,(76151/500000)⟩⟩, .regular ⟨.polynomial 14,[74, 65, 72, 70, 11],⟨areaIndex (1,3,6),true,(27141/250000)⟩⟩,
   .regular ⟨.polynomial 15,[92, 64, 38, 21, 39],⟨areaIndex (2,4,8),true,(164367/500000)⟩⟩, .regular ⟨.polynomial 16,[96, 57, 7, 64, 37],⟨areaIndex (2,3,6),true,(56657/200000)⟩⟩,
   .regular ⟨.polynomial 17,[96, 57, 94, 62, 13],⟨areaIndex (0,2,7),true,(35521/200000)⟩⟩, .regular ⟨.polynomial 18,[67, 62, 1, 64, 25],⟨areaIndex (2,4,6),true,(101619/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[99, 55, 91, 68, 39],⟨areaIndex (2,3,8),true,(156839/1000000)⟩⟩, .regular ⟨.polynomial 20,[91, 69, 40, 25, 44],⟨areaIndex (3,4,9),true,(170229/500000)⟩⟩,
   .regular ⟨.polynomial 21,[93, 0, 92, 57, 41],⟨areaIndex (3,8,9),true,(11689/100000)⟩⟩, .regular ⟨.polynomial 22,[82, 56, 7, 58, 25],⟨areaIndex (1,3,8),true,(15093/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(15093/125000)⟩, ⟨areaIndex (3,8,9),true,(11689/100000)⟩, ⟨areaIndex (3,4,9),true,(170229/500000)⟩,
   ⟨areaIndex (2,3,8),true,(156839/1000000)⟩, ⟨areaIndex (2,4,6),true,(101619/1000000)⟩, ⟨areaIndex (0,2,7),true,(35521/200000)⟩,
   ⟨areaIndex (2,3,6),true,(56657/200000)⟩, ⟨areaIndex (2,4,8),true,(164367/500000)⟩, ⟨areaIndex (1,3,6),true,(27141/250000)⟩,
   ⟨areaIndex (0,6,9),true,(76151/500000)⟩, ⟨areaIndex (0,5,6),true,(172983/1000000)⟩, ⟨areaIndex (0,4,6),true,(20941/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[102, 60, 93, 72, 43],⟨areaIndex (2,4,5),true,(141037/1000000)⟩⟩, .regular ⟨.polynomial 24,[94, 3, 92, 61, 44],⟨areaIndex (4,5,9),true,(11689/100000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 31, 97, 9, 102],⟨areaIndex (3,4,8),false,(194181/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 32, 98, 69, 103],⟨areaIndex (3,5,8),false,(13271/62500)⟩⟩,
   .regular ⟨.polynomial 27,[91, 65, 89, 67, 48],⟨areaIndex (7,8,9),true,(123171/1000000)⟩⟩, .regular ⟨.polynomial 28,[87, 105, 61, 111, 5, 10, 52],⟨areaIndex (1,7,8),true,(22877/200000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 101, 80, 104, 84, 103, 57],⟨areaIndex (4,6,8),true,(251209/1000000)⟩⟩, .regular ⟨.polynomial 30,[84, 102, 81, 29, 83, 104, 58],⟨areaIndex (5,6,8),true,(270117/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[83, 103, 2, 105, 82, 104, 59],⟨areaIndex (6,7,8),true,(54683/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 105, 74, 107, 77, 106, 56],⟨areaIndex (4,6,7),true,(55319/500000)⟩⟩,
   .regular ⟨.polynomial 33,[78, 105, 73, 108, 17, 106, 57],⟨areaIndex (4,7,8),true,(187227/1000000)⟩⟩, .regular ⟨.polynomial 34,[68, 29, 85, 105, 11, 20, 47],⟨areaIndex (1,3,6),true,(132369/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(132369/1000000)⟩, ⟨areaIndex (4,7,8),true,(187227/1000000)⟩, ⟨areaIndex (4,6,7),true,(55319/500000)⟩,
   ⟨areaIndex (6,7,8),true,(54683/500000)⟩, ⟨areaIndex (5,6,8),true,(270117/1000000)⟩, ⟨areaIndex (4,6,8),true,(251209/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(22877/200000)⟩, ⟨areaIndex (7,8,9),true,(123171/1000000)⟩, ⟨areaIndex (3,5,8),false,(13271/62500)⟩,
   ⟨areaIndex (3,4,8),false,(194181/1000000)⟩, ⟨areaIndex (4,5,9),true,(11689/100000)⟩, ⟨areaIndex (2,4,5),true,(141037/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[92, 21, 67, 30, 91, 101, 51],⟨areaIndex (1,5,6),true,(104809/1000000)⟩⟩, .regular ⟨.polynomial 36,[110, 7, 101, 13, 109, 87, 61],⟨areaIndex (3,6,7),true,(130767/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[109, 76, 15, 19, 108, 77, 50],⟨areaIndex (2,3,7),true,(26323/200000)⟩⟩, .regular ⟨.polynomial 38,[108, 77, 13, 20, 104, 83, 54],⟨areaIndex (2,5,7),true,(106751/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[109, 11, 14, 103, 105, 5, 55],⟨areaIndex (5,7,8),true,(197709/1000000)⟩⟩, .regular ⟨.polynomial 40,[123, 65, 117],⟨areaIndex (1,2,8),true,(421359/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[123, 30, 92],⟨areaIndex (0,1,8),true,(284047/1000000)⟩⟩, .regular ⟨.polynomial 42,[24, 63, 82],⟨areaIndex (0,7,8),false,(464051/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[117, 108, 6],⟨areaIndex (0,3,7),true,(316767/1000000)⟩⟩, .regular ⟨.polynomial 44,[32, 109, 11],⟨areaIndex (0,4,7),true,(185583/500000)⟩⟩,
   .regular ⟨.polynomial 45,[114, 61, 107],⟨areaIndex (4,8,9),true,(38683/200000)⟩⟩, .regular ⟨.polynomial 46,[113, 61, 108],⟨areaIndex (5,8,9),true,(2809/12500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(2809/12500)⟩, ⟨areaIndex (4,8,9),true,(38683/200000)⟩, ⟨areaIndex (0,4,7),true,(185583/500000)⟩,
   ⟨areaIndex (0,3,7),true,(316767/1000000)⟩, ⟨areaIndex (0,7,8),false,(464051/1000000)⟩, ⟨areaIndex (0,1,8),true,(284047/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(421359/1000000)⟩, ⟨areaIndex (5,7,8),true,(197709/1000000)⟩, ⟨areaIndex (2,5,7),true,(106751/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26323/200000)⟩, ⟨areaIndex (3,6,7),true,(130767/1000000)⟩, ⟨areaIndex (1,5,6),true,(104809/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[112, 36, 15],⟨areaIndex (0,7,8),true,(300413/1000000)⟩⟩, .regular ⟨.polynomial 48,[104, 100, 15],⟨areaIndex (1,4,7),true,(148319/500000)⟩⟩,
   .regular ⟨.polynomial 49,[57, 11, 94],⟨areaIndex (3,4,7),false,(307481/500000)⟩⟩, .regular ⟨.polynomial 50,[58, 30, 86],⟨areaIndex (2,4,8),false,(294869/500000)⟩⟩,
   .regular ⟨.polynomial 51,[58, 13, 12],⟨areaIndex (3,5,7),false,(43533/62500)⟩⟩, .regular ⟨.polynomial 52,[97, 92, 18],⟨areaIndex (2,4,8),true,(373227/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 93, 13],⟨areaIndex (2,5,8),true,(19873/50000)⟩⟩, .regular ⟨.polynomial 54,[96, 94, 22],⟨areaIndex (2,6,8),true,(147683/500000)⟩⟩,
   .regular ⟨.polynomial 55,[90, 89, 24],⟨areaIndex (3,5,6),true,(456117/1000000)⟩⟩, .support 56 ⟨areaIndex (0,8,9), areaIndex (0,2,8), areaIndex (2,8,9), (897/1000)⟩ [118, 77] ⟨areaIndex (2,8,9),true,(31401/250000)⟩,
   .support 57 ⟨areaIndex (0,2,8), areaIndex (0,8,9), areaIndex (0,2,9), (897/1000)⟩ [134, 70] ⟨areaIndex (0,2,9),true,(70857/500000)⟩, .support 58 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (897/1000)⟩ [129, 71] ⟨areaIndex (3,8,9),true,(70857/500000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(70857/500000)⟩, ⟨areaIndex (0,2,9),true,(70857/500000)⟩, ⟨areaIndex (2,8,9),true,(31401/250000)⟩,
   ⟨areaIndex (3,5,6),true,(456117/1000000)⟩, ⟨areaIndex (2,6,8),true,(147683/500000)⟩, ⟨areaIndex (2,5,8),true,(19873/50000)⟩,
   ⟨areaIndex (2,4,8),true,(373227/1000000)⟩, ⟨areaIndex (3,5,7),false,(43533/62500)⟩, ⟨areaIndex (2,4,8),false,(294869/500000)⟩,
   ⟨areaIndex (3,4,7),false,(307481/500000)⟩, ⟨areaIndex (1,4,7),true,(148319/500000)⟩, ⟨areaIndex (0,7,8),true,(300413/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 59 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (105741/100000)⟩ [130, 87] ⟨areaIndex (1,3,9),true,(105637/250000)⟩, .support 60 ⟨areaIndex (0,8,9), areaIndex (0,1,8), areaIndex (1,8,9), (105741/100000)⟩ [122, 85] ⟨areaIndex (1,8,9),true,(227011/500000)⟩,
   .support 61 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [6, 10] ⟨areaIndex (2,4,6),true,(125093/1000000)⟩, .regular ⟨.polynomial 62,[99],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[88, 114, 52, 145, 90, 63],⟨areaIndex (0,4,6),false,(93911/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[89, 115, 53, 146, 90, 62],⟨areaIndex (0,5,6),false,(98219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[90, 116, 54, 147, 21, 124, 98],⟨areaIndex (3,6,7),true,(74957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,9, true⟩,[91, 117, 55, 148, 137, 6, 7],⟨areaIndex (3,6,9),true,(89373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, true⟩,[92, 118, 56, 149, 129, 6],⟨areaIndex (6,8,9),true,(37283/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[92, 30, 24, 50, 138, 44, 105],⟨areaIndex (4,5,7),true,(3481/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[91, 113, 56, 60, 24, 114, 0],⟨areaIndex (4,6,7),true,(130147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[91, 15, 59, 61, 140, 46, 101],⟨areaIndex (4,5,6),true,(99411/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(99411/1000000)⟩, ⟨areaIndex (4,6,7),true,(130147/1000000)⟩, ⟨areaIndex (4,5,7),true,(3481/31250)⟩,
   ⟨areaIndex (6,8,9),true,(37283/125000)⟩, ⟨areaIndex (3,6,9),true,(89373/250000)⟩, ⟨areaIndex (3,6,7),true,(74957/500000)⟩,
   ⟨areaIndex (0,5,6),false,(98219/250000)⟩, ⟨areaIndex (0,4,6),false,(93911/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,6),true,(125093/1000000)⟩, ⟨areaIndex (1,8,9),true,(227011/500000)⟩, ⟨areaIndex (1,3,9),true,(105637/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,0,3, false⟩,[92, 111, 23, 53, 95, 143],⟨areaIndex (0,3,7),false,(250057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[93, 112, 24, 54, 147, 121, 108],⟨areaIndex (3,4,7),true,(200609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[94, 113, 25, 55, 144, 120, 14],⟨areaIndex (3,7,9),true,(180857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[95, 114, 26, 56, 143, 21],⟨areaIndex (4,7,8),true,(10033/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,5,8, true⟩,[96, 115, 27, 57, 142, 21],⟨areaIndex (5,7,8),true,(214199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[96, 112, 145, 148, 104, 103],⟨areaIndex (0,1,8),false,(2189/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[97, 113, 146, 149, 101, 100],⟨areaIndex (0,2,8),false,(14633/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[6, 12, 143, 152, 98, 28],⟨areaIndex (3,4,6),false,(157823/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[7, 13, 144, 153, 98, 27],⟨areaIndex (3,5,6),false,(170161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,4, true⟩,[97, 13, 66, 154, 155, 148],⟨areaIndex (0,4,6),true,(48867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[98, 14, 67, 155, 80, 147],⟨areaIndex (0,5,6),true,(196973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[99, 15, 68, 156, 154, 144],⟨areaIndex (0,6,8),true,(19999/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(19999/200000)⟩, ⟨areaIndex (0,5,6),true,(196973/1000000)⟩, ⟨areaIndex (0,4,6),true,(48867/250000)⟩,
   ⟨areaIndex (3,5,6),false,(170161/250000)⟩, ⟨areaIndex (3,4,6),false,(157823/250000)⟩, ⟨areaIndex (0,2,8),false,(14633/20000)⟩,
   ⟨areaIndex (0,1,8),false,(2189/6250)⟩, ⟨areaIndex (5,7,8),true,(214199/1000000)⟩, ⟨areaIndex (4,7,8),true,(10033/50000)⟩,
   ⟨areaIndex (3,7,9),true,(180857/1000000)⟩, ⟨areaIndex (3,4,7),true,(200609/500000)⟩, ⟨areaIndex (0,3,7),false,(250057/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[40, 51, 0, 148, 146, 145],⟨areaIndex (0,6,9),true,(159123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 6,2,8, true⟩,[97, 16, 0, 1, 6, 27],⟨areaIndex (2,6,8),false,(44847/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[97, 121, 140, 62, 168, 109, 108],⟨areaIndex (0,2,8),false,(728967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,6,8, true⟩,[96, 12, 136, 145, 137, 120, 18],⟨areaIndex (6,7,8),true,(1877/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[95, 14, 132, 49, 131, 31, 16],⟨areaIndex (5,6,7),true,(134227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[25, 123, 34, 68, 96, 64],⟨areaIndex (2,4,8),false,(291961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[0, 14, 129, 134, 168, 166],⟨areaIndex (0,2,7),true,(198791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[1, 15, 130, 135, 114, 165, 162],⟨areaIndex (0,3,7),false,(455597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[2, 16, 131, 136, 5, 160],⟨areaIndex (0,7,8),false,(218161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[3, 17, 132, 137, 100, 66],⟨areaIndex (3,4,7),false,(603069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[4, 18, 133, 138, 30, 130, 66],⟨areaIndex (3,5,7),false,(127419/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[9, 7, 134, 136, 177, 176, 52],⟨areaIndex (0,1,7),true,(132617/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(132617/1000000)⟩, ⟨areaIndex (3,5,7),false,(127419/200000)⟩, ⟨areaIndex (3,4,7),false,(603069/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(218161/500000)⟩, ⟨areaIndex (0,3,7),false,(455597/1000000)⟩, ⟨areaIndex (0,2,7),true,(198791/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(291961/500000)⟩, ⟨areaIndex (5,6,7),true,(134227/1000000)⟩, ⟨areaIndex (6,7,8),true,(1877/15625)⟩,
   ⟨areaIndex (0,2,8),false,(728967/1000000)⟩, ⟨areaIndex (2,6,8),false,(44847/100000)⟩, ⟨areaIndex (0,6,9),true,(159123/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,0,4, false⟩,[16, 65, 129, 131, 115, 31],⟨areaIndex (0,4,8),false,(635879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,3, false⟩,[17, 66, 130, 132, 156, 61],⟨areaIndex (1,3,8),true,(63779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,7, false⟩,[18, 67, 131, 133, 156, 48, 149],⟨areaIndex (1,7,8),true,(122999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,4, false⟩,[19, 68, 132, 134, 106, 36],⟨areaIndex (2,4,8),false,(573781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[19, 68, 133, 134, 118, 34],⟨areaIndex (0,5,8),false,(691357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[20, 69, 134, 135, 37, 144],⟨areaIndex (2,5,8),false,(646437/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[183, 18, 152],⟨areaIndex (0,1,8),true,(57199/200000)⟩⟩, .regular ⟨.polynomial 64,[176, 167, 36],⟨areaIndex (0,3,7),true,(167957/500000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 168, 33],⟨areaIndex (0,4,7),true,(83723/200000)⟩⟩, .regular ⟨.polynomial 66,[22, 169, 16],⟨areaIndex (0,5,7),true,(2121/5000)⟩⟩,
   .regular ⟨.polynomial 67,[150, 145, 30],⟨areaIndex (2,4,8),true,(19333/50000)⟩⟩, .regular ⟨.polynomial 68,[67, 146, 30],⟨areaIndex (2,5,8),true,(8279/20000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(8279/20000)⟩, ⟨areaIndex (2,4,8),true,(19333/50000)⟩, ⟨areaIndex (0,5,7),true,(2121/5000)⟩,
   ⟨areaIndex (0,4,7),true,(83723/200000)⟩, ⟨areaIndex (0,3,7),true,(167957/500000)⟩, ⟨areaIndex (0,1,8),true,(57199/200000)⟩,
   ⟨areaIndex (2,5,8),false,(646437/1000000)⟩, ⟨areaIndex (0,5,8),false,(691357/1000000)⟩, ⟨areaIndex (2,4,8),false,(573781/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(122999/1000000)⟩, ⟨areaIndex (1,3,8),true,(63779/500000)⟩, ⟨areaIndex (0,4,8),false,(635879/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[190, 169, 5, 49, 21],⟨areaIndex (0,1,9),true,(144137/1000000)⟩⟩, .regular ⟨.polynomial 8,[18, 25, 185, 173, 16],⟨areaIndex (0,2,6),true,(193481/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[184, 174, 183, 5, 18],⟨areaIndex (0,4,6),true,(6411/31250)⟩⟩, .regular ⟨.polynomial 70,[109, 175, 184, 5, 19],⟨areaIndex (0,5,6),true,(207879/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[185, 174, 182, 176, 20],⟨areaIndex (0,6,9),true,(20081/125000)⟩⟩, .regular ⟨.polynomial 10,[186, 174, 184, 0, 129],⟨areaIndex (0,6,8),true,(100981/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[178, 175, 0, 176, 21],⟨areaIndex (0,6,9),true,(84723/500000)⟩⟩, .regular ⟨.polynomial 17,[193, 154, 191, 159, 15],⟨areaIndex (0,2,7),true,(3161/15625)⟩⟩,
   .regular ⟨.polynomial 71,[185, 69, 183, 146, 19],⟨areaIndex (4,5,9),true,(32447/250000)⟩⟩, .regular ⟨.polynomial 25,[193, 152, 188, 10, 122],⟨areaIndex (0,4,8),true,(387233/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[194, 153, 189, 11, 21],⟨areaIndex (2,3,8),true,(158051/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 124, 190, 12, 195],⟨areaIndex (3,4,8),false,(185987/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(185987/1000000)⟩, ⟨areaIndex (2,3,8),true,(158051/1000000)⟩, ⟨areaIndex (0,4,8),true,(387233/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(32447/250000)⟩, ⟨areaIndex (0,2,7),true,(3161/15625)⟩, ⟨areaIndex (0,6,9),true,(84723/500000)⟩,
   ⟨areaIndex (0,6,8),true,(100981/1000000)⟩, ⟨areaIndex (0,6,9),true,(20081/125000)⟩, ⟨areaIndex (0,5,6),true,(207879/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(6411/31250)⟩, ⟨areaIndex (0,2,6),true,(193481/1000000)⟩, ⟨areaIndex (0,1,9),true,(144137/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 72,[19, 120, 191, 72, 181],⟨areaIndex (3,5,8),false,(40351/200000)⟩⟩, .regular ⟨.polynomial 30,[84, 192, 171, 119, 173, 194, 148],⟨areaIndex (5,6,8),true,(272773/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[173, 193, 23, 195, 172, 18, 149],⟨areaIndex (6,7,8),true,(124101/1000000)⟩⟩, .regular ⟨.polynomial 33,[167, 194, 162, 197, 16, 19, 146],⟨areaIndex (4,7,8),true,(2917/12500)⟩⟩,
   .regular ⟨.polynomial 73,[84, 195, 163, 122, 16, 20, 147],⟨areaIndex (5,7,8),true,(12343/50000)⟩⟩, .regular ⟨.polynomial 34,[158, 16, 175, 195, 27, 10, 137],⟨areaIndex (1,3,6),true,(139473/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[199, 27, 190, 28, 22, 176, 48],⟨areaIndex (3,6,7),true,(77863/500000)⟩⟩, .regular ⟨.polynomial 37,[198, 165, 67, 11, 197, 166, 139],⟨areaIndex (2,3,7),true,(71347/500000)⟩⟩,
   .regular ⟨.polynomial 38,[197, 166, 11, 12, 193, 172, 143],⟨areaIndex (2,5,7),true,(28249/250000)⟩⟩, .regular ⟨.polynomial 74,[211, 6, 87, 193, 26, 170, 42],⟨areaIndex (1,6,7),true,(4243/40000)⟩⟩,
   .regular ⟨.polynomial 75,[178, 41, 166, 171, 105, 3, 66],⟨areaIndex (4,6,7),true,(17057/125000)⟩⟩, .regular ⟨.polynomial 76,[189, 17, 27, 181, 35, 164, 158],⟨areaIndex (6,7,8),true,(64029/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(64029/500000)⟩, ⟨areaIndex (4,6,7),true,(17057/125000)⟩, ⟨areaIndex (1,6,7),true,(4243/40000)⟩,
   ⟨areaIndex (2,5,7),true,(28249/250000)⟩, ⟨areaIndex (2,3,7),true,(71347/500000)⟩, ⟨areaIndex (3,6,7),true,(77863/500000)⟩,
   ⟨areaIndex (1,3,6),true,(139473/1000000)⟩, ⟨areaIndex (5,7,8),true,(12343/50000)⟩, ⟨areaIndex (4,7,8),true,(2917/12500)⟩,
   ⟨areaIndex (6,7,8),true,(124101/1000000)⟩, ⟨areaIndex (5,6,8),true,(272773/1000000)⟩, ⟨areaIndex (3,5,8),false,(40351/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[214, 54, 208],⟨areaIndex (1,2,8),true,(10919/25000)⟩⟩, .regular ⟨.polynomial 77,[214, 206, 7],⟨areaIndex (0,1,3),true,(325473/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[161, 25, 204],⟨areaIndex (1,3,9),true,(21227/50000)⟩⟩, .regular ⟨.polynomial 41,[216, 21, 185],⟨areaIndex (0,1,8),true,(286981/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[58, 27, 197],⟨areaIndex (1,8,9),true,(487897/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 50, 176],⟨areaIndex (0,7,8),false,(433663/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[51, 199, 141],⟨areaIndex (0,2,9),false,(290767/1000000)⟩⟩, .regular ⟨.polynomial 43,[212, 203, 12],⟨areaIndex (0,3,7),true,(170863/500000)⟩⟩,
   .regular ⟨.polynomial 81,[213, 156, 25],⟨areaIndex (3,6,9),false,(524649/1000000)⟩⟩, .regular ⟨.polynomial 44,[30, 205, 10],⟨areaIndex (0,4,7),true,(27163/62500)⟩⟩,
   .regular ⟨.polynomial 45,[24, 157, 203],⟨areaIndex (4,8,9),true,(100569/500000)⟩⟩, .regular ⟨.polynomial 82,[31, 207, 54],⟨areaIndex (0,5,7),true,(217553/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(217553/500000)⟩, ⟨areaIndex (4,8,9),true,(100569/500000)⟩, ⟨areaIndex (0,4,7),true,(27163/62500)⟩,
   ⟨areaIndex (3,6,9),false,(524649/1000000)⟩, ⟨areaIndex (0,3,7),true,(170863/500000)⟩, ⟨areaIndex (0,2,9),false,(290767/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(433663/1000000)⟩, ⟨areaIndex (1,8,9),true,(487897/1000000)⟩, ⟨areaIndex (0,1,8),true,(286981/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(21227/50000)⟩, ⟨areaIndex (0,1,3),true,(325473/1000000)⟩, ⟨areaIndex (1,2,8),true,(10919/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[208, 30, 12],⟨areaIndex (0,7,8),true,(322039/1000000)⟩⟩, .regular ⟨.polynomial 48,[200, 15, 14],⟨areaIndex (1,4,7),true,(335531/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[190, 185, 22],⟨areaIndex (2,4,8),true,(2621/6250)⟩⟩, .regular ⟨.polynomial 53,[18, 186, 22],⟨areaIndex (2,5,8),true,(56607/125000)⟩⟩,
   .regular ⟨.polynomial 54,[189, 187, 16],⟨areaIndex (2,6,8),true,(157029/500000)⟩⟩, .regular ⟨.polynomial 83,[184, 89, 6],⟨areaIndex (3,4,9),true,(108963/250000)⟩⟩,
   .regular ⟨.polynomial 55,[184, 183, 28],⟨areaIndex (3,5,6),true,(458773/1000000)⟩⟩, .support 56 ⟨areaIndex (0,8,9), areaIndex (0,2,8), areaIndex (2,8,9), (897/1000)⟩ [212, 64] ⟨areaIndex (2,8,9),true,(26001/200000)⟩,
   .support 61 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [3, 52] ⟨areaIndex (2,4,6),true,(34477/250000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[75, 203, 39, 234, 179, 56],⟨areaIndex (0,4,6),false,(360531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[76, 204, 40, 235, 179, 53],⟨areaIndex (0,5,6),false,(93967/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[77, 205, 41, 236, 15, 213, 187],⟨areaIndex (3,6,7),true,(39761/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(39761/250000)⟩, ⟨areaIndex (0,5,6),false,(93967/250000)⟩, ⟨areaIndex (0,4,6),false,(360531/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(34477/250000)⟩, ⟨areaIndex (2,8,9),true,(26001/200000)⟩, ⟨areaIndex (3,5,6),true,(458773/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(108963/250000)⟩, ⟨areaIndex (2,6,8),true,(157029/500000)⟩, ⟨areaIndex (2,5,8),true,(56607/125000)⟩,
   ⟨areaIndex (2,4,8),true,(2621/6250)⟩, ⟨areaIndex (1,4,7),true,(335531/1000000)⟩, ⟨areaIndex (0,7,8),true,(322039/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,3,9, true⟩,[78, 206, 42, 237, 226, 21, 96],⟨areaIndex (3,6,9),true,(369907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, true⟩,[79, 207, 43, 238, 218, 20],⟨areaIndex (6,8,9),true,(324949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[181, 30, 18, 42, 227, 133, 194],⟨areaIndex (4,5,7),true,(112841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[180, 202, 47, 49, 17, 203, 0],⟨areaIndex (4,6,7),true,(17379/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[73, 11, 46, 50, 229, 135, 190],⟨areaIndex (4,5,6),true,(49827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[74, 200, 16, 45, 235, 209, 196],⟨areaIndex (3,4,7),true,(421453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[75, 201, 17, 46, 232, 208, 102],⟨areaIndex (3,7,9),true,(183193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[76, 202, 18, 47, 232, 138, 193],⟨areaIndex (4,5,7),true,(114221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[77, 203, 19, 48, 46, 17],⟨areaIndex (4,7,8),true,(29333/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,5,8, true⟩,[78, 204, 20, 49, 231, 17],⟨areaIndex (5,7,8),true,(50427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[74, 10, 230, 239, 32, 70],⟨areaIndex (0,1,6),true,(23377/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,4, true⟩,[75, 11, 231, 240, 241, 25],⟨areaIndex (0,4,6),true,(6513/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(6513/31250)⟩, ⟨areaIndex (0,1,6),true,(23377/250000)⟩, ⟨areaIndex (5,7,8),true,(50427/200000)⟩,
   ⟨areaIndex (4,7,8),true,(29333/125000)⟩, ⟨areaIndex (4,5,7),true,(114221/1000000)⟩, ⟨areaIndex (3,7,9),true,(183193/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(421453/1000000)⟩, ⟨areaIndex (4,5,6),true,(49827/500000)⟩, ⟨areaIndex (4,6,7),true,(17379/125000)⟩,
   ⟨areaIndex (4,5,7),true,(112841/1000000)⟩, ⟨areaIndex (6,8,9),true,(324949/1000000)⟩, ⟨areaIndex (3,6,9),true,(369907/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,0,5, true⟩,[76, 12, 232, 241, 166, 24],⟨areaIndex (0,5,6),true,(42021/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[77, 13, 233, 242, 191, 217, 213],⟨areaIndex (2,4,6),false,(158689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[78, 14, 234, 243, 189, 76],⟨areaIndex (3,4,6),false,(610129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[79, 15, 235, 244, 189, 76],⟨areaIndex (3,5,6),false,(649281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[188, 15, 57, 245, 243, 233],⟨areaIndex (0,6,8),true,(102021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,2,3, true⟩,[189, 16, 58, 246, 196, 219],⟨areaIndex (2,3,6),false,(67561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,4,9, false⟩,[190, 17, 59, 247, 189, 24],⟨areaIndex (4,6,9),false,(49281/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[37, 43, 2, 239, 237, 236],⟨areaIndex (0,6,9),true,(42677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 6,2,8, true⟩,[188, 18, 0, 3, 89, 24],⟨areaIndex (2,6,8),false,(107969/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[188, 212, 231, 79, 204, 203],⟨areaIndex (0,1,8),false,(349583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[189, 213, 232, 80, 260, 201, 200],⟨areaIndex (0,2,8),false,(364409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[186, 17, 223, 51, 222, 28, 18],⟨areaIndex (5,6,7),true,(134647/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(134647/1000000)⟩, ⟨areaIndex (0,2,8),false,(364409/500000)⟩, ⟨areaIndex (0,1,8),false,(349583/1000000)⟩,
   ⟨areaIndex (2,6,8),false,(107969/250000)⟩, ⟨areaIndex (0,6,9),true,(42677/250000)⟩, ⟨areaIndex (4,6,9),false,(49281/100000)⟩,
   ⟨areaIndex (2,3,6),false,(67561/125000)⟩, ⟨areaIndex (0,6,8),true,(102021/1000000)⟩, ⟨areaIndex (3,5,6),false,(649281/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(610129/1000000)⟩, ⟨areaIndex (2,4,6),false,(158689/500000)⟩, ⟨areaIndex (0,5,6),true,(42021/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[187, 215, 33, 61, 223, 29, 19],⟨areaIndex (5,6,8),true,(34619/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[81, 16, 220, 225, 204, 255, 252],⟨areaIndex (0,3,7),false,(449027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[82, 17, 221, 226, 3, 64],⟨areaIndex (0,7,8),false,(429797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[83, 18, 222, 227, 190, 63],⟨areaIndex (3,4,7),false,(597561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[84, 19, 223, 228, 120, 220, 63],⟨areaIndex (3,5,7),false,(63061/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[83, 19, 224, 56, 207, 254, 88],⟨areaIndex (0,4,7),false,(162043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[84, 20, 225, 57, 207, 85],⟨areaIndex (0,5,7),false,(129579/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[10, 55, 226, 228, 269, 20, 51],⟨areaIndex (0,1,7),true,(134881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,7, false⟩,[17, 157, 221, 223, 246, 42, 58],⟨areaIndex (1,7,8),true,(131961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[18, 158, 222, 224, 15, 19],⟨areaIndex (2,6,8),false,(13253/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,6,9, true⟩,[19, 159, 223, 225, 49, 15],⟨areaIndex (6,8,9),false,(219913/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[19, 10, 224, 225, 210, 260, 37],⟨areaIndex (0,4,8),false,(312789/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(312789/500000)⟩, ⟨areaIndex (6,8,9),false,(219913/500000)⟩, ⟨areaIndex (2,6,8),false,(13253/31250)⟩,
   ⟨areaIndex (1,7,8),true,(131961/1000000)⟩, ⟨areaIndex (0,1,7),true,(134881/1000000)⟩, ⟨areaIndex (0,5,7),false,(129579/200000)⟩,
   ⟨areaIndex (0,4,7),false,(162043/250000)⟩, ⟨areaIndex (3,5,7),false,(63061/100000)⟩, ⟨areaIndex (3,4,7),false,(597561/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(429797/1000000)⟩, ⟨areaIndex (0,3,7),false,(449027/1000000)⟩, ⟨areaIndex (5,6,8),true,(34619/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[20, 11, 225, 226, 210, 37],⟨areaIndex (0,5,8),false,(679931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[21, 12, 226, 227, 200, 168, 40],⟨areaIndex (2,4,8),false,(139777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[22, 13, 227, 228, 130, 237],⟨areaIndex (2,5,8),false,(633851/1000000)⟩⟩, .regular ⟨.polynomial 84,[28, 268, 69],⟨areaIndex (0,1,3),true,(325981/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 23, 246],⟨areaIndex (0,1,8),true,(288529/1000000)⟩⟩, .regular ⟨.polynomial 64,[270, 261, 41],⟨areaIndex (0,3,7),true,(86261/250000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 262, 38],⟨areaIndex (0,4,7),true,(6882/15625)⟩⟩, .regular ⟨.polynomial 66,[30, 263, 19],⟨areaIndex (0,5,7),true,(54719/125000)⟩⟩,
   .regular ⟨.polynomial 85,[72, 241, 44],⟨areaIndex (2,3,6),true,(197369/500000)⟩⟩, .regular ⟨.polynomial 67,[245, 240, 36],⟨areaIndex (2,4,8),true,(52583/125000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 246, 241],⟨areaIndex (4,7,8),false,(93277/250000)⟩⟩, .regular ⟨.polynomial 68,[74, 242, 37],⟨areaIndex (2,5,8),true,(458131/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(458131/1000000)⟩, ⟨areaIndex (4,7,8),false,(93277/250000)⟩, ⟨areaIndex (2,4,8),true,(52583/125000)⟩,
   ⟨areaIndex (2,3,6),true,(197369/500000)⟩, ⟨areaIndex (0,5,7),true,(54719/125000)⟩, ⟨areaIndex (0,4,7),true,(6882/15625)⟩,
   ⟨areaIndex (0,3,7),true,(86261/250000)⟩, ⟨areaIndex (0,1,8),true,(288529/1000000)⟩, ⟨areaIndex (0,1,3),true,(325981/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(633851/1000000)⟩, ⟨areaIndex (2,4,8),false,(139777/250000)⟩, ⟨areaIndex (0,5,8),false,(679931/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 86,[238, 237, 23],⟨areaIndex (3,5,6),true,(57869/125000)⟩⟩, .regular ⟨.polynomial 4,[287, 266, 8, 146, 26],⟨areaIndex (0,1,9),true,(144659/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[10, 270, 18, 279, 24],⟨areaIndex (0,1,6),true,(95451/1000000)⟩⟩, .regular ⟨.polynomial 8,[91, 34, 283, 271, 24],⟨areaIndex (0,2,6),true,(198189/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[282, 272, 281, 9, 26],⟨areaIndex (0,4,6),true,(8507/40000)⟩⟩, .regular ⟨.polynomial 70,[207, 273, 282, 9, 27],⟨areaIndex (0,5,6),true,(6679/31250)⟩⟩,
   .regular ⟨.polynomial 10,[283, 271, 281, 34, 226],⟨areaIndex (0,6,8),true,(10217/100000)⟩⟩, .regular ⟨.polynomial 13,[275, 272, 0, 273, 28],⟨areaIndex (0,6,9),true,(43069/250000)⟩⟩,
   .regular ⟨.polynomial 17,[290, 251, 288, 256, 18],⟨areaIndex (0,2,7),true,(103807/500000)⟩⟩, .regular ⟨.polynomial 88,[261, 246, 12, 248, 42],⟨areaIndex (2,3,8),true,(2593/15625)⟩⟩,
   .regular ⟨.polynomial 89,[292, 244, 283, 12, 22],⟨areaIndex (2,4,5),true,(144919/1000000)⟩⟩, .regular ⟨.polynomial 71,[284, 72, 282, 245, 23],⟨areaIndex (4,5,9),true,(133073/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(133073/1000000)⟩, ⟨areaIndex (2,4,5),true,(144919/1000000)⟩, ⟨areaIndex (2,3,8),true,(2593/15625)⟩,
   ⟨areaIndex (0,2,7),true,(103807/500000)⟩, ⟨areaIndex (0,6,9),true,(43069/250000)⟩, ⟨areaIndex (0,6,8),true,(10217/100000)⟩,
   ⟨areaIndex (0,5,6),true,(6679/31250)⟩, ⟨areaIndex (0,4,6),true,(8507/40000)⟩, ⟨areaIndex (0,2,6),true,(198189/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(95451/1000000)⟩, ⟨areaIndex (0,1,9),true,(144659/1000000)⟩, ⟨areaIndex (3,5,6),true,(57869/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[24, 221, 287, 14, 292],⟨areaIndex (3,4,8),false,(88789/500000)⟩⟩, .regular ⟨.polynomial 26,[293, 251, 288, 13, 222],⟨areaIndex (0,5,8),true,(103211/250000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 223, 289, 14, 294],⟨areaIndex (3,5,8),false,(48221/250000)⟩⟩, .regular ⟨.polynomial 90,[269, 159, 82, 252, 28],⟨areaIndex (1,3,8),true,(133129/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[90, 291, 31, 293, 270, 22, 247],⟨areaIndex (6,7,8),true,(131109/1000000)⟩⟩, .regular ⟨.polynomial 33,[265, 292, 260, 295, 19, 23, 244],⟨areaIndex (4,7,8),true,(251809/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[93, 293, 261, 220, 18, 24, 245],⟨areaIndex (5,7,8),true,(67639/250000)⟩⟩, .regular ⟨.polynomial 34,[256, 17, 273, 293, 3, 11, 235],⟨areaIndex (1,3,6),true,(141391/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[297, 35, 288, 4, 26, 274, 46],⟨areaIndex (3,6,7),true,(81157/500000)⟩⟩, .regular ⟨.polynomial 91,[298, 88, 13, 5, 295, 275, 47],⟨areaIndex (3,6,9),true,(95007/250000)⟩⟩,
   .regular ⟨.polynomial 37,[297, 264, 166, 13, 296, 265, 238],⟨areaIndex (2,3,7),true,(143749/1000000)⟩⟩, .regular ⟨.polynomial 38,[296, 265, 11, 14, 292, 271, 242],⟨areaIndex (2,5,7),true,(57277/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(57277/500000)⟩, ⟨areaIndex (2,3,7),true,(143749/1000000)⟩, ⟨areaIndex (3,6,9),true,(95007/250000)⟩,
   ⟨areaIndex (3,6,7),true,(81157/500000)⟩, ⟨areaIndex (1,3,6),true,(141391/1000000)⟩, ⟨areaIndex (5,7,8),true,(67639/250000)⟩,
   ⟨areaIndex (4,7,8),true,(251809/1000000)⟩, ⟨areaIndex (6,7,8),true,(131109/1000000)⟩, ⟨areaIndex (1,3,8),true,(133129/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(48221/250000)⟩, ⟨areaIndex (0,5,8),true,(103211/250000)⟩, ⟨areaIndex (3,4,8),false,(88789/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 92,[306, 262, 26, 226, 304, 264, 164],⟨areaIndex (0,4,8),true,(403559/1000000)⟩⟩, .regular ⟨.polynomial 93,[232, 43, 90, 26, 290, 273, 305],⟨areaIndex (4,7,9),false,(302231/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[25, 274, 273, 68, 29, 66, 166],⟨areaIndex (4,6,7),true,(140393/1000000)⟩⟩, .regular ⟨.polynomial 95,[26, 29, 274, 266, 30, 261, 167],⟨areaIndex (4,6,8),true,(132363/500000)⟩⟩,
   .regular ⟨.polynomial 74,[314, 11, 99, 296, 35, 273, 53],⟨areaIndex (1,6,7),true,(109279/1000000)⟩⟩, .regular ⟨.polynomial 96,[281, 262, 269, 271, 18, 70, 169],⟨areaIndex (4,7,9),true,(21993/200000)⟩⟩,
   .regular ⟨.polynomial 40,[316, 56, 310],⟨areaIndex (1,2,8),true,(437417/1000000)⟩⟩, .regular ⟨.polynomial 77,[28, 308, 11],⟨areaIndex (0,1,3),true,(164921/500000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 25, 286],⟨areaIndex (0,1,8),true,(290621/1000000)⟩⟩, .regular ⟨.polynomial 79,[59, 31, 298],⟨areaIndex (1,8,9),true,(122269/250000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 59, 277],⟨areaIndex (0,7,8),false,(107051/250000)⟩⟩, .regular ⟨.polynomial 97,[310, 10, 274],⟨areaIndex (0,3,4),true,(589559/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(589559/1000000)⟩, ⟨areaIndex (0,7,8),false,(107051/250000)⟩, ⟨areaIndex (1,8,9),true,(122269/250000)⟩,
   ⟨areaIndex (0,1,8),true,(290621/1000000)⟩, ⟨areaIndex (0,1,3),true,(164921/500000)⟩, ⟨areaIndex (1,2,8),true,(437417/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(21993/200000)⟩, ⟨areaIndex (1,6,7),true,(109279/1000000)⟩, ⟨areaIndex (4,6,8),true,(132363/500000)⟩,
   ⟨areaIndex (4,6,7),true,(140393/1000000)⟩, ⟨areaIndex (4,7,9),false,(302231/1000000)⟩, ⟨areaIndex (0,4,8),true,(403559/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 98,[311, 22, 274],⟨areaIndex (0,3,5),true,(149711/250000)⟩⟩, .regular ⟨.polynomial 43,[314, 305, 16],⟨areaIndex (0,3,7),true,(174157/500000)⟩⟩,
   .regular ⟨.polynomial 81,[315, 258, 30],⟨areaIndex (3,6,9),false,(521819/1000000)⟩⟩, .regular ⟨.polynomial 44,[34, 307, 12],⟨areaIndex (0,4,7),true,(111517/250000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 259, 305],⟨areaIndex (4,8,9),true,(27183/125000)⟩⟩, .regular ⟨.polynomial 82,[35, 309, 65],⟨areaIndex (0,5,7),true,(3531/8000)⟩⟩,
   .regular ⟨.polynomial 47,[310, 35, 25],⟨areaIndex (0,7,8),true,(326279/1000000)⟩⟩, .regular ⟨.polynomial 48,[302, 14, 16],⟨areaIndex (1,4,7),true,(21417/62500)⟩⟩,
   .regular ⟨.polynomial 99,[303, 298, 16],⟨areaIndex (1,4,8),true,(225363/500000)⟩⟩, .regular ⟨.polynomial 100,[22, 290, 24],⟨areaIndex (2,3,6),true,(399063/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[294, 289, 28],⟨areaIndex (2,4,8),true,(437809/1000000)⟩⟩, .regular ⟨.polynomial 101,[295, 289, 17],⟨areaIndex (2,4,9),true,(59193/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(59193/200000)⟩, ⟨areaIndex (2,4,8),true,(437809/1000000)⟩, ⟨areaIndex (2,3,6),true,(399063/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(225363/500000)⟩, ⟨areaIndex (1,4,7),true,(21417/62500)⟩, ⟨areaIndex (0,7,8),true,(326279/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(3531/8000)⟩, ⟨areaIndex (4,8,9),true,(27183/125000)⟩, ⟨areaIndex (0,4,7),true,(111517/250000)⟩,
   ⟨areaIndex (3,6,9),false,(521819/1000000)⟩, ⟨areaIndex (0,3,7),true,(174157/500000)⟩, ⟨areaIndex (0,3,5),true,(149711/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[24, 291, 29],⟨areaIndex (2,5,8),true,(47811/100000)⟩⟩, .regular ⟨.polynomial 102,[25, 291, 282],⟨areaIndex (2,5,9),true,(150277/500000)⟩⟩,
   .regular ⟨.polynomial 54,[295, 293, 33],⟨areaIndex (2,6,8),true,(317109/1000000)⟩⟩, .regular ⟨.polynomial 103,[290, 287, 33],⟨areaIndex (3,4,7),true,(437809/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[291, 196, 11],⟨areaIndex (3,4,9),true,(226089/500000)⟩⟩, .support 61 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 63] ⟨areaIndex (2,4,6),true,(35949/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[80, 308, 47, 51, 284, 66],⟨areaIndex (0,4,6),false,(11069/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[81, 309, 48, 52, 284, 66],⟨areaIndex (0,5,6),false,(11521/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[283, 33, 18, 47, 283],⟨areaIndex (2,3,7),false,(135707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[284, 34, 19, 48, 330, 46, 297],⟨areaIndex (4,5,7),true,(57429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[283, 305, 52, 54, 18, 306, 0],⟨areaIndex (4,6,7),true,(141047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[84, 8, 52, 55, 332, 48, 293],⟨areaIndex (4,5,6),true,(50139/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(50139/500000)⟩, ⟨areaIndex (4,6,7),true,(141047/1000000)⟩, ⟨areaIndex (4,5,7),true,(57429/500000)⟩,
   ⟨areaIndex (2,3,7),false,(135707/500000)⟩, ⟨areaIndex (0,5,6),false,(11521/31250)⟩, ⟨areaIndex (0,4,6),false,(11069/31250)⟩,
   ⟨areaIndex (2,4,6),true,(35949/250000)⟩, ⟨areaIndex (3,4,9),true,(226089/500000)⟩, ⟨areaIndex (3,4,7),true,(437809/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(317109/1000000)⟩, ⟨areaIndex (2,5,9),true,(150277/500000)⟩, ⟨areaIndex (2,5,8),true,(47811/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[85, 303, 17, 51, 333, 49, 294],⟨areaIndex (4,5,7),true,(116243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[83, 40, 329, 338, 29, 77],⟨areaIndex (0,1,6),true,(77/800)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,4, true⟩,[84, 41, 330, 339, 26, 22],⟨areaIndex (0,4,6),true,(214493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,5, true⟩,[85, 42, 331, 340, 26, 21],⟨areaIndex (0,5,6),true,(53861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[86, 43, 332, 341, 287, 84],⟨areaIndex (3,4,6),false,(605873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[87, 44, 333, 342, 287, 84],⟨areaIndex (3,5,6),false,(3223/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,4,9, false⟩,[88, 45, 334, 343, 285, 13, 40],⟨areaIndex (4,6,9),false,(242239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[287, 45, 59, 344, 342, 332],⟨areaIndex (0,6,8),true,(20471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,2,9, false⟩,[85, 92, 336, 4, 213, 18, 310],⟨areaIndex (2,6,9),true,(33229/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[34, 52, 1, 337, 60, 349],⟨areaIndex (0,2,6),true,(200353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[35, 53, 2, 338, 336, 335],⟨areaIndex (0,6,9),true,(172957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[286, 310, 26, 55, 302, 301],⟨areaIndex (0,1,8),false,(348667/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(348667/1000000)⟩, ⟨areaIndex (0,6,9),true,(172957/1000000)⟩, ⟨areaIndex (0,2,6),true,(200353/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(33229/250000)⟩, ⟨areaIndex (0,6,8),true,(20471/200000)⟩, ⟨areaIndex (4,6,9),false,(242239/500000)⟩,
   ⟨areaIndex (3,5,6),false,(3223/5000)⟩, ⟨areaIndex (3,4,6),false,(605873/1000000)⟩, ⟨areaIndex (0,5,6),true,(53861/250000)⟩,
   ⟨areaIndex (0,4,6),true,(214493/1000000)⟩, ⟨areaIndex (0,1,6),true,(77/800)⟩, ⟨areaIndex (4,5,7),true,(116243/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[287, 311, 27, 56, 358, 299, 298],⟨areaIndex (0,2,8),false,(728697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[284, 312, 26, 63, 320, 72, 13],⟨areaIndex (5,6,8),true,(57471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[84, 56, 317, 322, 301, 38, 349],⟨areaIndex (0,3,7),false,(219287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[85, 57, 318, 323, 2, 50],⟨areaIndex (0,7,8),false,(419153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[86, 58, 319, 324, 287, 63],⟨areaIndex (3,4,7),false,(58981/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[87, 59, 320, 325, 217, 317, 62],⟨areaIndex (3,5,7),false,(621881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[87, 59, 321, 54, 304, 351, 90],⟨areaIndex (0,4,7),false,(321359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[93, 62, 322, 324, 365, 17, 46],⟨areaIndex (0,1,7),true,(17131/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,7, false⟩,[15, 52, 317, 319, 342, 36, 51],⟨areaIndex (1,7,8),true,(66911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[16, 53, 318, 320, 333, 35],⟨areaIndex (2,3,8),true,(83891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,7, false⟩,[17, 54, 319, 321, 25, 330, 327],⟨areaIndex (2,7,8),false,(159541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[18, 55, 320, 322, 333, 35, 14],⟨areaIndex (2,8,9),true,(130281/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(130281/1000000)⟩, ⟨areaIndex (2,7,8),false,(159541/1000000)⟩, ⟨areaIndex (2,3,8),true,(83891/500000)⟩,
   ⟨areaIndex (1,7,8),true,(66911/500000)⟩, ⟨areaIndex (0,1,7),true,(17131/125000)⟩, ⟨areaIndex (0,4,7),false,(321359/500000)⟩,
   ⟨areaIndex (3,5,7),false,(621881/1000000)⟩, ⟨areaIndex (3,4,7),false,(58981/100000)⟩, ⟨areaIndex (0,7,8),false,(419153/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(219287/500000)⟩, ⟨areaIndex (5,6,8),true,(57471/200000)⟩, ⟨areaIndex (0,2,8),false,(728697/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,6,9, true⟩,[19, 56, 321, 323, 45, 17],⟨areaIndex (6,8,9),false,(43599/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[19, 11, 322, 323, 308, 358, 30],⟨areaIndex (0,4,8),false,(9738/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[20, 12, 323, 324, 308, 30],⟨areaIndex (0,5,8),false,(677459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[21, 13, 324, 325, 298, 76, 33],⟨areaIndex (2,4,8),false,(277831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[22, 14, 325, 326, 228, 335],⟨areaIndex (2,5,8),false,(631867/1000000)⟩⟩, .regular ⟨.polynomial 84,[27, 366, 69],⟨areaIndex (0,1,3),true,(330641/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[28, 22, 344],⟨areaIndex (0,1,8),true,(58321/200000)⟩⟩, .regular ⟨.polynomial 104,[21, 28, 37],⟨areaIndex (0,2,4),true,(279321/500000)⟩⟩,
   .regular ⟨.polynomial 65,[29, 360, 33],⟨areaIndex (0,4,7),true,(22427/50000)⟩⟩, .regular ⟨.polynomial 105,[361, 25, 76],⟨areaIndex (0,7,8),true,(5101/15625)⟩⟩,
   .regular ⟨.polynomial 3,[12, 47, 333],⟨areaIndex (2,3,4),true,(698591/1000000)⟩⟩, .regular ⟨.polynomial 86,[333, 332, 21],⟨areaIndex (3,5,6),true,(94671/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(94671/200000)⟩, ⟨areaIndex (2,3,4),true,(698591/1000000)⟩, ⟨areaIndex (0,7,8),true,(5101/15625)⟩,
   ⟨areaIndex (0,4,7),true,(22427/50000)⟩, ⟨areaIndex (0,2,4),true,(279321/500000)⟩, ⟨areaIndex (0,1,8),true,(58321/200000)⟩,
   ⟨areaIndex (0,1,3),true,(330641/1000000)⟩, ⟨areaIndex (2,5,8),false,(631867/1000000)⟩, ⟨areaIndex (2,4,8),false,(277831/500000)⟩,
   ⟨areaIndex (0,5,8),false,(677459/1000000)⟩, ⟨areaIndex (0,4,8),false,(9738/15625)⟩, ⟨areaIndex (6,8,9),false,(43599/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[382, 361, 5, 241, 23],⟨areaIndex (0,1,9),true,(145281/1000000)⟩⟩, .regular ⟨.polynomial 87,[7, 365, 17, 374, 22],⟨areaIndex (0,1,6),true,(99173/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 30, 378, 366, 22],⟨areaIndex (0,2,6),true,(5117/25000)⟩⟩, .regular ⟨.polynomial 69,[63, 367, 376, 6, 24],⟨areaIndex (0,4,6),true,(220129/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[377, 365, 375, 29, 320],⟨areaIndex (0,6,8),true,(25609/250000)⟩⟩, .regular ⟨.polynomial 13,[369, 366, 0, 367, 25],⟨areaIndex (0,6,9),true,(17671/100000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 345, 382, 350, 14],⟨areaIndex (0,2,7),true,(52413/250000)⟩⟩, .regular ⟨.polynomial 106,[8, 346, 21, 351, 15],⟨areaIndex (2,3,7),true,(145003/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[12, 338, 377, 57, 18],⟨areaIndex (2,4,5),true,(37173/250000)⟩⟩, .regular ⟨.polynomial 71,[378, 64, 376, 339, 19],⟨areaIndex (4,5,9),true,(13601/100000)⟩⟩,
   .regular ⟨.polynomial 25,[386, 345, 381, 59, 20],⟨areaIndex (2,3,8),true,(16889/100000)⟩⟩, .regular ⟨.polynomial 25,[21, 316, 382, 60, 387],⟨areaIndex (3,4,8),false,(174403/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(174403/1000000)⟩, ⟨areaIndex (2,3,8),true,(16889/100000)⟩, ⟨areaIndex (4,5,9),true,(13601/100000)⟩,
   ⟨areaIndex (2,4,5),true,(37173/250000)⟩, ⟨areaIndex (2,3,7),true,(145003/1000000)⟩, ⟨areaIndex (0,2,7),true,(52413/250000)⟩,
   ⟨areaIndex (0,6,9),true,(17671/100000)⟩, ⟨areaIndex (0,6,8),true,(25609/250000)⟩, ⟨areaIndex (0,4,6),true,(220129/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(5117/25000)⟩, ⟨areaIndex (0,1,6),true,(99173/1000000)⟩, ⟨areaIndex (0,1,9),true,(145281/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[388, 346, 383, 59, 317],⟨areaIndex (0,5,8),true,(420003/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 318, 384, 60, 389],⟨areaIndex (3,5,8),false,(94641/500000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 26, 375, 353, 37],⟨areaIndex (7,8,9),true,(146939/1000000)⟩⟩, .regular ⟨.polynomial 90,[365, 255, 77, 348, 26],⟨areaIndex (1,3,8),true,(16819/125000)⟩⟩,
   .regular ⟨.polynomial 31,[83, 387, 31, 389, 366, 74, 343],⟨areaIndex (6,7,8),true,(132983/1000000)⟩⟩, .regular ⟨.polynomial 33,[361, 388, 356, 77, 66, 75, 340],⟨areaIndex (4,7,8),true,(65261/250000)⟩⟩,
   .regular ⟨.polynomial 73,[90, 389, 357, 77, 65, 76, 341],⟨areaIndex (5,7,8),true,(140739/500000)⟩⟩, .regular ⟨.polynomial 34,[352, 18, 369, 389, 3, 13, 331],⟨areaIndex (1,3,6),true,(35663/250000)⟩⟩,
   .regular ⟨.polynomial 36,[393, 35, 384, 4, 78, 370, 44],⟨areaIndex (3,6,7),true,(164489/1000000)⟩⟩, .regular ⟨.polynomial 91,[394, 83, 15, 5, 391, 371, 45],⟨areaIndex (3,6,9),true,(76751/200000)⟩⟩,
   .regular ⟨.polynomial 38,[391, 360, 12, 15, 387, 366, 337],⟨areaIndex (2,5,7),true,(57781/500000)⟩⟩, .regular ⟨.polynomial 92,[27, 357, 72, 82, 399, 359, 259],⟨areaIndex (0,4,8),true,(208751/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(208751/500000)⟩, ⟨areaIndex (2,5,7),true,(57781/500000)⟩, ⟨areaIndex (3,6,9),true,(76751/200000)⟩,
   ⟨areaIndex (3,6,7),true,(164489/1000000)⟩, ⟨areaIndex (1,3,6),true,(35663/250000)⟩, ⟨areaIndex (5,7,8),true,(140739/500000)⟩,
   ⟨areaIndex (4,7,8),true,(65261/250000)⟩, ⟨areaIndex (6,7,8),true,(132983/1000000)⟩, ⟨areaIndex (1,3,8),true,(16819/125000)⟩,
   ⟨areaIndex (7,8,9),true,(146939/1000000)⟩, ⟨areaIndex (3,5,8),false,(94641/500000)⟩, ⟨areaIndex (0,5,8),true,(420003/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 94,[24, 368, 367, 68, 74, 59, 260],⟨areaIndex (4,6,7),true,(144571/1000000)⟩⟩, .regular ⟨.polynomial 95,[25, 74, 368, 360, 75, 355, 261],⟨areaIndex (4,6,8),true,(139471/500000)⟩⟩,
   .regular ⟨.polynomial 107,[26, 74, 369, 69, 76, 16, 262],⟨areaIndex (4,6,9),true,(260667/1000000)⟩⟩, .regular ⟨.polynomial 74,[409, 10, 92, 391, 32, 368, 50],⟨areaIndex (1,6,7),true,(110013/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[19, 13, 358, 366, 77, 357, 35],⟨areaIndex (4,7,9),true,(112703/1000000)⟩⟩, .regular ⟨.polynomial 40,[411, 53, 405],⟨areaIndex (1,2,8),true,(438333/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[28, 403, 10],⟨areaIndex (0,1,3),true,(13393/40000)⟩⟩, .regular ⟨.polynomial 41,[29, 26, 381],⟨areaIndex (0,1,8),true,(294609/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[56, 31, 393],⟨areaIndex (1,8,9),true,(245307/500000)⟩⟩, .regular ⟨.polynomial 109,[356, 30, 406],⟨areaIndex (2,3,6),false,(264831/500000)⟩⟩,
   .regular ⟨.polynomial 110,[31, 30, 76],⟨areaIndex (0,2,4),true,(113721/200000)⟩⟩, .regular ⟨.polynomial 97,[406, 11, 370],⟨areaIndex (0,3,4),true,(301751/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(301751/500000)⟩, ⟨areaIndex (0,2,4),true,(113721/200000)⟩, ⟨areaIndex (2,3,6),false,(264831/500000)⟩,
   ⟨areaIndex (1,8,9),true,(245307/500000)⟩, ⟨areaIndex (0,1,8),true,(294609/1000000)⟩, ⟨areaIndex (0,1,3),true,(13393/40000)⟩,
   ⟨areaIndex (1,2,8),true,(438333/1000000)⟩, ⟨areaIndex (4,7,9),true,(112703/1000000)⟩, ⟨areaIndex (1,6,7),true,(110013/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(260667/1000000)⟩, ⟨areaIndex (4,6,8),true,(139471/500000)⟩, ⟨areaIndex (4,6,7),true,(144571/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 98,[407, 23, 370],⟨areaIndex (0,3,5),true,(606003/1000000)⟩⟩, .regular ⟨.polynomial 43,[410, 401, 16],⟨areaIndex (0,3,7),true,(350489/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 402, 13],⟨areaIndex (0,4,7),true,(4577/10000)⟩⟩, .regular ⟨.polynomial 45,[15, 354, 400],⟨areaIndex (4,8,9),true,(231407/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[404, 35, 23],⟨areaIndex (0,7,8),true,(328419/1000000)⟩⟩, .regular ⟨.polynomial 48,[396, 13, 16],⟨areaIndex (1,4,7),true,(5431/15625)⟩⟩,
   .regular ⟨.polynomial 99,[397, 392, 16],⟨areaIndex (1,4,8),true,(232471/500000)⟩⟩, .regular ⟨.polynomial 50,[32, 92, 378],⟨areaIndex (2,3,4),true,(699699/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[36, 385, 23],⟨areaIndex (2,3,6),true,(100623/250000)⟩⟩, .regular ⟨.polynomial 52,[389, 384, 27],⟨areaIndex (2,4,8),true,(111761/250000)⟩⟩,
   .regular ⟨.polynomial 101,[390, 384, 17],⟨areaIndex (2,4,9),true,(298703/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 386, 28],⟨areaIndex (2,5,8),true,(12251/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12251/25000)⟩, ⟨areaIndex (2,4,9),true,(298703/1000000)⟩, ⟨areaIndex (2,4,8),true,(111761/250000)⟩,
   ⟨areaIndex (2,3,6),true,(100623/250000)⟩, ⟨areaIndex (2,3,4),true,(699699/1000000)⟩, ⟨areaIndex (1,4,8),true,(232471/500000)⟩,
   ⟨areaIndex (1,4,7),true,(5431/15625)⟩, ⟨areaIndex (0,7,8),true,(328419/1000000)⟩, ⟨areaIndex (4,8,9),true,(231407/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4577/10000)⟩, ⟨areaIndex (0,3,7),true,(350489/1000000)⟩, ⟨areaIndex (0,3,5),true,(606003/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 54,[389, 387, 31],⟨areaIndex (2,6,8),true,(318983/1000000)⟩⟩, .regular ⟨.polynomial 111,[384, 382, 23],⟨areaIndex (3,4,6),true,(232471/500000)⟩⟩,
   .regular ⟨.polynomial 103,[385, 382, 32],⟨areaIndex (3,4,7),true,(111761/250000)⟩⟩, .regular ⟨.polynomial 83,[386, 291, 11],⟨areaIndex (3,4,9),true,(466121/1000000)⟩⟩,
   .support 61 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [3, 60] ⟨areaIndex (2,4,6),true,(145721/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[77, 403, 48, 51, 435, 76],⟨areaIndex (0,2,6),false,(292923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[78, 404, 49, 52, 380, 64],⟨areaIndex (0,4,6),false,(35219/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[79, 405, 50, 53, 380, 64],⟨areaIndex (0,5,6),false,(366427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[79, 7, 51, 53, 425, 47, 386],⟨areaIndex (4,5,6),true,(25207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[80, 396, 16, 50, 426, 48, 387],⟨areaIndex (4,5,7),true,(1181/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[79, 37, 422, 431, 27, 74],⟨areaIndex (0,1,6),true,(100061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,4, true⟩,[80, 38, 423, 432, 23, 20],⟨areaIndex (0,4,6),true,(56257/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(56257/250000)⟩, ⟨areaIndex (0,1,6),true,(100061/1000000)⟩, ⟨areaIndex (4,5,7),true,(1181/10000)⟩,
   ⟨areaIndex (4,5,6),true,(25207/250000)⟩, ⟨areaIndex (0,5,6),false,(366427/1000000)⟩, ⟨areaIndex (0,4,6),false,(35219/100000)⟩,
   ⟨areaIndex (0,2,6),false,(292923/1000000)⟩, ⟨areaIndex (2,4,6),true,(145721/1000000)⟩, ⟨areaIndex (3,4,9),true,(466121/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(111761/250000)⟩, ⟨areaIndex (3,4,6),true,(232471/500000)⟩, ⟨areaIndex (2,6,8),true,(318983/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[81, 39, 424, 433, 382, 16, 404],⟨areaIndex (2,4,6),false,(297133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[82, 40, 425, 434, 84, 50, 74],⟨areaIndex (2,6,8),false,(417673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[83, 41, 426, 435, 381, 81],⟨areaIndex (3,4,6),false,(599053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[84, 42, 427, 436, 381, 81],⟨areaIndex (3,5,6),false,(637199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[380, 42, 58, 437, 435, 425],⟨areaIndex (0,6,8),true,(102879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,2,9, false⟩,[82, 40, 429, 5, 306, 18, 403],⟨areaIndex (2,6,9),true,(66861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[86, 49, 1, 430, 59, 442],⟨areaIndex (0,2,6),true,(205439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[87, 50, 2, 431, 429, 428],⟨areaIndex (0,6,9),true,(22101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[379, 403, 25, 52, 395, 394],⟨areaIndex (0,1,8),false,(348433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[380, 404, 26, 53, 451, 392, 391],⟨areaIndex (0,2,8),false,(364333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[377, 405, 24, 59, 413, 70, 13],⟨areaIndex (5,6,8),true,(297099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[79, 53, 410, 415, 36, 447],⟨areaIndex (0,2,7),true,(211319/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(211319/1000000)⟩, ⟨areaIndex (5,6,8),true,(297099/1000000)⟩, ⟨areaIndex (0,2,8),false,(364333/500000)⟩,
   ⟨areaIndex (0,1,8),false,(348433/1000000)⟩, ⟨areaIndex (0,6,9),true,(22101/125000)⟩, ⟨areaIndex (0,2,6),true,(205439/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(66861/500000)⟩, ⟨areaIndex (0,6,8),true,(102879/1000000)⟩, ⟨areaIndex (3,5,6),false,(637199/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(599053/1000000)⟩, ⟨areaIndex (2,6,8),false,(417673/1000000)⟩, ⟨areaIndex (2,4,6),false,(297133/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[80, 54, 411, 416, 395, 36, 443],⟨areaIndex (0,3,7),false,(433829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[81, 55, 412, 417, 3, 49],⟨areaIndex (0,7,8),false,(414879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[82, 56, 413, 418, 30, 63],⟨areaIndex (2,3,7),true,(145373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[83, 57, 414, 419, 382, 63],⟨areaIndex (3,4,7),false,(58773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[84, 58, 415, 420, 312, 412, 62],⟨areaIndex (3,5,7),false,(61951/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[84, 58, 416, 54, 399, 446, 87],⟨areaIndex (0,4,7),false,(641479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[16, 61, 417, 419, 460, 19, 46],⟨areaIndex (0,1,7),true,(69731/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,7, false⟩,[16, 53, 412, 414, 437, 37, 51],⟨areaIndex (1,7,8),true,(33791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[17, 54, 413, 415, 36, 35],⟨areaIndex (2,3,8),true,(171109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[18, 55, 414, 416, 47, 20],⟨areaIndex (2,6,8),false,(51417/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[19, 56, 415, 417, 428, 35, 16],⟨areaIndex (2,8,9),true,(16407/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,7, true⟩,[20, 57, 416, 418, 32, 62],⟨areaIndex (3,7,8),true,(94937/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(94937/1000000)⟩, ⟨areaIndex (2,8,9),true,(16407/125000)⟩, ⟨areaIndex (2,6,8),false,(51417/125000)⟩,
   ⟨areaIndex (2,3,8),true,(171109/1000000)⟩, ⟨areaIndex (1,7,8),true,(33791/250000)⟩, ⟨areaIndex (0,1,7),true,(69731/500000)⟩,
   ⟨areaIndex (0,4,7),false,(641479/1000000)⟩, ⟨areaIndex (3,5,7),false,(61951/100000)⟩, ⟨areaIndex (3,4,7),false,(58773/100000)⟩,
   ⟨areaIndex (2,3,7),true,(145373/1000000)⟩, ⟨areaIndex (0,7,8),false,(414879/1000000)⟩, ⟨areaIndex (0,3,7),false,(433829/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[20, 13, 417, 418, 403, 453, 29],⟨areaIndex (0,4,8),false,(620617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[21, 14, 418, 419, 403, 29],⟨areaIndex (0,5,8),false,(84351/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[22, 15, 419, 420, 393, 77, 33],⟨areaIndex (2,4,8),false,(551533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[23, 16, 420, 421, 323, 430],⟨areaIndex (2,5,8),false,(628671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[24, 17, 421, 422, 25, 31],⟨areaIndex (4,6,8),false,(6398/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,4,9, true⟩,[25, 18, 422, 423, 390, 79, 62],⟨areaIndex (4,8,9),false,(17341/40000)⟩⟩,
   .regular ⟨.polynomial 84,[31, 463, 70],⟨areaIndex (0,1,3),true,(335713/1000000)⟩⟩, .regular ⟨.polynomial 63,[32, 26, 441],⟨areaIndex (0,1,8),true,(14797/50000)⟩⟩,
   .regular ⟨.polynomial 104,[25, 32, 39],⟨areaIndex (0,2,4),true,(144047/250000)⟩⟩, .regular ⟨.polynomial 64,[20, 466, 457],⟨areaIndex (3,6,7),false,(247829/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[458, 29, 77],⟨areaIndex (0,7,8),true,(164431/500000)⟩⟩, .regular ⟨.polynomial 3,[14, 49, 430],⟨areaIndex (2,3,4),true,(711153/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(711153/1000000)⟩, ⟨areaIndex (0,7,8),true,(164431/500000)⟩, ⟨areaIndex (3,6,7),false,(247829/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(144047/250000)⟩, ⟨areaIndex (0,1,8),true,(14797/50000)⟩, ⟨areaIndex (0,1,3),true,(335713/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(17341/40000)⟩, ⟨areaIndex (4,6,8),false,(6398/15625)⟩, ⟨areaIndex (2,5,8),false,(628671/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(551533/1000000)⟩, ⟨areaIndex (0,5,8),false,(84351/125000)⟩, ⟨areaIndex (0,4,8),false,(620617/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 85,[21, 437, 75],⟨areaIndex (2,3,6),true,(201431/500000)⟩⟩, .regular ⟨.polynomial 112,[432, 13, 79],⟨areaIndex (3,4,7),true,(448981/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[432, 431, 27],⟨areaIndex (3,5,6),true,(483099/1000000)⟩⟩, .regular ⟨.polynomial 4,[481, 460, 7, 340, 29],⟨areaIndex (0,1,9),true,(146131/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[9, 464, 21, 473, 27],⟨areaIndex (0,1,6),true,(101863/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 36, 477, 465, 27],⟨areaIndex (0,2,6),true,(207969/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[475, 463, 473, 34, 418],⟨areaIndex (0,6,8),true,(102891/1000000)⟩⟩, .regular ⟨.polynomial 13,[467, 464, 0, 465, 29],⟨areaIndex (0,6,9),true,(22329/125000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 443, 480, 448, 17],⟨areaIndex (0,2,7),true,(10709/50000)⟩⟩, .regular ⟨.polynomial 106,[9, 444, 24, 449, 18],⟨areaIndex (2,3,7),true,(148767/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[10, 439, 9, 441, 43],⟨areaIndex (2,3,8),true,(34589/200000)⟩⟩, .regular ⟨.polynomial 113,[9, 440, 442, 86, 44],⟨areaIndex (3,7,8),true,(47619/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(47619/500000)⟩, ⟨areaIndex (2,3,8),true,(34589/200000)⟩, ⟨areaIndex (2,3,7),true,(148767/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(10709/50000)⟩, ⟨areaIndex (0,6,9),true,(22329/125000)⟩, ⟨areaIndex (0,6,8),true,(102891/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(207969/1000000)⟩, ⟨areaIndex (0,1,6),true,(101863/1000000)⟩, ⟨areaIndex (0,1,9),true,(146131/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(483099/1000000)⟩, ⟨areaIndex (3,4,7),true,(448981/1000000)⟩, ⟨areaIndex (2,3,6),true,(201431/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 89,[15, 438, 477, 62, 23],⟨areaIndex (2,4,5),true,(38333/250000)⟩⟩, .regular ⟨.polynomial 71,[478, 69, 476, 439, 24],⟨areaIndex (4,5,9),true,(138673/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[474, 61, 7, 451, 56],⟨areaIndex (6,7,8),true,(6697/50000)⟩⟩, .regular ⟨.polynomial 115,[484, 86, 475, 61, 17],⟨areaIndex (0,4,6),true,(9149/40000)⟩⟩,
   .regular ⟨.polynomial 25,[27, 417, 483, 66, 488],⟨areaIndex (3,4,8),false,(43047/250000)⟩⟩, .regular ⟨.polynomial 26,[489, 447, 484, 65, 418],⟨areaIndex (0,5,8),true,(212139/500000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 419, 485, 66, 490],⟨areaIndex (3,5,8),false,(46673/250000)⟩⟩, .regular ⟨.polynomial 27,[20, 32, 476, 454, 45],⟨areaIndex (7,8,9),true,(73907/500000)⟩⟩,
   .regular ⟨.polynomial 116,[86, 449, 466, 9, 34],⟨areaIndex (1,3,8),true,(27641/200000)⟩⟩, .regular ⟨.polynomial 117,[71, 450, 68, 452, 28],⟨areaIndex (2,3,8),true,(173981/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[462, 489, 457, 82, 72, 80, 441],⟨areaIndex (4,7,8),true,(10707/40000)⟩⟩, .regular ⟨.polynomial 73,[96, 490, 458, 82, 71, 81, 442],⟨areaIndex (5,7,8),true,(144353/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(144353/500000)⟩, ⟨areaIndex (4,7,8),true,(10707/40000)⟩, ⟨areaIndex (2,3,8),true,(173981/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(27641/200000)⟩, ⟨areaIndex (7,8,9),true,(73907/500000)⟩, ⟨areaIndex (3,5,8),false,(46673/250000)⟩,
   ⟨areaIndex (0,5,8),true,(212139/500000)⟩, ⟨areaIndex (3,4,8),false,(43047/250000)⟩, ⟨areaIndex (0,4,6),true,(9149/40000)⟩,
   ⟨areaIndex (6,7,8),true,(6697/50000)⟩, ⟨areaIndex (4,5,9),true,(138673/1000000)⟩, ⟨areaIndex (2,4,5),true,(38333/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[453, 20, 470, 490, 3, 16, 432],⟨areaIndex (1,3,6),true,(144039/1000000)⟩⟩, .regular ⟨.polynomial 36,[494, 41, 485, 4, 83, 471, 52],⟨areaIndex (3,6,7),true,(166513/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[495, 89, 18, 5, 492, 472, 53],⟨areaIndex (3,6,9),true,(193519/500000)⟩⟩, .regular ⟨.polynomial 38,[492, 461, 13, 18, 488, 467, 438],⟨areaIndex (2,5,7),true,(11691/100000)⟩⟩,
   .regular ⟨.polynomial 92,[31, 458, 78, 87, 500, 460, 360],⟨areaIndex (0,4,8),true,(428927/1000000)⟩⟩, .regular ⟨.polynomial 94,[26, 469, 468, 27, 28, 67, 361],⟨areaIndex (4,6,7),true,(37007/250000)⟩⟩,
   .regular ⟨.polynomial 95,[27, 80, 469, 461, 29, 456, 362],⟨areaIndex (4,6,8),true,(144477/500000)⟩⟩, .regular ⟨.polynomial 107,[28, 80, 470, 75, 30, 17, 363],⟨areaIndex (4,6,9),true,(268487/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[510, 17, 98, 492, 36, 469, 58],⟨areaIndex (1,6,7),true,(11081/100000)⟩⟩, .regular ⟨.polynomial 108,[20, 13, 459, 467, 83, 458, 41],⟨areaIndex (4,7,9),true,(5797/50000)⟩⟩,
   .regular ⟨.polynomial 40,[512, 61, 506],⟨areaIndex (1,2,8),true,(438567/1000000)⟩⟩, .regular ⟨.polynomial 77,[30, 504, 10],⟨areaIndex (0,1,3),true,(169451/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(169451/500000)⟩, ⟨areaIndex (1,2,8),true,(438567/1000000)⟩, ⟨areaIndex (4,7,9),true,(5797/50000)⟩,
   ⟨areaIndex (1,6,7),true,(11081/100000)⟩, ⟨areaIndex (4,6,9),true,(268487/1000000)⟩, ⟨areaIndex (4,6,8),true,(144477/500000)⟩,
   ⟨areaIndex (4,6,7),true,(37007/250000)⟩, ⟨areaIndex (0,4,8),true,(428927/1000000)⟩, ⟨areaIndex (2,5,7),true,(11691/100000)⟩,
   ⟨areaIndex (3,6,9),true,(193519/500000)⟩, ⟨areaIndex (3,6,7),true,(166513/1000000)⟩, ⟨areaIndex (1,3,6),true,(144039/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[31, 29, 482],⟨areaIndex (0,1,8),true,(148877/500000)⟩⟩, .regular ⟨.polynomial 79,[64, 33, 494],⟨areaIndex (1,8,9),true,(245849/500000)⟩⟩,
   .regular ⟨.polynomial 109,[457, 32, 507],⟨areaIndex (2,3,6),false,(526373/1000000)⟩⟩, .regular ⟨.polynomial 110,[33, 23, 82],⟨areaIndex (0,2,4),true,(116483/200000)⟩⟩,
   .regular ⟨.polynomial 97,[507, 11, 471],⟨areaIndex (0,3,4),true,(614927/1000000)⟩⟩, .regular ⟨.polynomial 98,[508, 23, 471],⟨areaIndex (0,3,5),true,(305139/500000)⟩⟩,
   .regular ⟨.polynomial 43,[511, 502, 16],⟨areaIndex (0,3,7),true,(352513/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 503, 13],⟨areaIndex (0,4,7),true,(469753/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[455, 501, 50],⟨areaIndex (0,4,8),false,(30981/50000)⟩⟩, .regular ⟨.polynomial 45,[16, 456, 502],⟨areaIndex (4,8,9),true,(15177/62500)⟩⟩,
   .regular ⟨.polynomial 47,[506, 39, 31],⟨areaIndex (0,7,8),true,(329831/1000000)⟩⟩, .regular ⟨.polynomial 48,[498, 14, 17],⟨areaIndex (1,4,7),true,(175919/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(175919/500000)⟩, ⟨areaIndex (0,7,8),true,(329831/1000000)⟩, ⟨areaIndex (4,8,9),true,(15177/62500)⟩,
   ⟨areaIndex (0,4,8),false,(30981/50000)⟩, ⟨areaIndex (0,4,7),true,(469753/1000000)⟩, ⟨areaIndex (0,3,7),true,(352513/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(305139/500000)⟩, ⟨areaIndex (0,3,4),true,(614927/1000000)⟩, ⟨areaIndex (0,2,4),true,(116483/200000)⟩,
   ⟨areaIndex (2,3,6),false,(526373/1000000)⟩, ⟨areaIndex (1,8,9),true,(245849/500000)⟩, ⟨areaIndex (0,1,8),true,(148877/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 99,[499, 494, 17],⟨areaIndex (1,4,8),true,(237477/500000)⟩⟩, .regular ⟨.polynomial 50,[27, 99, 480],⟨areaIndex (2,3,4),true,(28561/40000)⟩⟩,
   .regular ⟨.polynomial 100,[40, 487, 24],⟨areaIndex (2,3,6),true,(10207/25000)⟩⟩, .regular ⟨.polynomial 52,[491, 486, 28],⟨areaIndex (2,4,8),true,(18147/40000)⟩⟩,
   .regular ⟨.polynomial 101,[492, 486, 18],⟨areaIndex (2,4,9),true,(15097/50000)⟩⟩, .regular ⟨.polynomial 53,[25, 488, 29],⟨areaIndex (2,5,8),true,(62327/125000)⟩⟩,
   .regular ⟨.polynomial 54,[491, 489, 39],⟨areaIndex (2,6,8),true,(15997/50000)⟩⟩, .regular ⟨.polynomial 111,[486, 484, 24],⟨areaIndex (3,4,6),true,(237477/500000)⟩⟩,
   .regular ⟨.polynomial 103,[487, 44, 33],⟨areaIndex (3,4,7),true,(455913/1000000)⟩⟩, .regular ⟨.polynomial 83,[488, 393, 11],⟨areaIndex (3,4,9),true,(238773/500000)⟩⟩,
   .support 61 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [3, 67] ⟨areaIndex (2,4,6),true,(147449/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[86, 505, 52, 54, 537, 85],⟨areaIndex (0,2,6),false,(36443/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,6),false,(36443/125000)⟩, ⟨areaIndex (2,4,6),true,(147449/1000000)⟩, ⟨areaIndex (3,4,9),true,(238773/500000)⟩,
   ⟨areaIndex (3,4,7),true,(455913/1000000)⟩, ⟨areaIndex (3,4,6),true,(237477/500000)⟩, ⟨areaIndex (2,6,8),true,(15997/50000)⟩,
   ⟨areaIndex (2,5,8),true,(62327/125000)⟩, ⟨areaIndex (2,4,9),true,(15097/50000)⟩, ⟨areaIndex (2,4,8),true,(18147/40000)⟩,
   ⟨areaIndex (2,3,6),true,(10207/25000)⟩, ⟨areaIndex (2,3,4),true,(28561/40000)⟩, ⟨areaIndex (1,4,8),true,(237477/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[87, 506, 53, 55, 482, 15],⟨areaIndex (0,4,6),false,(8749/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[88, 507, 54, 56, 482, 71],⟨areaIndex (0,5,6),false,(182239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[481, 52, 19, 53, 481],⟨areaIndex (2,3,7),false,(260649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[89, 8, 56, 57, 528, 50, 489],⟨areaIndex (4,5,6),true,(101519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[90, 499, 17, 55, 529, 51, 490],⟨areaIndex (4,5,7),true,(120309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[88, 39, 525, 534, 29, 82],⟨areaIndex (0,1,6),true,(51273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,4, true⟩,[89, 40, 526, 535, 25, 22],⟨areaIndex (0,4,6),true,(232523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[90, 41, 527, 536, 485, 17, 507],⟨areaIndex (2,4,6),false,(72119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[91, 42, 528, 537, 483, 88],⟨areaIndex (3,4,6),false,(298079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[92, 43, 529, 538, 483, 88],⟨areaIndex (3,5,6),false,(317031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[482, 43, 62, 539, 537, 527],⟨areaIndex (0,6,8),true,(51553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,2,9, false⟩,[89, 41, 531, 4, 408, 18, 505],⟨areaIndex (2,6,9),true,(33633/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(33633/250000)⟩, ⟨areaIndex (0,6,8),true,(51553/500000)⟩, ⟨areaIndex (3,5,6),false,(317031/500000)⟩,
   ⟨areaIndex (3,4,6),false,(298079/500000)⟩, ⟨areaIndex (2,4,6),false,(72119/250000)⟩, ⟨areaIndex (0,4,6),true,(232523/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(51273/500000)⟩, ⟨areaIndex (4,5,7),true,(120309/1000000)⟩, ⟨areaIndex (4,5,6),true,(101519/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(260649/1000000)⟩, ⟨areaIndex (0,5,6),false,(182239/500000)⟩, ⟨areaIndex (0,4,6),false,(8749/25000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[94, 57, 1, 532, 63, 544],⟨areaIndex (0,2,6),true,(52199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[95, 58, 2, 533, 531, 530],⟨areaIndex (0,6,9),true,(4467/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[481, 505, 25, 53, 497, 496],⟨areaIndex (0,1,8),false,(43479/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[482, 506, 26, 54, 553, 494, 493],⟨areaIndex (0,2,8),false,(364293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[479, 19, 516, 66, 515, 73, 12],⟨areaIndex (5,6,7),true,(3443/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[480, 508, 25, 55, 516, 74, 13],⟨areaIndex (5,6,8),true,(305559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[87, 55, 513, 518, 38, 550],⟨areaIndex (0,2,7),true,(21523/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[88, 56, 514, 519, 498, 38, 546],⟨areaIndex (0,3,7),false,(107239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[89, 57, 515, 520, 4, 51],⟨areaIndex (0,7,8),false,(410551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[90, 58, 516, 521, 31, 59],⟨areaIndex (2,3,7),true,(18717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[91, 59, 517, 522, 485, 65],⟨areaIndex (3,4,7),false,(585471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[92, 60, 518, 523, 415, 515, 64],⟨areaIndex (3,5,7),false,(616921/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(616921/1000000)⟩, ⟨areaIndex (3,4,7),false,(585471/1000000)⟩, ⟨areaIndex (2,3,7),true,(18717/125000)⟩,
   ⟨areaIndex (0,7,8),false,(410551/1000000)⟩, ⟨areaIndex (0,3,7),false,(107239/250000)⟩, ⟨areaIndex (0,2,7),true,(21523/100000)⟩,
   ⟨areaIndex (5,6,8),true,(305559/1000000)⟩, ⟨areaIndex (5,6,7),true,(3443/25000)⟩, ⟨areaIndex (0,2,8),false,(364293/500000)⟩,
   ⟨areaIndex (0,1,8),false,(43479/125000)⟩, ⟨areaIndex (0,6,9),true,(4467/25000)⟩, ⟨areaIndex (0,2,6),true,(52199/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[92, 60, 519, 56, 502, 549, 39],⟨areaIndex (0,4,7),false,(319783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[99, 70, 520, 522, 563, 19, 48],⟨areaIndex (0,1,7),true,(141451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,1,7, false⟩,[17, 55, 515, 517, 540, 38, 53],⟨areaIndex (1,7,8),true,(34039/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[18, 56, 516, 518, 37, 36],⟨areaIndex (2,3,8),true,(87539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[19, 57, 517, 519, 49, 20],⟨areaIndex (2,6,8),false,(101787/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,7, false⟩,[20, 58, 518, 520, 26, 529, 526],⟨areaIndex (2,7,8),false,(18789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[21, 59, 519, 521, 532, 37, 18],⟨areaIndex (2,8,9),true,(132073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,7, true⟩,[22, 60, 520, 522, 34, 65],⟨areaIndex (3,7,8),true,(97097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[22, 14, 521, 522, 507, 557, 31],⟨areaIndex (0,4,8),false,(77411/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[23, 15, 522, 523, 507, 31],⟨areaIndex (0,5,8),false,(8419/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[24, 16, 523, 524, 497, 81, 35],⟨areaIndex (2,4,8),false,(549173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[25, 17, 524, 525, 427, 534],⟨areaIndex (2,5,8),false,(313647/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(313647/500000)⟩, ⟨areaIndex (2,4,8),false,(549173/1000000)⟩, ⟨areaIndex (0,5,8),false,(8419/12500)⟩,
   ⟨areaIndex (0,4,8),false,(77411/125000)⟩, ⟨areaIndex (3,7,8),true,(97097/1000000)⟩, ⟨areaIndex (2,8,9),true,(132073/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(18789/125000)⟩, ⟨areaIndex (2,6,8),false,(101787/250000)⟩, ⟨areaIndex (2,3,8),true,(87539/500000)⟩,
   ⟨areaIndex (1,7,8),true,(34039/250000)⟩, ⟨areaIndex (0,1,7),true,(141451/1000000)⟩, ⟨areaIndex (0,4,7),false,(319783/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[26, 18, 525, 526, 27, 32],⟨areaIndex (4,6,8),false,(406387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,4,9, true⟩,[27, 19, 526, 527, 494, 83, 65],⟨areaIndex (4,8,9),false,(215349/500000)⟩⟩,
   .regular ⟨.polynomial 84,[32, 567, 73],⟨areaIndex (0,1,3),true,(67917/200000)⟩⟩, .regular ⟨.polynomial 63,[33, 28, 545],⟨areaIndex (0,1,8),true,(74663/250000)⟩⟩,
   .regular ⟨.polynomial 104,[27, 33, 41],⟨areaIndex (0,2,4),true,(18399/31250)⟩⟩, .regular ⟨.polynomial 64,[21, 570, 561],⟨areaIndex (3,6,7),false,(60739/250000)⟩⟩,
   .regular ⟨.polynomial 65,[35, 562, 72],⟨areaIndex (0,4,7),true,(473551/1000000)⟩⟩, .regular ⟨.polynomial 105,[563, 32, 88],⟨areaIndex (0,7,8),true,(165023/500000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 52, 535],⟨areaIndex (2,3,4),true,(721753/1000000)⟩⟩, .regular ⟨.polynomial 85,[23, 542, 79],⟨areaIndex (2,3,6),true,(409249/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[537, 14, 83],⟨areaIndex (3,4,7),true,(114443/250000)⟩⟩, .regular ⟨.polynomial 86,[537, 536, 29],⟨areaIndex (3,5,6),true,(491559/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(491559/1000000)⟩, ⟨areaIndex (3,4,7),true,(114443/250000)⟩, ⟨areaIndex (2,3,6),true,(409249/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(721753/1000000)⟩, ⟨areaIndex (0,7,8),true,(165023/500000)⟩, ⟨areaIndex (0,4,7),true,(473551/1000000)⟩,
   ⟨areaIndex (3,6,7),false,(60739/250000)⟩, ⟨areaIndex (0,2,4),true,(18399/31250)⟩, ⟨areaIndex (0,1,8),true,(74663/250000)⟩,
   ⟨areaIndex (0,1,3),true,(67917/200000)⟩, ⟨areaIndex (4,8,9),false,(215349/500000)⟩, ⟨areaIndex (4,6,8),false,(406387/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 4,[586, 565, 8, 445, 32],⟨areaIndex (0,1,9),true,(73337/500000)⟩⟩, .regular ⟨.polynomial 87,[10, 569, 23, 578, 29],⟨areaIndex (0,1,6),true,(104291/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 39, 582, 570, 29],⟨areaIndex (0,2,6),true,(211261/1000000)⟩⟩, .regular ⟨.polynomial 10,[580, 568, 578, 37, 523],⟨areaIndex (0,6,8),true,(12889/125000)⟩⟩,
   .regular ⟨.polynomial 13,[572, 569, 0, 570, 31],⟨areaIndex (0,6,9),true,(36113/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 548, 585, 553, 18],⟨areaIndex (0,2,7),true,(217231/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[9, 549, 26, 554, 19],⟨areaIndex (2,3,7),true,(75937/500000)⟩⟩, .regular ⟨.polynomial 88,[10, 544, 9, 546, 46],⟨areaIndex (2,3,8),true,(35287/200000)⟩⟩,
   .regular ⟨.polynomial 113,[9, 545, 547, 90, 47],⟨areaIndex (3,7,8),true,(97387/1000000)⟩⟩, .regular ⟨.polynomial 89,[16, 543, 582, 65, 24],⟨areaIndex (2,4,5),true,(78273/500000)⟩⟩,
   .regular ⟨.polynomial 71,[583, 72, 581, 544, 25],⟨areaIndex (4,5,9),true,(70343/500000)⟩⟩, .regular ⟨.polynomial 114,[579, 64, 7, 556, 59],⟨areaIndex (6,7,8),true,(134949/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(134949/1000000)⟩, ⟨areaIndex (4,5,9),true,(70343/500000)⟩, ⟨areaIndex (2,4,5),true,(78273/500000)⟩,
   ⟨areaIndex (3,7,8),true,(97387/1000000)⟩, ⟨areaIndex (2,3,8),true,(35287/200000)⟩, ⟨areaIndex (2,3,7),true,(75937/500000)⟩,
   ⟨areaIndex (0,2,7),true,(217231/1000000)⟩, ⟨areaIndex (0,6,9),true,(36113/200000)⟩, ⟨areaIndex (0,6,8),true,(12889/125000)⟩,
   ⟨areaIndex (0,2,6),true,(211261/1000000)⟩, ⟨areaIndex (0,1,6),true,(104291/1000000)⟩, ⟨areaIndex (0,1,9),true,(73337/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 115,[589, 90, 580, 64, 18],⟨areaIndex (0,4,6),true,(59617/250000)⟩⟩, .regular ⟨.polynomial 118,[590, 44, 581, 13, 19],⟨areaIndex (0,5,6),true,(120439/500000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 523, 589, 70, 594],⟨areaIndex (3,4,8),false,(85401/500000)⟩⟩, .regular ⟨.polynomial 26,[595, 553, 590, 69, 524],⟨areaIndex (0,5,8),true,(427351/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 525, 591, 70, 596],⟨areaIndex (3,5,8),false,(185061/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 34, 582, 560, 49],⟨areaIndex (7,8,9),true,(148413/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[91, 555, 572, 10, 37],⟨areaIndex (1,3,8),true,(140477/1000000)⟩⟩, .regular ⟨.polynomial 119,[11, 553, 75, 557, 31],⟨areaIndex (3,4,8),true,(93417/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[76, 557, 73, 0, 31],⟨areaIndex (2,3,8),true,(88683/500000)⟩⟩, .regular ⟨.polynomial 33,[569, 596, 564, 88, 77, 86, 548],⟨areaIndex (4,7,8),true,(136439/500000)⟩⟩,
   .regular ⟨.polynomial 73,[102, 597, 565, 88, 76, 87, 549],⟨areaIndex (5,7,8),true,(294191/1000000)⟩⟩, .regular ⟨.polynomial 34,[560, 22, 577, 597, 4, 18, 539],⟨areaIndex (1,3,6),true,(145059/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(145059/1000000)⟩, ⟨areaIndex (5,7,8),true,(294191/1000000)⟩, ⟨areaIndex (4,7,8),true,(136439/500000)⟩,
   ⟨areaIndex (2,3,8),true,(88683/500000)⟩, ⟨areaIndex (3,4,8),true,(93417/1000000)⟩, ⟨areaIndex (1,3,8),true,(140477/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(148413/1000000)⟩, ⟨areaIndex (3,5,8),false,(185061/1000000)⟩, ⟨areaIndex (0,5,8),true,(427351/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(85401/500000)⟩, ⟨areaIndex (0,5,6),true,(120439/500000)⟩, ⟨areaIndex (0,4,6),true,(59617/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 36,[601, 45, 592, 5, 89, 578, 57],⟨areaIndex (3,6,7),true,(33643/200000)⟩⟩, .regular ⟨.polynomial 91,[602, 95, 20, 6, 599, 579, 58],⟨areaIndex (3,6,9),true,(48743/125000)⟩⟩,
   .regular ⟨.polynomial 38,[599, 568, 15, 20, 595, 574, 545],⟨areaIndex (2,5,7),true,(117887/1000000)⟩⟩, .regular ⟨.polynomial 92,[34, 565, 83, 93, 607, 567, 467],⟨areaIndex (0,4,8),true,(218393/500000)⟩⟩,
   .regular ⟨.polynomial 120,[614, 6, 101, 33, 36, 576, 60],⟨areaIndex (1,4,7),true,(358003/1000000)⟩⟩, .regular ⟨.polynomial 94,[29, 577, 576, 30, 31, 72, 469],⟨areaIndex (4,6,7),true,(1213/8000)⟩⟩,
   .regular ⟨.polynomial 95,[30, 86, 577, 10, 32, 564, 470],⟨areaIndex (4,6,8),true,(59483/200000)⟩⟩, .regular ⟨.polynomial 107,[31, 86, 578, 81, 33, 20, 471],⟨areaIndex (4,6,9),true,(69021/250000)⟩⟩,
   .regular ⟨.polynomial 74,[618, 20, 105, 600, 40, 577, 64],⟨areaIndex (1,6,7),true,(111327/1000000)⟩⟩, .regular ⟨.polynomial 108,[23, 15, 567, 575, 89, 566, 45],⟨areaIndex (4,7,9),true,(23617/200000)⟩⟩,
   .regular ⟨.polynomial 40,[620, 67, 614],⟨areaIndex (1,2,8),true,(6862/15625)⟩⟩, .regular ⟨.polynomial 121,[44, 565, 550],⟨areaIndex (0,3,4),false,(820919/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(820919/1000000)⟩, ⟨areaIndex (1,2,8),true,(6862/15625)⟩, ⟨areaIndex (4,7,9),true,(23617/200000)⟩,
   ⟨areaIndex (1,6,7),true,(111327/1000000)⟩, ⟨areaIndex (4,6,9),true,(69021/250000)⟩, ⟨areaIndex (4,6,8),true,(59483/200000)⟩,
   ⟨areaIndex (4,6,7),true,(1213/8000)⟩, ⟨areaIndex (1,4,7),true,(358003/1000000)⟩, ⟨areaIndex (0,4,8),true,(218393/500000)⟩,
   ⟨areaIndex (2,5,7),true,(117887/1000000)⟩, ⟨areaIndex (3,6,9),true,(48743/125000)⟩, ⟨areaIndex (3,6,7),true,(33643/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 77,[34, 613, 12],⟨areaIndex (0,1,3),true,(6847/20000)⟩⟩, .regular ⟨.polynomial 41,[35, 33, 591],⟨areaIndex (0,1,8),true,(300403/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[71, 37, 603],⟨areaIndex (1,8,9),true,(246421/500000)⟩⟩, .regular ⟨.polynomial 109,[566, 36, 616],⟨areaIndex (2,3,6),false,(523081/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[37, 27, 89],⟨areaIndex (0,2,4),true,(298589/500000)⟩⟩, .regular ⟨.polynomial 122,[38, 27, 588],⟨areaIndex (0,2,5),true,(545139/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[617, 14, 22],⟨areaIndex (0,3,4),true,(623203/1000000)⟩⟩, .regular ⟨.polynomial 98,[618, 27, 581],⟨areaIndex (0,3,5),true,(613351/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[621, 612, 19],⟨areaIndex (0,3,7),true,(70843/200000)⟩⟩, .regular ⟨.polynomial 44,[32, 613, 15],⟨areaIndex (0,4,7),true,(483093/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[565, 611, 56],⟨areaIndex (0,4,8),false,(616793/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 612, 57],⟨areaIndex (0,4,9),true,(87511/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(87511/125000)⟩, ⟨areaIndex (0,4,8),false,(616793/1000000)⟩, ⟨areaIndex (0,4,7),true,(483093/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(70843/200000)⟩, ⟨areaIndex (0,3,5),true,(613351/1000000)⟩, ⟨areaIndex (0,3,4),true,(623203/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(545139/1000000)⟩, ⟨areaIndex (0,2,4),true,(298589/500000)⟩, ⟨areaIndex (2,3,6),false,(523081/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(246421/500000)⟩, ⟨areaIndex (0,1,8),true,(300403/1000000)⟩, ⟨areaIndex (0,1,3),true,(6847/20000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 45,[20, 567, 613],⟨areaIndex (4,8,9),true,(250691/1000000)⟩⟩, .regular ⟨.polynomial 47,[617, 45, 37],⟨areaIndex (0,7,8),true,(331061/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[609, 604, 19],⟨areaIndex (1,4,8),true,(96683/200000)⟩⟩, .regular ⟨.polynomial 50,[30, 107, 31],⟨areaIndex (2,3,4),true,(362229/500000)⟩⟩,
   .regular ⟨.polynomial 100,[45, 597, 27],⟨areaIndex (2,3,6),true,(413089/1000000)⟩⟩, .regular ⟨.polynomial 52,[601, 596, 31],⟨areaIndex (2,4,8),true,(229439/500000)⟩⟩,
   .regular ⟨.polynomial 101,[602, 596, 20],⟨areaIndex (2,4,9),true,(60817/200000)⟩⟩, .regular ⟨.polynomial 53,[28, 598, 32],⟨areaIndex (2,5,8),true,(252539/500000)⟩⟩,
   .regular ⟨.polynomial 54,[601, 599, 44],⟨areaIndex (2,6,8),true,(320949/1000000)⟩⟩, .regular ⟨.polynomial 111,[37, 594, 26],⟨areaIndex (3,4,6),true,(60479/125000)⟩⟩,
   .regular ⟨.polynomial 103,[38, 49, 36],⟨areaIndex (3,4,7),true,(231841/500000)⟩⟩, .regular ⟨.polynomial 83,[39, 503, 10],⟨areaIndex (3,4,9),true,(242911/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(242911/500000)⟩, ⟨areaIndex (3,4,7),true,(231841/500000)⟩, ⟨areaIndex (3,4,6),true,(60479/125000)⟩,
   ⟨areaIndex (2,6,8),true,(320949/1000000)⟩, ⟨areaIndex (2,5,8),true,(252539/500000)⟩, ⟨areaIndex (2,4,9),true,(60817/200000)⟩,
   ⟨areaIndex (2,4,8),true,(229439/500000)⟩, ⟨areaIndex (2,3,6),true,(413089/1000000)⟩, ⟨areaIndex (2,3,4),true,(362229/500000)⟩,
   ⟨areaIndex (1,4,8),true,(96683/200000)⟩, ⟨areaIndex (0,7,8),true,(331061/1000000)⟩, ⟨areaIndex (4,8,9),true,(250691/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.support 61 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [3, 73] ⟨areaIndex (2,4,6),true,(29731/200000)⟩, .regular ⟨.polynomial 123,[9],⟨areaIndex (2,4,5),false,(137771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[95, 616, 58, 60, 648, 94],⟨areaIndex (0,2,6),false,(36279/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[96, 617, 59, 61, 593, 16],⟨areaIndex (0,4,6),false,(348037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, false⟩,[97, 618, 60, 62, 593, 78],⟨areaIndex (0,5,6),false,(3631/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[592, 58, 20, 59, 592],⟨areaIndex (2,3,7),false,(31987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[98, 9, 62, 63, 639, 56, 600],⟨areaIndex (4,5,6),true,(101993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[99, 610, 17, 61, 640, 57, 601],⟨areaIndex (4,5,7),true,(60937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[96, 43, 636, 645, 31, 90],⟨areaIndex (0,1,6),true,(10489/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,4, true⟩,[97, 44, 637, 646, 26, 23],⟨areaIndex (0,4,6),true,(239851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[98, 45, 638, 647, 596, 18, 618],⟨areaIndex (2,4,6),false,(140157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[99, 46, 639, 648, 103, 50, 89],⟨areaIndex (2,6,8),false,(203399/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(203399/500000)⟩, ⟨areaIndex (2,4,6),false,(140157/500000)⟩, ⟨areaIndex (0,4,6),true,(239851/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(10489/100000)⟩, ⟨areaIndex (4,5,7),true,(60937/500000)⟩, ⟨areaIndex (4,5,6),true,(101993/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(31987/125000)⟩, ⟨areaIndex (0,5,6),false,(3631/10000)⟩, ⟨areaIndex (0,4,6),false,(348037/1000000)⟩,
   ⟨areaIndex (0,2,6),false,(36279/125000)⟩, ⟨areaIndex (2,4,5),false,(137771/500000)⟩, ⟨areaIndex (2,4,6),true,(29731/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[100, 47, 640, 649, 36, 97],⟨areaIndex (3,4,6),false,(591893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[101, 48, 641, 650, 595, 97],⟨areaIndex (3,5,6),false,(39421/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[594, 48, 69, 651, 649, 639],⟨areaIndex (0,6,8),true,(20667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,2,9, false⟩,[98, 45, 643, 5, 520, 20, 617],⟨areaIndex (2,6,9),true,(67621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[103, 64, 1, 644, 70, 656],⟨areaIndex (0,2,6),true,(52971/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[104, 65, 2, 645, 643, 642],⟨areaIndex (0,6,9),true,(22577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[593, 58, 27, 59, 609, 608],⟨areaIndex (0,1,8),false,(69453/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[594, 59, 28, 60, 665, 606, 605],⟨areaIndex (0,2,8),false,(728107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[591, 21, 628, 73, 627, 80, 13],⟨areaIndex (5,6,7),true,(5551/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[592, 61, 27, 60, 39, 37, 654],⟨areaIndex (0,5,8),true,(42771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[593, 62, 28, 61, 629, 82, 15],⟨areaIndex (5,6,8),true,(62547/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[96, 61, 626, 631, 42, 663],⟨areaIndex (0,2,7),true,(43731/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(43731/200000)⟩, ⟨areaIndex (5,6,8),true,(62547/200000)⟩, ⟨areaIndex (0,5,8),true,(42771/100000)⟩,
   ⟨areaIndex (5,6,7),true,(5551/40000)⟩, ⟨areaIndex (0,2,8),false,(728107/1000000)⟩, ⟨areaIndex (0,1,8),false,(69453/200000)⟩,
   ⟨areaIndex (0,6,9),true,(22577/125000)⟩, ⟨areaIndex (0,2,6),true,(52971/250000)⟩, ⟨areaIndex (2,6,9),true,(67621/500000)⟩,
   ⟨areaIndex (0,6,8),true,(20667/200000)⟩, ⟨areaIndex (3,5,6),false,(39421/62500)⟩, ⟨areaIndex (3,4,6),false,(591893/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[97, 62, 627, 632, 611, 41, 659],⟨areaIndex (0,3,7),false,(425843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[98, 63, 628, 633, 5, 57],⟨areaIndex (0,7,8),false,(25471/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[99, 64, 629, 634, 34, 65],⟨areaIndex (2,3,7),true,(152719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[100, 65, 630, 635, 598, 72],⟨areaIndex (3,4,7),false,(36509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[101, 66, 631, 636, 528, 628, 71],⟨areaIndex (3,5,7),false,(307699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[101, 66, 632, 62, 615, 662, 42],⟨areaIndex (0,4,7),false,(159593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[18, 78, 633, 635, 676, 21, 52],⟨areaIndex (0,1,7),true,(143133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,1,7, false⟩,[18, 60, 628, 71, 653, 62, 58],⟨areaIndex (1,7,8),true,(13753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[19, 61, 629, 72, 40, 39],⟨areaIndex (2,3,8),true,(7161/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[20, 62, 630, 73, 53, 22],⟨areaIndex (2,6,8),false,(402381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,7, false⟩,[21, 63, 631, 74, 28, 642, 639],⟨areaIndex (2,7,8),false,(36503/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[22, 64, 632, 75, 645, 40, 19],⟨areaIndex (2,8,9),true,(132833/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(132833/1000000)⟩, ⟨areaIndex (2,7,8),false,(36503/250000)⟩, ⟨areaIndex (2,6,8),false,(402381/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7161/40000)⟩, ⟨areaIndex (1,7,8),true,(13753/100000)⟩, ⟨areaIndex (0,1,7),true,(143133/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(159593/250000)⟩, ⟨areaIndex (3,5,7),false,(307699/500000)⟩, ⟨areaIndex (3,4,7),false,(36509/62500)⟩,
   ⟨areaIndex (2,3,7),true,(152719/1000000)⟩, ⟨areaIndex (0,7,8),false,(25471/62500)⟩, ⟨areaIndex (0,3,7),false,(425843/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,3,7, true⟩,[23, 65, 633, 76, 37, 71],⟨areaIndex (3,7,8),true,(24851/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[23, 14, 634, 635, 61, 670, 33],⟨areaIndex (0,4,8),false,(15411/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[24, 15, 635, 636, 620, 33],⟨areaIndex (0,5,8),false,(672241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[25, 16, 636, 637, 610, 89, 38],⟨areaIndex (2,4,8),false,(54699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[26, 17, 637, 638, 540, 647],⟨areaIndex (2,5,8),false,(625819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[27, 18, 638, 639, 28, 34],⟨areaIndex (4,6,8),false,(40231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,4,9, true⟩,[28, 19, 639, 640, 607, 91, 70],⟨areaIndex (4,8,9),false,(427893/1000000)⟩⟩, .regular ⟨.polynomial 84,[34, 680, 79],⟨areaIndex (0,1,3),true,(342949/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[35, 29, 658],⟨areaIndex (0,1,8),true,(12049/40000)⟩⟩, .regular ⟨.polynomial 124,[21, 60, 18],⟨areaIndex (0,2,3),true,(725589/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[29, 36, 45],⟨areaIndex (0,2,4),true,(60039/100000)⟩⟩, .regular ⟨.polynomial 1,[682, 25, 645],⟨areaIndex (0,3,5),true,(61371/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(61371/100000)⟩, ⟨areaIndex (0,2,4),true,(60039/100000)⟩, ⟨areaIndex (0,2,3),true,(725589/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12049/40000)⟩, ⟨areaIndex (0,1,3),true,(342949/1000000)⟩, ⟨areaIndex (4,8,9),false,(427893/1000000)⟩,
   ⟨areaIndex (4,6,8),false,(40231/100000)⟩, ⟨areaIndex (2,5,8),false,(625819/1000000)⟩, ⟨areaIndex (2,4,8),false,(54699/100000)⟩,
   ⟨areaIndex (0,5,8),false,(672241/1000000)⟩, ⟨areaIndex (0,4,8),false,(15411/25000)⟩, ⟨areaIndex (3,7,8),true,(24851/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 64,[23, 685, 676],⟨areaIndex (3,6,7),false,(239843/1000000)⟩⟩, .regular ⟨.polynomial 105,[677, 34, 97],⟨areaIndex (0,7,8),true,(82821/250000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 56, 90],⟨areaIndex (2,3,4),true,(18283/25000)⟩⟩, .regular ⟨.polynomial 85,[24, 656, 86],⟨areaIndex (2,3,6),true,(206967/500000)⟩⟩,
   .regular ⟨.polynomial 112,[92, 15, 90],⟨areaIndex (3,4,7),true,(465699/1000000)⟩⟩, .regular ⟨.polynomial 86,[651, 650, 30],⟨areaIndex (3,5,6),true,(99747/200000)⟩⟩,
   .regular ⟨.polynomial 4,[700, 679, 9, 559, 34],⟨areaIndex (0,1,9),true,(18409/125000)⟩⟩, .regular ⟨.polynomial 87,[11, 683, 24, 692, 30],⟨areaIndex (0,1,6),true,(21231/200000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 41, 696, 684, 30],⟨areaIndex (0,2,6),true,(213813/1000000)⟩⟩, .regular ⟨.polynomial 10,[694, 682, 692, 39, 637],⟨areaIndex (0,6,8),true,(103341/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[686, 683, 0, 684, 32],⟨areaIndex (0,6,9),true,(181953/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 662, 699, 667, 19],⟨areaIndex (0,2,7),true,(220073/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(220073/1000000)⟩, ⟨areaIndex (0,6,9),true,(181953/1000000)⟩, ⟨areaIndex (0,6,8),true,(103341/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(213813/1000000)⟩, ⟨areaIndex (0,1,6),true,(21231/200000)⟩, ⟨areaIndex (0,1,9),true,(18409/125000)⟩,
   ⟨areaIndex (3,5,6),true,(99747/200000)⟩, ⟨areaIndex (3,4,7),true,(465699/1000000)⟩, ⟨areaIndex (2,3,6),true,(206967/500000)⟩,
   ⟨areaIndex (2,3,4),true,(18283/25000)⟩, ⟨areaIndex (0,7,8),true,(82821/250000)⟩, ⟨areaIndex (3,6,7),false,(239843/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 106,[9, 663, 27, 668, 20],⟨areaIndex (2,3,7),true,(77389/500000)⟩⟩, .regular ⟨.polynomial 88,[10, 658, 9, 101, 48],⟨areaIndex (2,3,8),true,(180237/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[9, 659, 102, 97, 49],⟨areaIndex (3,7,8),true,(2493/25000)⟩⟩, .regular ⟨.polynomial 23,[87, 61, 16, 663, 12],⟨areaIndex (0,4,5),false,(232951/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[17, 658, 697, 70, 26],⟨areaIndex (2,4,5),true,(159807/1000000)⟩⟩, .regular ⟨.polynomial 71,[698, 76, 77, 659, 27],⟨areaIndex (4,5,9),true,(1793/12500)⟩⟩,
   .regular ⟨.polynomial 114,[694, 69, 8, 671, 63],⟨areaIndex (6,7,8),true,(33989/250000)⟩⟩, .regular ⟨.polynomial 115,[704, 97, 695, 69, 18],⟨areaIndex (0,4,6),true,(154/625)⟩⟩,
   .regular ⟨.polynomial 118,[705, 47, 696, 14, 19],⟨areaIndex (0,5,6),true,(61799/250000)⟩⟩, .regular ⟨.polynomial 25,[31, 638, 704, 75, 709],⟨areaIndex (3,4,8),false,(2113/12500)⟩⟩,
   .regular ⟨.polynomial 26,[710, 668, 705, 74, 639],⟨areaIndex (0,5,8),true,(214833/500000)⟩⟩, .regular ⟨.polynomial 26,[32, 640, 706, 75, 711],⟨areaIndex (3,5,8),false,(183717/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(183717/1000000)⟩, ⟨areaIndex (0,5,8),true,(214833/500000)⟩, ⟨areaIndex (3,4,8),false,(2113/12500)⟩,
   ⟨areaIndex (0,5,6),true,(61799/250000)⟩, ⟨areaIndex (0,4,6),true,(154/625)⟩, ⟨areaIndex (6,7,8),true,(33989/250000)⟩,
   ⟨areaIndex (4,5,9),true,(1793/12500)⟩, ⟨areaIndex (2,4,5),true,(159807/1000000)⟩, ⟨areaIndex (0,4,5),false,(232951/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(2493/25000)⟩, ⟨areaIndex (2,3,8),true,(180237/1000000)⟩, ⟨areaIndex (2,3,7),true,(77389/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 27,[22, 36, 697, 675, 52],⟨areaIndex (7,8,9),true,(149081/1000000)⟩⟩, .regular ⟨.polynomial 125,[708, 84, 698, 113, 35],⟨areaIndex (3,8,9),true,(142991/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[99, 671, 688, 12, 40],⟨areaIndex (1,3,8),true,(143159/1000000)⟩⟩, .regular ⟨.polynomial 119,[13, 669, 81, 673, 34],⟨areaIndex (3,4,8),true,(3799/40000)⟩⟩,
   .regular ⟨.polynomial 117,[82, 673, 79, 0, 34],⟨areaIndex (2,3,8),true,(45461/250000)⟩⟩, .regular ⟨.polynomial 126,[674, 723, 691, 31, 2, 20, 57],⟨areaIndex (1,3,6),true,(36649/250000)⟩⟩,
   .regular ⟨.polynomial 33,[686, 713, 681, 95, 84, 93, 665],⟨areaIndex (4,7,8),true,(276969/1000000)⟩⟩, .regular ⟨.polynomial 73,[112, 714, 682, 31, 83, 94, 666],⟨areaIndex (5,7,8),true,(298479/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[717, 48, 708, 5, 95, 694, 61],⟨areaIndex (3,6,7),true,(170031/1000000)⟩⟩, .regular ⟨.polynomial 91,[718, 102, 22, 6, 715, 695, 62],⟨areaIndex (3,6,9),true,(196427/500000)⟩⟩,
   .regular ⟨.polynomial 127,[682, 687, 75, 21, 28, 690, 69],⟨areaIndex (2,5,7),true,(23929/200000)⟩⟩, .regular ⟨.polynomial 128,[85, 686, 680, 691, 7, 688, 41],⟨areaIndex (2,3,7),true,(77649/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(77649/500000)⟩, ⟨areaIndex (2,5,7),true,(23929/200000)⟩, ⟨areaIndex (3,6,9),true,(196427/500000)⟩,
   ⟨areaIndex (3,6,7),true,(170031/1000000)⟩, ⟨areaIndex (5,7,8),true,(298479/1000000)⟩, ⟨areaIndex (4,7,8),true,(276969/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(36649/250000)⟩, ⟨areaIndex (2,3,8),true,(45461/250000)⟩, ⟨areaIndex (3,4,8),true,(3799/40000)⟩,
   ⟨areaIndex (1,3,8),true,(143159/1000000)⟩, ⟨areaIndex (3,8,9),true,(142991/1000000)⟩, ⟨areaIndex (7,8,9),true,(149081/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 92,[37, 682, 90, 36, 724, 684, 584],⟨areaIndex (0,4,8),true,(88643/200000)⟩⟩, .regular ⟨.polynomial 94,[31, 693, 692, 32, 33, 77, 585],⟨areaIndex (4,6,7),true,(154509/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[32, 92, 693, 10, 34, 680, 586],⟨areaIndex (4,6,8),true,(152253/500000)⟩⟩, .regular ⟨.polynomial 107,[33, 92, 694, 87, 35, 21, 587],⟨areaIndex (4,6,9),true,(56497/200000)⟩⟩,
   .regular ⟨.polynomial 108,[23, 15, 682, 690, 94, 681, 47],⟨areaIndex (4,7,9),true,(1501/12500)⟩⟩, .regular ⟨.polynomial 40,[735, 70, 729],⟨areaIndex (1,2,8),true,(87947/200000)⟩⟩,
   .regular ⟨.polynomial 121,[46, 680, 665],⟨areaIndex (0,3,4),false,(163511/200000)⟩⟩, .regular ⟨.polynomial 77,[35, 728, 13],⟨areaIndex (0,1,3),true,(345751/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 34, 706],⟨areaIndex (0,1,8),true,(9453/31250)⟩⟩, .regular ⟨.polynomial 79,[74, 38, 718],⟨areaIndex (1,8,9),true,(494007/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[681, 37, 731],⟨areaIndex (2,3,6),false,(520529/1000000)⟩⟩, .regular ⟨.polynomial 110,[38, 27, 94],⟨areaIndex (0,2,4),true,(152217/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(152217/250000)⟩, ⟨areaIndex (2,3,6),false,(520529/1000000)⟩, ⟨areaIndex (1,8,9),true,(494007/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(9453/31250)⟩, ⟨areaIndex (0,1,3),true,(345751/1000000)⟩, ⟨areaIndex (0,3,4),false,(163511/200000)⟩,
   ⟨areaIndex (1,2,8),true,(87947/200000)⟩, ⟨areaIndex (4,7,9),true,(1501/12500)⟩, ⟨areaIndex (4,6,9),true,(56497/200000)⟩,
   ⟨areaIndex (4,6,8),true,(152253/500000)⟩, ⟨areaIndex (4,6,7),true,(154509/1000000)⟩, ⟨areaIndex (0,4,8),true,(88643/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 122,[39, 27, 703],⟨areaIndex (0,2,5),true,(554009/1000000)⟩⟩, .regular ⟨.polynomial 97,[732, 12, 21],⟨areaIndex (0,3,4),true,(63119/100000)⟩⟩,
   .regular ⟨.polynomial 98,[733, 27, 696],⟨areaIndex (0,3,5),true,(307833/500000)⟩⟩, .regular ⟨.polynomial 43,[736, 727, 18],⟨areaIndex (0,3,7),true,(356031/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[679, 725, 57],⟨areaIndex (0,4,8),false,(153497/250000)⟩⟩, .regular ⟨.polynomial 45,[16, 680, 726],⟨areaIndex (4,8,9),true,(1607/6250)⟩⟩,
   .regular ⟨.polynomial 47,[730, 44, 35],⟨areaIndex (0,7,8),true,(332297/1000000)⟩⟩, .regular ⟨.polynomial 99,[722, 717, 16],⟨areaIndex (1,4,8),true,(245253/500000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 110, 28],⟨areaIndex (2,3,4),true,(735697/1000000)⟩⟩, .regular ⟨.polynomial 100,[21, 710, 24],⟨areaIndex (2,3,6),true,(418329/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[714, 709, 27],⟨areaIndex (2,4,8),true,(462969/1000000)⟩⟩, .regular ⟨.polynomial 101,[715, 709, 18],⟨areaIndex (2,4,9),true,(1913/6250)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(1913/6250)⟩, ⟨areaIndex (2,4,8),true,(462969/1000000)⟩, ⟨areaIndex (2,3,6),true,(418329/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(735697/1000000)⟩, ⟨areaIndex (1,4,8),true,(245253/500000)⟩, ⟨areaIndex (0,7,8),true,(332297/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(1607/6250)⟩, ⟨areaIndex (0,4,8),false,(153497/250000)⟩, ⟨areaIndex (0,3,7),true,(356031/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(307833/500000)⟩, ⟨areaIndex (0,3,4),true,(63119/100000)⟩, ⟨areaIndex (0,2,5),true,(554009/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 53,[25, 711, 28],⟨areaIndex (2,5,8),true,(127781/250000)⟩⟩, .regular ⟨.polynomial 54,[714, 712, 42],⟨areaIndex (2,6,8),true,(80489/250000)⟩⟩,
   .regular ⟨.polynomial 111,[34, 707, 23],⟨areaIndex (3,4,6),true,(492481/1000000)⟩⟩, .regular ⟨.polynomial 103,[35, 48, 32],⟨areaIndex (3,4,7),true,(29479/62500)⟩⟩,
   .regular ⟨.polynomial 83,[36, 38, 10],⟨areaIndex (3,4,9),true,(247543/500000)⟩⟩, .support 61 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [3, 73] ⟨areaIndex (2,4,6),true,(9363/62500)⟩,
   .regular ⟨.polynomial 129,[50],⟨areaIndex (0,1,5),false,(232951/1000000)⟩⟩, .regular ⟨.polynomial 123,[10],⟨areaIndex (2,4,5),false,(264303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[97, 730, 58, 60, 762, 96],⟨areaIndex (0,2,6),false,(144383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[98, 731, 59, 61, 707, 16],⟨areaIndex (0,4,6),false,(86537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[705, 34, 18, 58, 705],⟨areaIndex (2,3,7),false,(125619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[99, 9, 61, 62, 752, 54, 713],⟨areaIndex (4,5,6),true,(102481/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(102481/1000000)⟩, ⟨areaIndex (2,3,7),false,(125619/500000)⟩, ⟨areaIndex (0,4,6),false,(86537/250000)⟩,
   ⟨areaIndex (0,2,6),false,(144383/500000)⟩, ⟨areaIndex (2,4,5),false,(264303/1000000)⟩, ⟨areaIndex (0,1,5),false,(232951/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(9363/62500)⟩, ⟨areaIndex (3,4,9),true,(247543/500000)⟩, ⟨areaIndex (3,4,7),true,(29479/62500)⟩,
   ⟨areaIndex (3,4,6),true,(492481/1000000)⟩, ⟨areaIndex (2,6,8),true,(80489/250000)⟩, ⟨areaIndex (2,5,8),true,(127781/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[100, 723, 17, 60, 753, 55, 714],⟨areaIndex (4,5,7),true,(123489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[96, 40, 749, 758, 29, 90],⟨areaIndex (0,1,6),true,(106767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[97, 41, 750, 759, 708, 17, 730],⟨areaIndex (2,4,6),false,(68501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[98, 42, 751, 760, 103, 46, 88],⟨areaIndex (2,6,8),false,(402259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[99, 43, 752, 761, 33, 96],⟨areaIndex (3,4,6),false,(117607/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[100, 44, 753, 762, 707, 96],⟨areaIndex (3,5,6),false,(3143/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[706, 44, 67, 763, 761, 751],⟨areaIndex (0,6,8),true,(103499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,2,9, false⟩,[97, 41, 755, 59, 632, 19, 729],⟨areaIndex (2,6,9),true,(16979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[102, 61, 1, 756, 68, 768],⟨areaIndex (0,2,6),true,(214261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[103, 62, 2, 757, 755, 754],⟨areaIndex (0,6,9),true,(181989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[705, 54, 26, 55, 721, 720],⟨areaIndex (0,1,8),false,(346103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[706, 55, 27, 56, 777, 718, 717],⟨areaIndex (0,2,8),false,(145289/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(145289/200000)⟩, ⟨areaIndex (0,1,8),false,(346103/1000000)⟩, ⟨areaIndex (0,6,9),true,(181989/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(214261/1000000)⟩, ⟨areaIndex (2,6,9),true,(16979/125000)⟩, ⟨areaIndex (0,6,8),true,(103499/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(3143/5000)⟩, ⟨areaIndex (3,4,6),false,(117607/200000)⟩, ⟨areaIndex (2,6,8),false,(402259/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(68501/250000)⟩, ⟨areaIndex (0,1,6),true,(106767/1000000)⟩, ⟨areaIndex (4,5,7),true,(123489/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[703, 20, 740, 48, 739, 78, 12],⟨areaIndex (5,6,7),true,(139697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[704, 57, 26, 56, 36, 34, 766],⟨areaIndex (0,5,8),true,(86673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[705, 58, 27, 57, 639, 714, 713],⟨areaIndex (0,8,9),false,(713223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[706, 59, 28, 58, 742, 81, 15],⟨areaIndex (5,6,8),true,(79697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, true⟩,[636, 734, 27, 59, 28, 701, 70],⟨areaIndex (4,8,9),false,(423559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[97, 58, 740, 745, 41, 777],⟨areaIndex (0,2,7),true,(44303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[98, 59, 741, 746, 725, 40, 773],⟨areaIndex (0,3,7),false,(422883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[99, 60, 742, 747, 7, 54],⟨areaIndex (0,7,8),false,(404067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[100, 61, 743, 748, 35, 63],⟨areaIndex (2,3,7),true,(156001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[101, 62, 744, 749, 712, 71],⟨areaIndex (3,4,7),false,(291413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[102, 63, 745, 750, 642, 742, 70],⟨areaIndex (3,5,7),false,(307003/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[102, 63, 746, 60, 729, 776, 42],⟨areaIndex (0,4,7),false,(6369/10000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(6369/10000)⟩, ⟨areaIndex (3,5,7),false,(307003/500000)⟩, ⟨areaIndex (3,4,7),false,(291413/500000)⟩,
   ⟨areaIndex (2,3,7),true,(156001/1000000)⟩, ⟨areaIndex (0,7,8),false,(404067/1000000)⟩, ⟨areaIndex (0,3,7),false,(422883/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(44303/200000)⟩, ⟨areaIndex (4,8,9),false,(423559/1000000)⟩, ⟨areaIndex (5,6,8),true,(79697/250000)⟩,
   ⟨areaIndex (0,8,9),false,(713223/1000000)⟩, ⟨areaIndex (0,5,8),true,(86673/200000)⟩, ⟨areaIndex (5,6,7),true,(139697/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[20, 77, 747, 749, 790, 22, 51],⟨areaIndex (0,1,7),true,(144617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,4, false⟩,[20, 58, 742, 69, 54, 27],⟨areaIndex (0,4,8),false,(306059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[21, 59, 743, 70, 41, 40],⟨areaIndex (2,3,8),true,(91959/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[22, 60, 744, 71, 52, 24],⟨areaIndex (2,6,8),false,(397469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,7, false⟩,[23, 61, 745, 72, 29, 756, 753],⟨areaIndex (2,7,8),false,(141197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[24, 62, 746, 73, 759, 41, 21],⟨areaIndex (2,8,9),true,(133617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,3,7, true⟩,[25, 63, 747, 74, 38, 69],⟨areaIndex (3,7,8),true,(102057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[25, 15, 748, 749, 722, 86, 37],⟨areaIndex (2,4,8),false,(545343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[26, 16, 749, 750, 652, 759],⟨areaIndex (2,5,8),false,(19527/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[27, 17, 750, 751, 28, 33],⟨areaIndex (4,6,8),false,(398877/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[32, 791, 76],⟨areaIndex (0,1,3),true,(346363/1000000)⟩⟩, .regular ⟨.polynomial 63,[33, 28, 769],⟨areaIndex (0,1,8),true,(151633/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(151633/500000)⟩, ⟨areaIndex (0,1,3),true,(346363/1000000)⟩, ⟨areaIndex (4,6,8),false,(398877/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(19527/31250)⟩, ⟨areaIndex (2,4,8),false,(545343/1000000)⟩, ⟨areaIndex (3,7,8),true,(102057/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(133617/1000000)⟩, ⟨areaIndex (2,7,8),false,(141197/1000000)⟩, ⟨areaIndex (2,6,8),false,(397469/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(91959/500000)⟩, ⟨areaIndex (0,4,8),false,(306059/500000)⟩, ⟨areaIndex (0,1,7),true,(144617/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 124,[18, 56, 15],⟨areaIndex (0,2,3),true,(733547/1000000)⟩⟩, .regular ⟨.polynomial 104,[28, 89, 43],⟨areaIndex (0,2,4),true,(610469/1000000)⟩⟩,
   .regular ⟨.polynomial 130,[29, 89, 765],⟨areaIndex (0,2,5),true,(554457/1000000)⟩⟩, .regular ⟨.polynomial 1,[794, 25, 757],⟨areaIndex (0,3,5),true,(123873/200000)⟩⟩,
   .regular ⟨.polynomial 64,[21, 797, 788],⟨areaIndex (3,6,7),false,(236883/1000000)⟩⟩, .regular ⟨.polynomial 131,[93, 31, 73],⟨areaIndex (0,4,9),true,(355437/500000)⟩⟩,
   .regular ⟨.polynomial 105,[790, 35, 95],⟨areaIndex (0,7,8),true,(66491/200000)⟩⟩, .regular ⟨.polynomial 3,[16, 56, 87],⟨areaIndex (2,3,4),true,(370931/500000)⟩⟩,
   .regular ⟨.polynomial 85,[23, 769, 83],⟨areaIndex (2,3,6),true,(52379/125000)⟩⟩, .regular ⟨.polynomial 112,[89, 14, 86],⟨areaIndex (3,4,7),true,(474001/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[764, 763, 30],⟨areaIndex (3,5,6),true,(126197/250000)⟩⟩, .regular ⟨.polynomial 4,[813, 792, 11, 672, 35],⟨areaIndex (0,1,9),true,(148007/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(148007/1000000)⟩, ⟨areaIndex (3,5,6),true,(126197/250000)⟩, ⟨areaIndex (3,4,7),true,(474001/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(52379/125000)⟩, ⟨areaIndex (2,3,4),true,(370931/500000)⟩, ⟨areaIndex (0,7,8),true,(66491/200000)⟩,
   ⟨areaIndex (0,4,9),true,(355437/500000)⟩, ⟨areaIndex (3,6,7),false,(236883/1000000)⟩, ⟨areaIndex (0,3,5),true,(123873/200000)⟩,
   ⟨areaIndex (0,2,5),true,(554457/1000000)⟩, ⟨areaIndex (0,2,4),true,(610469/1000000)⟩, ⟨areaIndex (0,2,3),true,(733547/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 87,[13, 796, 23, 805, 29],⟨areaIndex (0,1,6),true,(4319/40000)⟩⟩, .regular ⟨.polynomial 8,[31, 42, 809, 797, 29],⟨areaIndex (0,2,6),true,(21647/100000)⟩⟩,
   .regular ⟨.polynomial 10,[807, 795, 805, 40, 750],⟨areaIndex (0,6,8),true,(103503/1000000)⟩⟩, .regular ⟨.polynomial 13,[799, 796, 0, 797, 31],⟨areaIndex (0,6,9),true,(183553/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 775, 812, 780, 20],⟨areaIndex (0,2,7),true,(222457/1000000)⟩⟩, .regular ⟨.polynomial 106,[9, 776, 26, 781, 21],⟨areaIndex (2,3,7),true,(157877/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[109, 64, 67, 781, 21],⟨areaIndex (2,4,6),true,(37811/250000)⟩⟩, .regular ⟨.polynomial 88,[11, 772, 10, 99, 50],⟨areaIndex (2,3,8),true,(185007/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[10, 773, 100, 95, 51],⟨areaIndex (3,7,8),true,(102427/1000000)⟩⟩, .regular ⟨.polynomial 23,[86, 61, 19, 777, 13],⟨areaIndex (0,4,5),false,(107371/500000)⟩⟩,
   .regular ⟨.polynomial 89,[20, 772, 811, 71, 32],⟨areaIndex (2,4,5),true,(163089/1000000)⟩⟩, .regular ⟨.polynomial 71,[812, 77, 17, 773, 33],⟨areaIndex (4,5,9),true,(36767/250000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(36767/250000)⟩, ⟨areaIndex (2,4,5),true,(163089/1000000)⟩, ⟨areaIndex (0,4,5),false,(107371/500000)⟩,
   ⟨areaIndex (3,7,8),true,(102427/1000000)⟩, ⟨areaIndex (2,3,8),true,(185007/1000000)⟩, ⟨areaIndex (2,4,6),true,(37811/250000)⟩,
   ⟨areaIndex (2,3,7),true,(157877/1000000)⟩, ⟨areaIndex (0,2,7),true,(222457/1000000)⟩, ⟨areaIndex (0,6,9),true,(183553/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(103503/1000000)⟩, ⟨areaIndex (0,2,6),true,(21647/100000)⟩, ⟨areaIndex (0,1,6),true,(4319/40000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 114,[808, 70, 9, 785, 63],⟨areaIndex (6,7,8),true,(137023/1000000)⟩⟩, .regular ⟨.polynomial 115,[818, 95, 809, 70, 20],⟨areaIndex (0,4,6),true,(254007/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[819, 96, 810, 71, 64],⟨areaIndex (3,6,7),true,(173827/1000000)⟩⟩, .regular ⟨.polynomial 118,[820, 50, 811, 16, 22],⟨areaIndex (0,5,6),true,(7907/31250)⟩⟩,
   .regular ⟨.polynomial 25,[38, 753, 819, 77, 824],⟨areaIndex (3,4,8),false,(267/1600)⟩⟩, .regular ⟨.polynomial 27,[22, 35, 810, 788, 53],⟨areaIndex (7,8,9),true,(29999/200000)⟩⟩,
   .regular ⟨.polynomial 125,[821, 84, 811, 110, 40],⟨areaIndex (3,8,9),true,(18343/125000)⟩⟩, .regular ⟨.polynomial 116,[97, 784, 801, 11, 39],⟨areaIndex (1,3,8),true,(146177/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[12, 782, 81, 786, 35],⟨areaIndex (3,4,8),true,(96439/1000000)⟩⟩, .regular ⟨.polynomial 117,[82, 786, 79, 0, 35],⟨areaIndex (2,3,8),true,(23223/125000)⟩⟩,
   .regular ⟨.polynomial 126,[787, 836, 804, 33, 2, 20, 58],⟨areaIndex (1,3,6),true,(149373/1000000)⟩⟩, .regular ⟨.polynomial 33,[799, 826, 794, 93, 84, 91, 778],⟨areaIndex (4,7,8),true,(56127/200000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(56127/200000)⟩, ⟨areaIndex (1,3,6),true,(149373/1000000)⟩, ⟨areaIndex (2,3,8),true,(23223/125000)⟩,
   ⟨areaIndex (3,4,8),true,(96439/1000000)⟩, ⟨areaIndex (1,3,8),true,(146177/1000000)⟩, ⟨areaIndex (3,8,9),true,(18343/125000)⟩,
   ⟨areaIndex (7,8,9),true,(29999/200000)⟩, ⟨areaIndex (3,4,8),false,(267/1600)⟩, ⟨areaIndex (0,5,6),true,(7907/31250)⟩,
   ⟨areaIndex (3,6,7),true,(173827/1000000)⟩, ⟨areaIndex (0,4,6),true,(254007/1000000)⟩, ⟨areaIndex (6,7,8),true,(137023/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 73,[109, 827, 795, 32, 83, 92, 779],⟨areaIndex (5,7,8),true,(303023/1000000)⟩⟩, .regular ⟨.polynomial 91,[830, 99, 21, 5, 827, 807, 62],⟨areaIndex (3,6,9),true,(99187/250000)⟩⟩,
   .regular ⟨.polynomial 127,[794, 799, 74, 20, 27, 802, 69],⟨areaIndex (2,5,7),true,(15257/125000)⟩⟩, .regular ⟨.polynomial 128,[84, 798, 792, 803, 6, 800, 41],⟨areaIndex (2,3,7),true,(9937/62500)⟩⟩,
   .regular ⟨.polynomial 94,[29, 804, 803, 30, 31, 75, 696],⟨areaIndex (4,6,7),true,(39353/250000)⟩⟩, .regular ⟨.polynomial 133,[40, 791, 37, 90, 38, 8, 697],⟨areaIndex (0,4,8),true,(450317/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[31, 91, 805, 9, 33, 792, 698],⟨areaIndex (4,6,8),true,(155259/500000)⟩⟩, .regular ⟨.polynomial 107,[32, 91, 806, 86, 34, 19, 699],⟨areaIndex (4,6,9),true,(289057/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[21, 14, 794, 802, 93, 793, 47],⟨areaIndex (4,7,9),true,(60947/500000)⟩⟩, .regular ⟨.polynomial 40,[847, 70, 841],⟨areaIndex (1,2,8),true,(440897/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[47, 792, 777],⟨areaIndex (0,3,4),false,(814141/1000000)⟩⟩, .regular ⟨.polynomial 134,[48, 88, 777],⟨areaIndex (0,3,5),false,(109297/125000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(109297/125000)⟩, ⟨areaIndex (0,3,4),false,(814141/1000000)⟩, ⟨areaIndex (1,2,8),true,(440897/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(60947/500000)⟩, ⟨areaIndex (4,6,9),true,(289057/1000000)⟩, ⟨areaIndex (4,6,8),true,(155259/500000)⟩,
   ⟨areaIndex (0,4,8),true,(450317/1000000)⟩, ⟨areaIndex (4,6,7),true,(39353/250000)⟩, ⟨areaIndex (2,3,7),true,(9937/62500)⟩,
   ⟨areaIndex (2,5,7),true,(15257/125000)⟩, ⟨areaIndex (3,6,9),true,(99187/250000)⟩, ⟨areaIndex (5,7,8),true,(303023/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 77,[35, 841, 13],⟨areaIndex (0,1,3),true,(87587/250000)⟩⟩, .regular ⟨.polynomial 135,[795, 36, 23],⟨areaIndex (1,4,6),true,(95491/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[75, 35, 820],⟨areaIndex (0,1,6),false,(187/1250)⟩⟩, .regular ⟨.polynomial 41,[38, 36, 821],⟨areaIndex (0,1,8),true,(152239/500000)⟩⟩,
   .regular ⟨.polynomial 79,[77, 40, 833],⟨areaIndex (1,8,9),true,(15497/31250)⟩⟩, .regular ⟨.polynomial 110,[39, 27, 34],⟨areaIndex (0,2,4),true,(621721/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[40, 26, 817],⟨areaIndex (0,2,5),true,(281247/500000)⟩⟩, .regular ⟨.polynomial 97,[846, 13, 22],⟨areaIndex (0,3,4),true,(159939/250000)⟩⟩,
   .regular ⟨.polynomial 43,[849, 840, 29],⟨areaIndex (0,3,7),true,(359827/1000000)⟩⟩, .regular ⟨.polynomial 45,[792, 838, 76],⟨areaIndex (0,4,8),false,(304827/500000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 793, 839],⟨areaIndex (4,8,9),true,(132111/500000)⟩⟩, .regular ⟨.polynomial 47,[843, 44, 34],⟨areaIndex (0,7,8),true,(166763/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(166763/500000)⟩, ⟨areaIndex (4,8,9),true,(132111/500000)⟩, ⟨areaIndex (0,4,8),false,(304827/500000)⟩,
   ⟨areaIndex (0,3,7),true,(359827/1000000)⟩, ⟨areaIndex (0,3,4),true,(159939/250000)⟩, ⟨areaIndex (0,2,5),true,(281247/500000)⟩,
   ⟨areaIndex (0,2,4),true,(621721/1000000)⟩, ⟨areaIndex (1,8,9),true,(15497/31250)⟩, ⟨areaIndex (0,1,8),true,(152239/500000)⟩,
   ⟨areaIndex (0,1,6),false,(187/1250)⟩, ⟨areaIndex (1,4,6),true,(95491/1000000)⟩, ⟨areaIndex (0,1,3),true,(87587/250000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 99,[10, 830, 17],⟨areaIndex (1,4,8),true,(499009/1000000)⟩⟩, .regular ⟨.polynomial 50,[27, 110, 28],⟨areaIndex (2,3,4),true,(93149/125000)⟩⟩,
   .regular ⟨.polynomial 100,[22, 823, 35],⟨areaIndex (2,3,6),true,(425819/1000000)⟩⟩, .regular ⟨.polynomial 52,[827, 822, 27],⟨areaIndex (2,4,8),true,(93327/200000)⟩⟩,
   .regular ⟨.polynomial 101,[828, 822, 19],⟨areaIndex (2,4,9),true,(153947/500000)⟩⟩, .regular ⟨.polynomial 53,[26, 824, 28],⟨areaIndex (2,5,8),true,(518079/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[827, 825, 41],⟨areaIndex (2,6,8),true,(323023/1000000)⟩⟩, .regular ⟨.polynomial 111,[34, 820, 24],⟨areaIndex (3,4,6),true,(499957/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[35, 47, 32],⟨areaIndex (3,4,7),true,(479501/1000000)⟩⟩, .regular ⟨.polynomial 83,[36, 38, 10],⟨areaIndex (3,4,9),true,(101481/200000)⟩⟩,
   .support 57 ⟨areaIndex (0,2,8), areaIndex (0,8,9), areaIndex (0,2,9), (897/1000)⟩ [866, 91] ⟨areaIndex (0,2,9),true,(71093/500000)⟩, .regular ⟨.polynomial 129,[49],⟨areaIndex (0,1,5),false,(107371/500000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (0,1,5),false,(107371/500000)⟩, ⟨areaIndex (0,2,9),true,(71093/500000)⟩, ⟨areaIndex (3,4,9),true,(101481/200000)⟩,
   ⟨areaIndex (3,4,7),true,(479501/1000000)⟩, ⟨areaIndex (3,4,6),true,(499957/1000000)⟩, ⟨areaIndex (2,6,8),true,(323023/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(518079/1000000)⟩, ⟨areaIndex (2,4,9),true,(153947/500000)⟩, ⟨areaIndex (2,4,8),true,(93327/200000)⟩,
   ⟨areaIndex (2,3,6),true,(425819/1000000)⟩, ⟨areaIndex (2,3,4),true,(93149/125000)⟩, ⟨areaIndex (1,4,8),true,(499009/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 123,[10],⟨areaIndex (2,4,5),false,(31851/125000)⟩⟩, .regular ⟨.polynomial 123,[50],⟨areaIndex (2,3,4),false,(836911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,2, true⟩,[99, 844, 59, 61, 876, 98],⟨areaIndex (0,2,6),false,(71547/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[100, 845, 60, 62, 821, 17],⟨areaIndex (0,4,6),false,(343213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[819, 36, 19, 59, 819],⟨areaIndex (2,3,7),false,(122529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[101, 10, 62, 63, 866, 54, 827],⟨areaIndex (4,5,6),true,(51493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[102, 837, 18, 61, 867, 55, 828],⟨areaIndex (4,5,7),true,(125179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[96, 52, 863, 872, 30, 90],⟨areaIndex (0,1,6),true,(27213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,3, true⟩,[97, 53, 864, 873, 823, 3],⟨areaIndex (2,3,6),false,(517339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[98, 54, 865, 874, 823, 19, 845],⟨areaIndex (2,4,6),false,(268179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[99, 55, 866, 875, 106, 48, 89],⟨areaIndex (2,6,8),false,(198561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[100, 56, 867, 876, 36, 97],⟨areaIndex (3,4,6),false,(292113/500000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(292113/500000)⟩, ⟨areaIndex (2,6,8),false,(198561/500000)⟩, ⟨areaIndex (2,4,6),false,(268179/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(517339/1000000)⟩, ⟨areaIndex (0,1,6),true,(27213/250000)⟩, ⟨areaIndex (4,5,7),true,(125179/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(51493/500000)⟩, ⟨areaIndex (2,3,7),false,(122529/500000)⟩, ⟨areaIndex (0,4,6),false,(343213/1000000)⟩,
   ⟨areaIndex (0,2,6),false,(71547/250000)⟩, ⟨areaIndex (2,3,4),false,(836911/1000000)⟩, ⟨areaIndex (2,4,5),false,(31851/125000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[101, 57, 868, 877, 36, 97],⟨areaIndex (3,5,6),false,(78103/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[821, 47, 69, 878, 876, 866],⟨areaIndex (0,6,8),true,(12961/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,2,9, false⟩,[98, 45, 870, 60, 15, 21, 844],⟨areaIndex (2,6,9),true,(27307/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[103, 62, 1, 871, 70, 883],⟨areaIndex (0,2,6),true,(43363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[104, 63, 2, 872, 870, 869],⟨areaIndex (0,6,9),true,(36719/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[820, 56, 28, 57, 891, 832, 831],⟨areaIndex (0,2,8),false,(90609/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[16, 21, 854, 50, 853, 79, 12],⟨areaIndex (5,6,7),true,(8791/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[17, 58, 27, 57, 36, 87, 880],⟨areaIndex (0,5,8),true,(88117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[18, 59, 28, 58, 21, 828, 827],⟨areaIndex (0,8,9),false,(355221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[19, 60, 29, 59, 749, 849],⟨areaIndex (3,5,8),false,(89649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[20, 61, 30, 60, 857, 83, 16],⟨areaIndex (5,6,8),true,(20301/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, true⟩,[751, 849, 29, 61, 30, 816, 71],⟨areaIndex (4,8,9),false,(26187/62500)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(26187/62500)⟩, ⟨areaIndex (5,6,8),true,(20301/62500)⟩, ⟨areaIndex (3,5,8),false,(89649/500000)⟩,
   ⟨areaIndex (0,8,9),false,(355221/500000)⟩, ⟨areaIndex (0,5,8),true,(88117/200000)⟩, ⟨areaIndex (5,6,7),true,(8791/62500)⟩,
   ⟨areaIndex (0,2,8),false,(90609/125000)⟩, ⟨areaIndex (0,6,9),true,(36719/200000)⟩, ⟨areaIndex (0,2,6),true,(43363/200000)⟩,
   ⟨areaIndex (2,6,9),true,(27307/200000)⟩, ⟨areaIndex (0,6,8),true,(12961/125000)⟩, ⟨areaIndex (3,5,6),false,(78103/125000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[100, 60, 855, 860, 42, 892],⟨areaIndex (0,2,7),true,(28047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[101, 61, 856, 861, 840, 41, 888],⟨areaIndex (0,3,7),false,(2101/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[102, 62, 857, 862, 8, 56],⟨areaIndex (0,7,8),false,(200423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[103, 63, 858, 863, 25, 70],⟨areaIndex (3,4,7),false,(144981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[104, 64, 859, 864, 756, 856, 6],⟨areaIndex (3,5,7),false,(612367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[104, 64, 860, 62, 843, 890, 43],⟨areaIndex (0,4,7),false,(158761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[19, 77, 861, 863, 904, 22, 50],⟨areaIndex (0,1,7),true,(146237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,4, false⟩,[19, 60, 856, 70, 56, 27],⟨areaIndex (0,4,8),false,(303403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[20, 61, 857, 71, 42, 41],⟨areaIndex (2,3,8),true,(188913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,4, false⟩,[21, 62, 858, 72, 31, 86],⟨areaIndex (2,4,8),false,(135143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[22, 63, 859, 73, 25, 24],⟨areaIndex (2,6,8),false,(392279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,7, false⟩,[23, 64, 860, 74, 30, 871, 868],⟨areaIndex (2,7,8),false,(135441/1000000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(135441/1000000)⟩, ⟨areaIndex (2,6,8),false,(392279/1000000)⟩, ⟨areaIndex (2,4,8),false,(135143/250000)⟩,
   ⟨areaIndex (2,3,8),true,(188913/1000000)⟩, ⟨areaIndex (0,4,8),false,(303403/500000)⟩, ⟨areaIndex (0,1,7),true,(146237/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(158761/250000)⟩, ⟨areaIndex (3,5,7),false,(612367/1000000)⟩, ⟨areaIndex (3,4,7),false,(144981/250000)⟩,
   ⟨areaIndex (0,7,8),false,(200423/500000)⟩, ⟨areaIndex (0,3,7),false,(2101/5000)⟩, ⟨areaIndex (0,2,7),true,(28047/125000)⟩] ++ state67

theorem steps68_checked : replay facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[24, 65, 861, 75, 874, 43, 21],⟨areaIndex (2,8,9),true,(67197/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,7, true⟩,[25, 66, 862, 76, 40, 82],⟨areaIndex (3,7,8),true,(105023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,4,6, true⟩,[26, 67, 863, 77, 26],⟨areaIndex (4,6,8),false,(394787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, true⟩,[26, 16, 864, 865, 858, 39, 60],⟨areaIndex (0,1,8),false,(68941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[27, 17, 865, 866, 768, 875],⟨areaIndex (2,5,8),false,(623159/1000000)⟩⟩, .regular ⟨.polynomial 84,[33, 906, 78],⟨areaIndex (0,1,3),true,(14049/40000)⟩⟩,
   .regular ⟨.polynomial 63,[34, 28, 884],⟨areaIndex (0,1,8),true,(15277/50000)⟩⟩, .regular ⟨.polynomial 63,[3, 35, 885],⟨areaIndex (0,6,8),false,(142853/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[19, 59, 76],⟨areaIndex (0,2,3),true,(148639/200000)⟩⟩, .regular ⟨.polynomial 104,[29, 91, 98],⟨areaIndex (0,2,4),true,(311033/500000)⟩⟩,
   .regular ⟨.polynomial 130,[30, 90, 881],⟨areaIndex (0,2,5),true,(562839/1000000)⟩⟩, .regular ⟨.polynomial 1,[910, 27, 873],⟨areaIndex (0,3,5),true,(125317/200000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(125317/200000)⟩, ⟨areaIndex (0,2,5),true,(562839/1000000)⟩, ⟨areaIndex (0,2,4),true,(311033/500000)⟩,
   ⟨areaIndex (0,2,3),true,(148639/200000)⟩, ⟨areaIndex (0,6,8),false,(142853/1000000)⟩, ⟨areaIndex (0,1,8),true,(15277/50000)⟩,
   ⟨areaIndex (0,1,3),true,(14049/40000)⟩, ⟨areaIndex (2,5,8),false,(623159/1000000)⟩, ⟨areaIndex (0,1,8),false,(68941/200000)⟩,
   ⟨areaIndex (4,6,8),false,(394787/1000000)⟩, ⟨areaIndex (3,7,8),true,(105023/1000000)⟩, ⟨areaIndex (2,8,9),true,(67197/500000)⟩] ++ state68

theorem steps69_checked : replay facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step :=
  [.regular ⟨.polynomial 64,[22, 913, 904],⟨areaIndex (3,6,7),false,(1171/5000)⟩⟩, .regular ⟨.polynomial 131,[95, 32, 77],⟨areaIndex (0,4,9),true,(726659/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[94, 906, 31],⟨areaIndex (0,5,7),true,(12167/25000)⟩⟩, .regular ⟨.polynomial 105,[907, 37, 98],⟨areaIndex (0,7,8),true,(333711/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 60, 91],⟨areaIndex (2,3,4),true,(751987/1000000)⟩⟩, .regular ⟨.polynomial 112,[92, 15, 89],⟨areaIndex (3,4,7),true,(482097/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[880, 879, 31],⟨areaIndex (3,5,6),true,(15963/31250)⟩⟩, .regular ⟨.polynomial 4,[929, 908, 12, 56, 37],⟨areaIndex (0,1,9),true,(148971/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[14, 912, 25, 921, 30],⟨areaIndex (0,1,6),true,(110099/1000000)⟩⟩, .regular ⟨.polynomial 8,[32, 43, 925, 913, 30],⟨areaIndex (0,2,6),true,(109527/500000)⟩⟩,
   .regular ⟨.polynomial 10,[923, 911, 921, 41, 866],⟨areaIndex (0,6,8),true,(103693/1000000)⟩⟩, .regular ⟨.polynomial 10,[867, 15, 922, 42, 912],⟨areaIndex (0,3,6),false,(137413/1000000)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (0,3,6),false,(137413/1000000)⟩, ⟨areaIndex (0,6,8),true,(103693/1000000)⟩, ⟨areaIndex (0,2,6),true,(109527/500000)⟩,
   ⟨areaIndex (0,1,6),true,(110099/1000000)⟩, ⟨areaIndex (0,1,9),true,(148971/1000000)⟩, ⟨areaIndex (3,5,6),true,(15963/31250)⟩,
   ⟨areaIndex (3,4,7),true,(482097/1000000)⟩, ⟨areaIndex (2,3,4),true,(751987/1000000)⟩, ⟨areaIndex (0,7,8),true,(333711/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(12167/25000)⟩, ⟨areaIndex (0,4,9),true,(726659/1000000)⟩, ⟨areaIndex (3,6,7),false,(1171/5000)⟩] ++ state69

theorem steps70_checked : replay facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step :=
  [.regular ⟨.polynomial 13,[916, 913, 1, 914, 33],⟨areaIndex (0,6,9),true,(11567/62500)⟩⟩, .regular ⟨.polynomial 136,[935, 69, 15, 87, 43],⟨areaIndex (1,2,4),true,(219117/500000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 893, 930, 898, 28],⟨areaIndex (0,2,7),true,(45283/200000)⟩⟩, .regular ⟨.polynomial 137,[1, 894, 89, 899, 29],⟨areaIndex (1,2,7),true,(30249/200000)⟩⟩,
   .regular ⟨.polynomial 106,[11, 895, 31, 900, 30],⟨areaIndex (2,3,7),true,(10117/62500)⟩⟩, .regular ⟨.polynomial 132,[114, 70, 73, 900, 24],⟨areaIndex (2,4,6),true,(154179/1000000)⟩⟩,
   .regular ⟨.polynomial 138,[13, 892, 33, 894, 794],⟨areaIndex (3,4,8),true,(3859/40000)⟩⟩, .regular ⟨.polynomial 88,[14, 892, 76, 0, 55],⟨areaIndex (2,3,8),true,(190021/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[14, 893, 1, 113, 56],⟨areaIndex (3,7,8),true,(105447/1000000)⟩⟩, .regular ⟨.polynomial 23,[94, 68, 23, 897, 16],⟨areaIndex (0,4,5),false,(198937/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[24, 892, 931, 78, 38],⟨areaIndex (2,4,5),true,(33371/200000)⟩⟩, .regular ⟨.polynomial 71,[932, 84, 21, 893, 39],⟨areaIndex (4,5,9),true,(151863/1000000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(151863/1000000)⟩, ⟨areaIndex (2,4,5),true,(33371/200000)⟩, ⟨areaIndex (0,4,5),false,(198937/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(105447/1000000)⟩, ⟨areaIndex (2,3,8),true,(190021/1000000)⟩, ⟨areaIndex (3,4,8),true,(3859/40000)⟩,
   ⟨areaIndex (2,4,6),true,(154179/1000000)⟩, ⟨areaIndex (2,3,7),true,(10117/62500)⟩, ⟨areaIndex (1,2,7),true,(30249/200000)⟩,
   ⟨areaIndex (0,2,7),true,(45283/200000)⟩, ⟨areaIndex (1,2,4),true,(219117/500000)⟩, ⟨areaIndex (0,6,9),true,(11567/62500)⟩] ++ state70

theorem steps71_checked : replay facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step :=
  [.regular ⟨.polynomial 114,[928, 77, 13, 905, 69],⟨areaIndex (6,7,8),true,(69333/500000)⟩⟩, .regular ⟨.polynomial 115,[938, 104, 929, 77, 24],⟨areaIndex (0,4,6),true,(130519/500000)⟩⟩,
   .regular ⟨.polynomial 115,[939, 105, 930, 78, 70],⟨areaIndex (3,6,7),true,(89063/500000)⟩⟩, .regular ⟨.polynomial 118,[940, 56, 931, 20, 26],⟨areaIndex (0,5,6),true,(258697/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 39, 929, 907, 58],⟨areaIndex (7,8,9),true,(15091/100000)⟩⟩, .regular ⟨.polynomial 125,[940, 90, 930, 10, 45],⟨areaIndex (3,8,9),true,(9427/62500)⟩⟩,
   .regular ⟨.polynomial 116,[104, 903, 920, 10, 43],⟨areaIndex (1,3,8),true,(5983/40000)⟩⟩, .regular ⟨.polynomial 119,[11, 901, 87, 905, 38],⟨areaIndex (3,4,8),true,(97999/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[88, 905, 85, 0, 41],⟨areaIndex (2,3,8),true,(19011/100000)⟩⟩, .regular ⟨.polynomial 139,[938, 94, 934, 9, 888],⟨areaIndex (5,8,9),true,(41013/125000)⟩⟩,
   .regular ⟨.polynomial 126,[907, 956, 924, 37, 3, 24, 64],⟨areaIndex (1,3,6),true,(152483/1000000)⟩⟩, .regular ⟨.polynomial 33,[919, 946, 914, 99, 91, 98, 898],⟨areaIndex (4,7,8),true,(71329/250000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(71329/250000)⟩, ⟨areaIndex (1,3,6),true,(152483/1000000)⟩, ⟨areaIndex (5,8,9),true,(41013/125000)⟩,
   ⟨areaIndex (2,3,8),true,(19011/100000)⟩, ⟨areaIndex (3,4,8),true,(97999/1000000)⟩, ⟨areaIndex (1,3,8),true,(5983/40000)⟩,
   ⟨areaIndex (3,8,9),true,(9427/62500)⟩, ⟨areaIndex (7,8,9),true,(15091/100000)⟩, ⟨areaIndex (0,5,6),true,(258697/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(89063/500000)⟩, ⟨areaIndex (0,4,6),true,(130519/500000)⟩, ⟨areaIndex (6,7,8),true,(69333/500000)⟩] ++ state71

theorem steps72_checked : replay facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step :=
  [.regular ⟨.polynomial 73,[117, 947, 915, 36, 90, 99, 899],⟨areaIndex (5,7,8),true,(77369/250000)⟩⟩, .regular ⟨.polynomial 91,[950, 104, 24, 6, 947, 927, 45],⟨areaIndex (3,6,9),true,(200669/500000)⟩⟩,
   .regular ⟨.polynomial 127,[914, 919, 80, 21, 31, 922, 74],⟨areaIndex (2,5,7),true,(31163/250000)⟩⟩, .regular ⟨.polynomial 128,[91, 918, 912, 923, 7, 920, 48],⟨areaIndex (2,3,7),true,(10173/62500)⟩⟩,
   .regular ⟨.polynomial 94,[33, 924, 923, 34, 97, 81, 816],⟨areaIndex (4,6,7),true,(80289/500000)⟩⟩, .regular ⟨.polynomial 133,[44, 911, 41, 97, 42, 9, 817],⟨areaIndex (0,4,8),true,(459383/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[35, 98, 925, 10, 99, 912, 818],⟨areaIndex (4,6,8),true,(63303/200000)⟩⟩, .regular ⟨.polynomial 107,[36, 98, 926, 93, 100, 19, 819],⟨areaIndex (4,6,9),true,(296727/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[966, 19, 118, 948, 49, 925, 74],⟨areaIndex (1,6,7),true,(113557/1000000)⟩⟩, .regular ⟨.polynomial 108,[22, 16, 915, 923, 101, 914, 52],⟨areaIndex (4,7,9),true,(61963/500000)⟩⟩,
   .regular ⟨.polynomial 40,[968, 54, 962],⟨areaIndex (1,2,8),true,(88459/200000)⟩⟩, .regular ⟨.polynomial 121,[53, 913, 898],⟨areaIndex (0,3,4),false,(809279/1000000)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(809279/1000000)⟩, ⟨areaIndex (1,2,8),true,(88459/200000)⟩, ⟨areaIndex (4,7,9),true,(61963/500000)⟩,
   ⟨areaIndex (1,6,7),true,(113557/1000000)⟩, ⟨areaIndex (4,6,9),true,(296727/1000000)⟩, ⟨areaIndex (4,6,8),true,(63303/200000)⟩,
   ⟨areaIndex (0,4,8),true,(459383/1000000)⟩, ⟨areaIndex (4,6,7),true,(80289/500000)⟩, ⟨areaIndex (2,3,7),true,(10173/62500)⟩,
   ⟨areaIndex (2,5,7),true,(31163/250000)⟩, ⟨areaIndex (3,6,9),true,(200669/500000)⟩, ⟨areaIndex (5,7,8),true,(77369/250000)⟩] ++ state72

theorem steps73_checked : replay facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step :=
  [.regular ⟨.polynomial 134,[54, 96, 898],⟨areaIndex (0,3,5),false,(170261/200000)⟩⟩, .regular ⟨.polynomial 77,[40, 962, 14],⟨areaIndex (0,1,3),true,(177791/500000)⟩⟩,
   .regular ⟨.polynomial 135,[916, 41, 24],⟨areaIndex (1,4,6),true,(52323/500000)⟩⟩, .regular ⟨.polynomial 140,[99, 42, 23],⟨areaIndex (1,5,6),true,(77027/500000)⟩⟩,
   .regular ⟨.polynomial 141,[100, 69, 49],⟨areaIndex (1,5,7),true,(16727/40000)⟩⟩, .regular ⟨.polynomial 41,[61, 42, 943],⟨areaIndex (0,1,6),false,(37003/250000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 43, 944],⟨areaIndex (0,1,8),true,(38349/125000)⟩⟩, .regular ⟨.polynomial 79,[63, 47, 956],⟨areaIndex (1,8,9),true,(249133/500000)⟩⟩,
   .regular ⟨.polynomial 110,[46, 30, 38],⟨areaIndex (0,2,4),true,(634271/1000000)⟩⟩, .regular ⟨.polynomial 122,[47, 29, 940],⟨areaIndex (0,2,5),true,(570751/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[969, 16, 26],⟨areaIndex (0,3,4),true,(325191/500000)⟩⟩, .regular ⟨.polynomial 142,[47, 31, 52],⟨areaIndex (0,3,5),true,(6321/10000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(6321/10000)⟩, ⟨areaIndex (0,3,4),true,(325191/500000)⟩, ⟨areaIndex (0,2,5),true,(570751/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(634271/1000000)⟩, ⟨areaIndex (1,8,9),true,(249133/500000)⟩, ⟨areaIndex (0,1,8),true,(38349/125000)⟩,
   ⟨areaIndex (0,1,6),false,(37003/250000)⟩, ⟨areaIndex (1,5,7),true,(16727/40000)⟩, ⟨areaIndex (1,5,6),true,(77027/500000)⟩,
   ⟨areaIndex (1,4,6),true,(52323/500000)⟩, ⟨areaIndex (0,1,3),true,(177791/500000)⟩, ⟨areaIndex (0,3,5),false,(170261/200000)⟩] ++ state73

theorem steps74_checked : replay facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step :=
  [.regular ⟨.polynomial 43,[973, 964, 33],⟨areaIndex (0,3,7),true,(182063/500000)⟩⟩, .regular ⟨.polynomial 45,[916, 962, 85],⟨areaIndex (0,4,8),false,(605087/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 917, 963],⟨areaIndex (4,8,9),true,(34161/125000)⟩⟩, .regular ⟨.polynomial 47,[967, 52, 38],⟨areaIndex (0,7,8),true,(335359/1000000)⟩⟩,
   .regular ⟨.polynomial 143,[29, 12, 57],⟨areaIndex (1,3,5),true,(817353/1000000)⟩⟩, .regular ⟨.polynomial 99,[14, 955, 22],⟨areaIndex (1,4,8),true,(514161/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[33, 122, 34],⟨areaIndex (2,3,4),true,(94343/125000)⟩⟩, .regular ⟨.polynomial 100,[27, 948, 40],⟨areaIndex (2,3,6),true,(216947/500000)⟩⟩,
   .regular ⟨.polynomial 52,[952, 947, 32],⟨areaIndex (2,4,8),true,(117829/250000)⟩⟩, .regular ⟨.polynomial 101,[953, 947, 23],⟨areaIndex (2,4,9),true,(154963/500000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 949, 33],⟨areaIndex (2,5,8),true,(65891/125000)⟩⟩, .regular ⟨.polynomial 102,[32, 949, 940],⟨areaIndex (2,5,9),true,(77663/250000)⟩⟩]

def state75 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(77663/250000)⟩, ⟨areaIndex (2,5,8),true,(65891/125000)⟩, ⟨areaIndex (2,4,9),true,(154963/500000)⟩,
   ⟨areaIndex (2,4,8),true,(117829/250000)⟩, ⟨areaIndex (2,3,6),true,(216947/500000)⟩, ⟨areaIndex (2,3,4),true,(94343/125000)⟩,
   ⟨areaIndex (1,4,8),true,(514161/1000000)⟩, ⟨areaIndex (1,3,5),true,(817353/1000000)⟩, ⟨areaIndex (0,7,8),true,(335359/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(34161/125000)⟩, ⟨areaIndex (0,4,8),false,(605087/1000000)⟩, ⟨areaIndex (0,3,7),true,(182063/500000)⟩] ++ state74

theorem steps75_checked : replay facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step :=
  [.regular ⟨.polynomial 54,[953, 951, 47],⟨areaIndex (2,6,8),true,(162333/500000)⟩⟩, .regular ⟨.polynomial 111,[41, 946, 30],⟨areaIndex (3,4,6),true,(253757/500000)⟩⟩,
   .regular ⟨.polynomial 103,[42, 53, 38],⟨areaIndex (3,4,7),true,(244381/500000)⟩⟩, .regular ⟨.polynomial 83,[43, 45, 12],⟨areaIndex (3,4,9),true,(522119/1000000)⟩⟩,
   .support 57 ⟨areaIndex (0,2,8), areaIndex (0,8,9), areaIndex (0,2,9), (897/1000)⟩ [992, 103] ⟨areaIndex (0,2,9),true,(72169/500000)⟩, .regular ⟨.polynomial 129,[55],⟨areaIndex (0,1,5),false,(198937/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[55],⟨areaIndex (2,3,4),false,(166629/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,4, false⟩,[87, 969, 68, 70, 945, 17],⟨areaIndex (0,4,6),false,(169991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,3, true⟩,[943, 40, 19, 65, 943],⟨areaIndex (2,3,7),false,(236801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[111, 8, 70, 71, 990, 58, 951],⟨areaIndex (4,5,6),true,(25891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[112, 961, 18, 67, 991, 59, 952],⟨areaIndex (4,5,7),true,(1987/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,1, false⟩,[105, 56, 987, 996, 33, 100],⟨areaIndex (0,1,6),true,(13883/125000)⟩⟩]

def state76 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(13883/125000)⟩, ⟨areaIndex (4,5,7),true,(1987/15625)⟩, ⟨areaIndex (4,5,6),true,(25891/250000)⟩,
   ⟨areaIndex (2,3,7),false,(236801/1000000)⟩, ⟨areaIndex (0,4,6),false,(169991/500000)⟩, ⟨areaIndex (2,3,4),false,(166629/200000)⟩,
   ⟨areaIndex (0,1,5),false,(198937/1000000)⟩, ⟨areaIndex (0,2,9),true,(72169/500000)⟩, ⟨areaIndex (3,4,9),true,(522119/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(244381/500000)⟩, ⟨areaIndex (3,4,6),true,(253757/500000)⟩, ⟨areaIndex (2,6,8),true,(162333/500000)⟩] ++ state75

theorem steps76_checked : replay facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,1,5, true⟩,[106, 57, 988, 997, 6, 19, 31],⟨areaIndex (1,5,6),true,(40643/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,3, true⟩,[107, 58, 989, 998, 948, 4],⟨areaIndex (2,3,6),false,(128383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,2,4, true⟩,[108, 59, 990, 999, 948, 19, 970],⟨areaIndex (2,4,6),false,(262619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,2,8, true⟩,[109, 60, 991, 1000, 117, 54, 99],⟨areaIndex (2,6,8),false,(391911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[110, 61, 992, 1001, 40, 108],⟨areaIndex (3,4,6),false,(289703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,5, true⟩,[111, 62, 993, 1002, 40, 108],⟨areaIndex (3,5,6),false,(610009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[946, 52, 77, 1003, 1001, 991],⟨areaIndex (0,6,8),true,(103867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,2,9, false⟩,[109, 50, 995, 65, 14, 21, 969],⟨areaIndex (2,6,9),true,(137749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,0,2, false⟩,[113, 67, 1, 996, 77, 1008],⟨areaIndex (0,2,6),true,(109841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,8), 6,0,9, false⟩,[114, 68, 2, 997, 995, 994],⟨areaIndex (0,6,9),true,(23139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,1,2, false⟩,[115, 69, 3, 998, 1016, 78, 47],⟨areaIndex (1,2,6),true,(47283/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[946, 63, 29, 64, 1017, 958, 957],⟨areaIndex (0,2,8),false,(90399/125000)⟩⟩]

def state77 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(90399/125000)⟩, ⟨areaIndex (1,2,6),true,(47283/250000)⟩, ⟨areaIndex (0,6,9),true,(23139/125000)⟩,
   ⟨areaIndex (0,2,6),true,(109841/500000)⟩, ⟨areaIndex (2,6,9),true,(137749/1000000)⟩, ⟨areaIndex (0,6,8),true,(103867/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(610009/1000000)⟩, ⟨areaIndex (3,4,6),false,(289703/500000)⟩, ⟨areaIndex (2,6,8),false,(391911/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(262619/1000000)⟩, ⟨areaIndex (2,3,6),false,(128383/250000)⟩, ⟨areaIndex (1,5,6),true,(40643/250000)⟩] ++ state76

theorem steps77_checked : replay facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[17, 21, 980, 56, 979, 89, 14],⟨areaIndex (5,6,7),true,(70851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[18, 65, 28, 64, 39, 37, 1006],⟨areaIndex (0,5,8),true,(56771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[19, 66, 29, 65, 981, 91, 16],⟨areaIndex (5,6,8),true,(331771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[875, 973, 28, 66, 20, 76],⟨areaIndex (2,4,8),false,(107623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[0, 64, 979, 984, 43, 1016],⟨areaIndex (0,2,7),true,(229559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[1, 65, 980, 985, 964, 42, 1012],⟨areaIndex (0,3,7),false,(82579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,8, false⟩,[2, 66, 981, 986, 6, 60],⟨areaIndex (0,7,8),false,(393827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 67, 982, 987, 36, 70],⟨areaIndex (2,3,7),true,(81647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[16, 79, 983, 985, 1026, 20, 49],⟨areaIndex (0,1,7),true,(148019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,0,4, false⟩,[16, 62, 978, 73, 57, 25],⟨areaIndex (0,4,8),false,(600007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[17, 63, 979, 74, 39, 38],⟨areaIndex (2,3,8),true,(19453/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,6, false⟩,[18, 64, 980, 75, 21, 20],⟨areaIndex (2,6,8),false,(386401/1000000)⟩⟩]

def state78 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(386401/1000000)⟩, ⟨areaIndex (2,3,8),true,(19453/100000)⟩, ⟨areaIndex (0,4,8),false,(600007/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(148019/1000000)⟩, ⟨areaIndex (2,3,7),true,(81647/500000)⟩, ⟨areaIndex (0,7,8),false,(393827/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(82579/200000)⟩, ⟨areaIndex (0,2,7),true,(229559/1000000)⟩, ⟨areaIndex (2,4,8),false,(107623/200000)⟩,
   ⟨areaIndex (5,6,8),true,(331771/1000000)⟩, ⟨areaIndex (0,5,8),true,(56771/125000)⟩, ⟨areaIndex (5,6,7),true,(70851/500000)⟩] ++ state77

theorem steps78_checked : replay facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[19, 65, 981, 76, 994, 38, 16],⟨areaIndex (2,8,9),true,(135387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,7, true⟩,[20, 66, 982, 77, 34, 82],⟨areaIndex (3,7,8),true,(54289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, true⟩,[21, 67, 983, 78, 34, 72],⟨areaIndex (3,8,9),true,(75843/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, true⟩,[21, 12, 984, 985, 978, 33, 57],⟨areaIndex (0,1,8),false,(340381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[22, 13, 985, 986, 33, 89, 94],⟨areaIndex (2,4,8),false,(106033/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[23, 14, 986, 987, 889, 996],⟨areaIndex (2,5,8),false,(123253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[24, 15, 987, 988, 25, 32],⟨areaIndex (4,6,8),false,(386949/1000000)⟩⟩, .regular ⟨.polynomial 84,[31, 1028, 80],⟨areaIndex (0,1,3),true,(356547/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[32, 25, 1006],⟨areaIndex (0,1,8),true,(307931/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 26, 1007],⟨areaIndex (0,1,6),false,(71757/500000)⟩⟩,
   .regular ⟨.polynomial 124,[17, 57, 14],⟨areaIndex (0,2,3),true,(756979/1000000)⟩⟩, .regular ⟨.polynomial 104,[26, 93, 101],⟨areaIndex (0,2,4),true,(634899/1000000)⟩⟩]

def state79 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(634899/1000000)⟩, ⟨areaIndex (0,2,3),true,(756979/1000000)⟩, ⟨areaIndex (0,1,6),false,(71757/500000)⟩,
   ⟨areaIndex (0,1,8),true,(307931/1000000)⟩, ⟨areaIndex (0,1,3),true,(356547/1000000)⟩, ⟨areaIndex (4,6,8),false,(386949/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(123253/200000)⟩, ⟨areaIndex (2,4,8),false,(106033/200000)⟩, ⟨areaIndex (0,1,8),false,(340381/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(75843/500000)⟩, ⟨areaIndex (3,7,8),true,(54289/500000)⟩, ⟨areaIndex (2,8,9),true,(135387/1000000)⟩] ++ state78

theorem steps79_checked : replay facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step :=
  [.regular ⟨.polynomial 130,[27, 92, 1003],⟨areaIndex (0,2,5),true,(571379/1000000)⟩⟩, .regular ⟨.polynomial 1,[1032, 23, 995],⟨areaIndex (0,3,5),true,(80021/125000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 1035, 1026],⟨areaIndex (3,6,7),false,(45379/200000)⟩⟩, .regular ⟨.polynomial 131,[97, 29, 79],⟨areaIndex (0,4,9),true,(742877/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[1028, 33, 99],⟨areaIndex (0,7,8),true,(335533/1000000)⟩⟩, .regular ⟨.polynomial 144,[30, 40, 1008],⟨areaIndex (1,2,5),true,(13897/31250)⟩⟩,
   .regular ⟨.polynomial 3,[19, 57, 94],⟨areaIndex (2,3,4),true,(152769/200000)⟩⟩, .regular ⟨.polynomial 85,[23, 1008, 100],⟨areaIndex (2,3,6),true,(21721/50000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 1012, 1007],⟨areaIndex (4,7,8),false,(68833/200000)⟩⟩, .regular ⟨.polynomial 112,[97, 19, 93],⟨areaIndex (3,4,7),true,(491893/1000000)⟩⟩,
   .regular ⟨.polynomial 145,[98, 19, 67],⟨areaIndex (3,4,9),true,(522973/1000000)⟩⟩, .regular ⟨.polynomial 86,[1005, 1004, 32],⟨areaIndex (3,5,6),true,(517771/1000000)⟩⟩]

def state80 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(517771/1000000)⟩, ⟨areaIndex (3,4,9),true,(522973/1000000)⟩, ⟨areaIndex (3,4,7),true,(491893/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(68833/200000)⟩, ⟨areaIndex (2,3,6),true,(21721/50000)⟩, ⟨areaIndex (2,3,4),true,(152769/200000)⟩,
   ⟨areaIndex (1,2,5),true,(13897/31250)⟩, ⟨areaIndex (0,7,8),true,(335533/1000000)⟩, ⟨areaIndex (0,4,9),true,(742877/1000000)⟩,
   ⟨areaIndex (3,6,7),false,(45379/200000)⟩, ⟨areaIndex (0,3,5),true,(80021/125000)⟩, ⟨areaIndex (0,2,5),true,(571379/1000000)⟩] ++ state79

theorem steps80_checked : replay facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step :=
  [.regular ⟨.polynomial 146,[1006, 21, 98],⟨areaIndex (3,5,9),true,(57279/100000)⟩⟩, .regular ⟨.polynomial 87,[17, 1037, 28, 1046, 31],⟨areaIndex (0,1,6),true,(113647/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1047, 1035, 1045, 40, 990],⟨areaIndex (0,6,8),true,(1623/15625)⟩⟩, .regular ⟨.polynomial 13,[1039, 1036, 0, 1037, 32],⟨areaIndex (0,6,9),true,(47103/250000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 1015, 1052, 1020, 23],⟨areaIndex (0,2,7),true,(233111/1000000)⟩⟩, .regular ⟨.polynomial 147,[11, 68, 90, 114, 23],⟨areaIndex (1,2,4),true,(459859/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[0, 1017, 91, 1022, 25],⟨areaIndex (1,2,7),true,(158253/1000000)⟩⟩, .regular ⟨.polynomial 106,[12, 1018, 32, 1023, 26],⟨areaIndex (2,3,7),true,(33623/200000)⟩⟩,
   .regular ⟨.polynomial 132,[117, 67, 71, 1023, 26],⟨areaIndex (2,4,6),true,(159029/1000000)⟩⟩, .regular ⟨.polynomial 138,[14, 1015, 34, 1017, 917],⟨areaIndex (3,4,8),true,(98267/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[15, 1015, 14, 0, 53],⟨areaIndex (2,3,8),true,(196281/1000000)⟩⟩, .regular ⟨.polynomial 113,[13, 1016, 1, 116, 54],⟨areaIndex (3,7,8),true,(109163/1000000)⟩⟩]

def state81 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(109163/1000000)⟩, ⟨areaIndex (2,3,8),true,(196281/1000000)⟩, ⟨areaIndex (3,4,8),true,(98267/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(159029/1000000)⟩, ⟨areaIndex (2,3,7),true,(33623/200000)⟩, ⟨areaIndex (1,2,7),true,(158253/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(459859/1000000)⟩, ⟨areaIndex (0,2,7),true,(233111/1000000)⟩, ⟨areaIndex (0,6,9),true,(47103/250000)⟩,
   ⟨areaIndex (0,6,8),true,(1623/15625)⟩, ⟨areaIndex (0,1,6),true,(113647/1000000)⟩, ⟨areaIndex (3,5,9),true,(57279/100000)⟩] ++ state80

theorem steps81_checked : replay facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step :=
  [.regular ⟨.polynomial 89,[24, 1014, 1053, 75, 38],⟨areaIndex (2,4,5),true,(171461/1000000)⟩⟩, .regular ⟨.polynomial 71,[1054, 82, 21, 1015, 39],⟨areaIndex (4,5,9),true,(157503/1000000)⟩⟩,
   .regular ⟨.polynomial 148,[1029, 13, 74, 14, 922],⟨areaIndex (5,6,9),true,(23607/100000)⟩⟩, .regular ⟨.polynomial 149,[1051, 1037, 12, 102, 29],⟨areaIndex (6,7,8),true,(28491/200000)⟩⟩,
   .regular ⟨.polynomial 115,[1061, 107, 1052, 74, 25],⟨areaIndex (0,4,6),true,(136919/500000)⟩⟩, .regular ⟨.polynomial 115,[1062, 108, 1053, 75, 69],⟨areaIndex (3,6,7),true,(5711/31250)⟩⟩,
   .regular ⟨.polynomial 118,[1063, 53, 1054, 18, 27],⟨areaIndex (0,5,6),true,(54061/200000)⟩⟩, .regular ⟨.polynomial 27,[26, 42, 1052, 1030, 55],⟨areaIndex (7,8,9),true,(7603/50000)⟩⟩,
   .regular ⟨.polynomial 125,[1063, 89, 1053, 10, 46],⟨areaIndex (3,8,9),true,(156019/1000000)⟩⟩, .regular ⟨.polynomial 116,[106, 1026, 1043, 10, 45],⟨areaIndex (1,3,8),true,(76847/500000)⟩⟩,
   .regular ⟨.polynomial 119,[11, 1024, 85, 1028, 40],⟨areaIndex (3,4,8),true,(50373/500000)⟩⟩, .regular ⟨.polynomial 117,[86, 1028, 82, 0, 40],⟨areaIndex (2,3,8),true,(98903/500000)⟩⟩]

def state82 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(98903/500000)⟩, ⟨areaIndex (3,4,8),true,(50373/500000)⟩, ⟨areaIndex (1,3,8),true,(76847/500000)⟩,
   ⟨areaIndex (3,8,9),true,(156019/1000000)⟩, ⟨areaIndex (7,8,9),true,(7603/50000)⟩, ⟨areaIndex (0,5,6),true,(54061/200000)⟩,
   ⟨areaIndex (3,6,7),true,(5711/31250)⟩, ⟨areaIndex (0,4,6),true,(136919/500000)⟩, ⟨areaIndex (6,7,8),true,(28491/200000)⟩,
   ⟨areaIndex (5,6,9),true,(23607/100000)⟩, ⟨areaIndex (4,5,9),true,(157503/1000000)⟩, ⟨areaIndex (2,4,5),true,(171461/1000000)⟩] ++ state81

theorem steps82_checked : replay facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step :=
  [.regular ⟨.polynomial 33,[1040, 1067, 1035, 97, 87, 95, 1019],⟨areaIndex (4,7,8),true,(58199/200000)⟩⟩, .regular ⟨.polynomial 73,[118, 1068, 1036, 35, 86, 96, 1020],⟨areaIndex (5,7,8),true,(317969/1000000)⟩⟩,
   .regular ⟨.polynomial 150,[1042, 23, 1037, 9, 89, 1062, 29],⟨areaIndex (0,2,6),true,(229423/1000000)⟩⟩, .regular ⟨.polynomial 151,[1032, 54, 1049, 98, 5, 1063, 56],⟨areaIndex (1,3,6),true,(78617/500000)⟩⟩,
   .regular ⟨.polynomial 152,[1008, 64, 90, 43, 1060, 118, 1061],⟨areaIndex (1,2,4),false,(732543/1000000)⟩⟩, .regular ⟨.polynomial 91,[1074, 105, 25, 7, 1071, 1051, 49],⟨areaIndex (3,6,9),true,(410829/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[1038, 1043, 80, 22, 30, 1046, 73],⟨areaIndex (2,5,7),true,(128083/1000000)⟩⟩, .regular ⟨.polynomial 128,[89, 1042, 1036, 1047, 8, 1044, 48],⟨areaIndex (2,3,7),true,(84271/500000)⟩⟩,
   .regular ⟨.polynomial 94,[32, 1048, 1047, 34, 36, 81, 940],⟨areaIndex (4,6,7),true,(32887/200000)⟩⟩, .regular ⟨.polynomial 133,[46, 1035, 43, 96, 44, 10, 941],⟨areaIndex (0,4,8),true,(236871/500000)⟩⟩,
   .regular ⟨.polynomial 95,[34, 97, 1049, 11, 38, 1036, 942],⟨areaIndex (4,6,8),true,(323929/1000000)⟩⟩, .regular ⟨.polynomial 107,[35, 97, 1050, 36, 39, 21, 943],⟨areaIndex (4,6,9),true,(152993/500000)⟩⟩]

def state83 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(152993/500000)⟩, ⟨areaIndex (4,6,8),true,(323929/1000000)⟩, ⟨areaIndex (0,4,8),true,(236871/500000)⟩,
   ⟨areaIndex (4,6,7),true,(32887/200000)⟩, ⟨areaIndex (2,3,7),true,(84271/500000)⟩, ⟨areaIndex (2,5,7),true,(128083/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(410829/1000000)⟩, ⟨areaIndex (1,2,4),false,(732543/1000000)⟩, ⟨areaIndex (1,3,6),true,(78617/500000)⟩,
   ⟨areaIndex (0,2,6),true,(229423/1000000)⟩, ⟨areaIndex (5,7,8),true,(317969/1000000)⟩, ⟨areaIndex (4,7,8),true,(58199/200000)⟩] ++ state82

theorem steps83_checked : replay facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step :=
  [.regular ⟨.polynomial 108,[23, 16, 1038, 1046, 99, 1037, 54],⟨areaIndex (4,7,9),true,(127467/1000000)⟩⟩, .regular ⟨.polynomial 153,[1037, 53, 1032],⟨areaIndex (1,2,3),false,(130509/200000)⟩⟩,
   .regular ⟨.polynomial 154,[1038, 53, 74],⟨areaIndex (1,2,8),false,(149253/250000)⟩⟩, .regular ⟨.polynomial 40,[1093, 59, 1087],⟨areaIndex (1,2,8),true,(446619/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[56, 1038, 1023],⟨areaIndex (0,3,4),false,(803957/1000000)⟩⟩, .regular ⟨.polynomial 77,[39, 1086, 13],⟨areaIndex (0,1,3),true,(363881/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[1040, 40, 25],⟨areaIndex (1,4,6),true,(60497/500000)⟩⟩, .regular ⟨.polynomial 140,[97, 41, 24],⟨areaIndex (1,5,6),true,(37003/200000)⟩⟩,
   .regular ⟨.polynomial 41,[42, 41, 1066],⟨areaIndex (0,1,8),true,(310519/1000000)⟩⟩, .regular ⟨.polynomial 155,[40, 116, 13],⟨areaIndex (0,2,3),true,(765779/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[19, 29, 37],⟨areaIndex (0,2,4),true,(66229/100000)⟩⟩, .regular ⟨.polynomial 122,[20, 28, 1062],⟨areaIndex (0,2,5),true,(74091/125000)⟩⟩]

def state84 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(74091/125000)⟩, ⟨areaIndex (0,2,4),true,(66229/100000)⟩, ⟨areaIndex (0,2,3),true,(765779/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(310519/1000000)⟩, ⟨areaIndex (1,5,6),true,(37003/200000)⟩, ⟨areaIndex (1,4,6),true,(60497/500000)⟩,
   ⟨areaIndex (0,1,3),true,(363881/1000000)⟩, ⟨areaIndex (0,3,4),false,(803957/1000000)⟩, ⟨areaIndex (1,2,8),true,(446619/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(149253/250000)⟩, ⟨areaIndex (1,2,3),false,(130509/200000)⟩, ⟨areaIndex (4,7,9),true,(127467/1000000)⟩] ++ state83

theorem steps84_checked : replay facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step :=
  [.regular ⟨.polynomial 97,[1091, 14, 25],⟨areaIndex (0,3,4),true,(20859/31250)⟩⟩, .regular ⟨.polynomial 43,[1094, 1085, 31],⟨areaIndex (0,3,7),true,(23047/62500)⟩⟩,
   .regular ⟨.polynomial 44,[33, 1086, 17],⟨areaIndex (0,4,7),true,(531273/1000000)⟩⟩, .regular ⟨.polynomial 156,[34, 47, 15],⟨areaIndex (0,4,9),true,(192059/250000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 1039, 1085],⟨areaIndex (4,8,9),true,(287647/1000000)⟩⟩, .regular ⟨.polynomial 82,[34, 1089, 88],⟨areaIndex (0,5,7),true,(505007/1000000)⟩⟩,
   .regular ⟨.polynomial 157,[35, 50, 39],⟨areaIndex (0,5,9),true,(694787/1000000)⟩⟩, .regular ⟨.polynomial 47,[1091, 52, 39],⟨areaIndex (0,7,8),true,(339327/1000000)⟩⟩,
   .regular ⟨.polynomial 158,[93, 12, 1071],⟨areaIndex (1,2,5),true,(467147/1000000)⟩⟩, .regular ⟨.polynomial 159,[29, 14, 115],⟨areaIndex (1,3,4),true,(392871/500000)⟩⟩,
   .regular ⟨.polynomial 49,[111, 26, 1074],⟨areaIndex (3,4,7),false,(571603/1000000)⟩⟩, .regular ⟨.polynomial 50,[35, 122, 36],⟨areaIndex (2,3,4),true,(192467/250000)⟩⟩]

def state85 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(192467/250000)⟩, ⟨areaIndex (3,4,7),false,(571603/1000000)⟩, ⟨areaIndex (1,3,4),true,(392871/500000)⟩,
   ⟨areaIndex (1,2,5),true,(467147/1000000)⟩, ⟨areaIndex (0,7,8),true,(339327/1000000)⟩, ⟨areaIndex (0,5,9),true,(694787/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(505007/1000000)⟩, ⟨areaIndex (4,8,9),true,(287647/1000000)⟩, ⟨areaIndex (0,4,9),true,(192059/250000)⟩,
   ⟨areaIndex (0,4,7),true,(531273/1000000)⟩, ⟨areaIndex (0,3,7),true,(23047/62500)⟩, ⟨areaIndex (0,3,4),true,(20859/31250)⟩] ++ state84

theorem steps85_checked : replay facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step :=
  [.regular ⟨.polynomial 160,[968, 36, 1066],⟨areaIndex (2,5,8),false,(308097/500000)⟩⟩, .regular ⟨.polynomial 100,[29, 1074, 43],⟨areaIndex (2,3,6),true,(222147/500000)⟩⟩,
   .regular ⟨.polynomial 101,[1078, 1072, 25],⟨areaIndex (2,4,9),true,(313467/1000000)⟩⟩, .regular ⟨.polynomial 53,[32, 1074, 37],⟨areaIndex (2,5,8),true,(134763/250000)⟩⟩,
   .regular ⟨.polynomial 111,[41, 1069, 29],⟨areaIndex (3,4,6),true,(20707/40000)⟩⟩, .regular ⟨.polynomial 103,[42, 53, 40],⟨areaIndex (3,4,7),true,(62613/125000)⟩⟩,
   .regular ⟨.polynomial 83,[43, 45, 13],⟨areaIndex (3,4,9),true,(136103/250000)⟩⟩, .regular ⟨.polynomial 123,[54],⟨areaIndex (2,3,4),false,(828539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,1,2, true⟩,[104, 1079, 12, 63, 1068, 29],⟨areaIndex (1,2,7),false,(263489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[105, 1080, 13, 64, 21, 8],⟨areaIndex (2,5,7),false,(171609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[106, 1081, 14, 65, 1112, 1088, 49],⟨areaIndex (3,7,9),true,(190599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,3,4, true⟩,[101, 53, 1107, 1116, 30, 12],⟨areaIndex (3,4,6),false,(28527/50000)⟩⟩]

def state86 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(28527/50000)⟩, ⟨areaIndex (3,7,9),true,(190599/1000000)⟩, ⟨areaIndex (2,5,7),false,(171609/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(263489/1000000)⟩, ⟨areaIndex (2,3,4),false,(828539/1000000)⟩, ⟨areaIndex (3,4,9),true,(136103/250000)⟩,
   ⟨areaIndex (3,4,7),true,(62613/125000)⟩, ⟨areaIndex (3,4,6),true,(20707/40000)⟩, ⟨areaIndex (2,5,8),true,(134763/250000)⟩,
   ⟨areaIndex (2,4,9),true,(313467/1000000)⟩, ⟨areaIndex (2,3,6),true,(222147/500000)⟩, ⟨areaIndex (2,5,8),false,(308097/500000)⟩] ++ state85

theorem steps86_checked : replay facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 6,0,8, true⟩,[1060, 42, 68, 1117, 1115, 1105],⟨areaIndex (0,6,8),true,(52131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, false⟩,[1060, 36, 1107, 22, 1061, 1046],⟨areaIndex (3,7,9),false,(2417/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,8), 6,1,2, false⟩,[103, 58, 1, 1110, 1128, 67, 34],⟨areaIndex (1,2,6),true,(9689/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, true⟩,[1058, 10, 32, 47, 37, 46],⟨areaIndex (1,2,6),false,(14877/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[984, 1082, 12, 52, 8, 63],⟨areaIndex (2,4,8),false,(65687/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[0, 52, 1088, 1093, 30, 1125],⟨areaIndex (0,2,7),true,(24003/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[1, 53, 1089, 1094, 18, 54],⟨areaIndex (2,3,7),true,(85627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[18, 53, 1090, 48, 22, 39],⟨areaIndex (1,2,7),true,(163339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, false⟩,[8, 45, 1085, 57, 20, 18],⟨areaIndex (2,3,8),true,(25493/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,3,4, true⟩,[9, 46, 1086, 58, 9],⟨areaIndex (3,4,8),false,(153611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,3,9, true⟩,[10, 47, 1087, 59, 15, 52],⟨areaIndex (3,8,9),true,(32257/200000)⟩⟩]

def state87 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32257/200000)⟩, ⟨areaIndex (3,4,8),false,(153611/1000000)⟩, ⟨areaIndex (2,3,8),true,(25493/125000)⟩,
   ⟨areaIndex (1,2,7),true,(163339/1000000)⟩, ⟨areaIndex (2,3,7),true,(85627/500000)⟩, ⟨areaIndex (0,2,7),true,(24003/100000)⟩,
   ⟨areaIndex (2,4,8),false,(65687/125000)⟩, ⟨areaIndex (1,2,6),false,(14877/50000)⟩, ⟨areaIndex (1,2,6),true,(9689/50000)⟩,
   ⟨areaIndex (3,7,9),false,(2417/8000)⟩, ⟨areaIndex (0,6,8),true,(52131/500000)⟩] ++ state86

theorem steps87_checked : replay facts clauses state86 steps87 = some state87 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(363881/1000000)⟩, ⟨areaIndex (0,1,8),true,(310519/1000000)⟩, ⟨areaIndex (0,2,3),true,(765779/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(74091/125000)⟩, ⟨areaIndex (0,2,6),true,(229423/1000000)⟩, ⟨areaIndex (0,2,7),true,(24003/100000)⟩,
   ⟨areaIndex (0,2,8),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(20859/31250)⟩, ⟨areaIndex (0,3,7),true,(23047/62500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(192059/250000)⟩, ⟨areaIndex (0,5,6),true,(54061/200000)⟩, ⟨areaIndex (0,5,7),true,(505007/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(694787/1000000)⟩, ⟨areaIndex (0,7,8),true,(339327/1000000)⟩, ⟨areaIndex (1,2,6),true,(9689/50000)⟩,
   ⟨areaIndex (1,2,6),false,(14877/50000)⟩, ⟨areaIndex (1,2,7),true,(163339/1000000)⟩, ⟨areaIndex (1,2,7),false,(263489/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(446619/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(392871/500000)⟩,
   ⟨areaIndex (1,3,6),true,(78617/500000)⟩, ⟨areaIndex (2,3,4),true,(192467/250000)⟩, ⟨areaIndex (2,3,6),true,(222147/500000)⟩,
   ⟨areaIndex (2,3,7),true,(85627/500000)⟩, ⟨areaIndex (2,3,8),true,(25493/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(313467/1000000)⟩, ⟨areaIndex (2,5,7),false,(171609/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(20707/40000)⟩,
   ⟨areaIndex (3,4,7),true,(62613/125000)⟩, ⟨areaIndex (3,4,8),true,(50373/500000)⟩, ⟨areaIndex (3,4,8),false,(153611/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(410829/1000000)⟩, ⟨areaIndex (3,7,9),true,(190599/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(2417/8000)⟩, ⟨areaIndex (3,8,9),true,(32257/200000)⟩, ⟨areaIndex (4,5,9),true,(157503/1000000)⟩]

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
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hb69 := replay_sound hs hx hr hb68 steps68_checked
  have hb70 := replay_sound hs hx hr hb69 steps69_checked
  have hb71 := replay_sound hs hx hr hb70 steps70_checked
  have hb72 := replay_sound hs hx hr hb71 steps71_checked
  have hb73 := replay_sound hs hx hr hb72 steps72_checked
  have hb74 := replay_sound hs hx hr hb73 steps73_checked
  have hb75 := replay_sound hs hx hr hb74 steps74_checked
  have hb76 := replay_sound hs hx hr hb75 steps75_checked
  have hb77 := replay_sound hs hx hr hb76 steps76_checked
  have hb78 := replay_sound hs hx hr hb77 steps77_checked
  have hb79 := replay_sound hs hx hr hb78 steps78_checked
  have hb80 := replay_sound hs hx hr hb79 steps79_checked
  have hb81 := replay_sound hs hx hr hb80 steps80_checked
  have hb82 := replay_sound hs hx hr hb81 steps81_checked
  have hb83 := replay_sound hs hx hr hb82 steps82_checked
  have hb84 := replay_sound hs hx hr hb83 steps83_checked
  have hb85 := replay_sound hs hx hr hb84 steps84_checked
  have hb86 := replay_sound hs hx hr hb85 steps85_checked
  have hb87 := replay_sound hs hx hr hb86 steps86_checked
  have hb88 := replay_sound hs hx hr hb87 steps87_checked
  have hsub : exported.all (state87.contains) = true := by decide +kernel
  intro e he
  exact hb88 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlmStage0
