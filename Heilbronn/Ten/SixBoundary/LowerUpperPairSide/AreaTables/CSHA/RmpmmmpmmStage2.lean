module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((79869/500000),(260669/1000000)), ((110679/1000000),(142807/500000)), ((16183/31250),(10824/15625)), ((757727/1000000),(907/1000)), ((104059/500000),(528533/1000000)), ((426869/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((606839/1000000),(389259/500000)), ((404061/1000000),(510039/1000000)), ((257479/1000000),(48671/100000)), ((138249/250000),(34887/50000)), ((3691/4000),(1)), ((204551/500000),(558273/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(327881829047/1000000000000)⟩, ⟨areaIndex (4,7,9),false,(295787536031/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(481772603481/1000000000000)⟩,
   ⟨areaIndex (2,7,9),false,(4190182407/20000000000)⟩, ⟨areaIndex (2,5,9),false,(24101531959/31250000000)⟩, ⟨areaIndex (2,3,5),false,(29744981/31250000)⟩,
   ⟨areaIndex (1,5,9),false,(951110097367/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(424729255111/500000000000)⟩, ⟨areaIndex (1,3,9),false,(221395573629/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(582057/1000000)⟩, ⟨areaIndex (1,2,3),false,(527925699/1000000000)⟩, ⟨areaIndex (0,8,9),false,(118449001661/250000000000)⟩,
   ⟨areaIndex (0,5,9),false,(420131/500000)⟩, ⟨areaIndex (0,4,9),false,(98545607881/125000000000)⟩, ⟨areaIndex (0,3,9),false,(248949/500000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(99727/500000)⟩, ⟨areaIndex (3,4,9),true,(47017989509/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(6150216593/7812500000)⟩,
   ⟨areaIndex (2,3,4),true,(431685046581/1000000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(24352966719/62500000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(96933188491/500000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(413157957123/500000000000)⟩,
   ⟨areaIndex (1,2,7),true,(46919967381/500000000000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(152702813051/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(359897398891/1000000000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(316854610499/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(61714167071/500000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(69133220771/250000000000)⟩,
   ⟨areaIndex (0,2,7),true,(22345937967/100000000000)⟩, ⟨areaIndex (0,2,5),true,(9597635627/31250000000)⟩, ⟨areaIndex (0,1,9),true,(21874699707/125000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(123976673499/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(63121855491/500000000000)⟩, ⟨areaIndex (0,1,3),true,(225922824531/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) true false
      [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12])] (327881829047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (295787536031/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (481772603481/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (4190182407/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (24101531959/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (29744981/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (951110097367/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424729255111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (221395573629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (582057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (527925699/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (118449001661/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (420131/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (98545607881/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (248949/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (99727/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (47017989509/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (6150216593/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (431685046581/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (24352966719/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (96933188491/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (413157957123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (46919967381/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (152702813051/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (359897398891/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (316854610499/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (61714167071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (69133220771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (22345937967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (9597635627/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (21874699707/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (123976673499/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (63121855491/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (225922824531/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 1 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 9 1 4 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 0 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 0 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 8 0 1 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 9 0 1 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 4 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,5,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 3 0 5 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 3 0 7 8 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 5 7 0 4 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,4,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,5,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,3,5,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,5,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,4,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,8,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 8 9 0 1 2 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,4,9) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 44, 17],⟨areaIndex (0,4,7),false,(120473/200000)⟩⟩, .regular ⟨.polynomial 1,[12, 45, 16],⟨areaIndex (0,7,8),false,(287797/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 42, 33],⟨areaIndex (1,2,3),true,(279839/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 28, 33, 32, 8],⟨areaIndex (2,4,9),true,(342007/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 35, 44, 36, 14],⟨areaIndex (3,5,7),true,(284243/1000000)⟩⟩, .regular ⟨.polynomial 5,[42, 1, 41, 33, 14],⟨areaIndex (4,8,9),true,(165531/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 27, 31, 29, 11],⟨areaIndex (4,5,9),true,(12627/100000)⟩⟩, .regular ⟨.polynomial 7,[61, 22, 51, 31, 10],⟨areaIndex (0,7,8),true,(70237/500000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 23, 52, 32, 6],⟨areaIndex (2,7,9),true,(51131/500000)⟩⟩, .regular ⟨.polynomial 8,[59, 24, 53, 27, 7],⟨areaIndex (4,7,9),true,(66221/500000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 25, 54, 26, 8],⟨areaIndex (5,7,9),true,(146351/1000000)⟩⟩, .regular ⟨.polynomial 10,[46, 26, 45, 27, 11],⟨areaIndex (1,7,8),true,(136897/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(136897/1000000)⟩, ⟨areaIndex (5,7,9),true,(146351/1000000)⟩, ⟨areaIndex (4,7,9),true,(66221/500000)⟩,
   ⟨areaIndex (2,7,9),true,(51131/500000)⟩, ⟨areaIndex (0,7,8),true,(70237/500000)⟩, ⟨areaIndex (4,5,9),true,(12627/100000)⟩,
   ⟨areaIndex (4,8,9),true,(165531/1000000)⟩, ⟨areaIndex (3,5,7),true,(284243/1000000)⟩, ⟨areaIndex (2,4,9),true,(342007/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(279839/1000000)⟩, ⟨areaIndex (0,7,8),false,(287797/1000000)⟩, ⟨areaIndex (0,4,7),false,(120473/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[39, 27, 3, 28, 12],⟨areaIndex (2,7,8),true,(5407/50000)⟩⟩, .regular ⟨.polynomial 12,[59, 28, 56, 29, 11],⟨areaIndex (5,8,9),true,(69751/500000)⟩⟩,
   .regular ⟨.polynomial 13,[70, 4, 58, 50, 27],⟨areaIndex (1,7,9),true,(111267/1000000)⟩⟩, .regular ⟨.polynomial 14,[68, 4, 59, 40, 27],⟨areaIndex (2,7,9),true,(7811/62500)⟩⟩,
   .regular ⟨.polynomial 15,[64, 31, 60, 10, 27],⟨areaIndex (4,7,9),true,(84357/500000)⟩⟩, .regular ⟨.polynomial 16,[42, 32, 1, 3, 19],⟨areaIndex (5,7,9),true,(34031/200000)⟩⟩,
   .regular ⟨.polynomial 17,[34, 66, 33, 69, 0, 67, 17],⟨areaIndex (5,8,9),true,(76237/500000)⟩⟩, .regular ⟨.polynomial 18,[16, 63, 50, 75, 59, 72, 33],⟨areaIndex (1,2,7),true,(136609/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 63, 39, 76, 57, 65, 33],⟨areaIndex (1,5,8),true,(2139/12500)⟩⟩, .regular ⟨.polynomial 20,[3, 82, 65, 62, 66, 61, 29],⟨areaIndex (0,5,7),true,(406131/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 82, 65, 60, 67, 59, 29],⟨areaIndex (0,5,8),true,(81157/500000)⟩⟩, .regular ⟨.polynomial 22,[82, 17, 68, 60, 79, 42, 29],⟨areaIndex (0,4,8),true,(25289/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(25289/250000)⟩, ⟨areaIndex (0,5,8),true,(81157/500000)⟩, ⟨areaIndex (0,5,7),true,(406131/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(2139/12500)⟩, ⟨areaIndex (1,2,7),true,(136609/1000000)⟩, ⟨areaIndex (5,8,9),true,(76237/500000)⟩,
   ⟨areaIndex (5,7,9),true,(34031/200000)⟩, ⟨areaIndex (4,7,9),true,(84357/500000)⟩, ⟨areaIndex (2,7,9),true,(7811/62500)⟩,
   ⟨areaIndex (1,7,9),true,(111267/1000000)⟩, ⟨areaIndex (5,8,9),true,(69751/500000)⟩, ⟨areaIndex (2,7,8),true,(5407/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[85, 7, 64, 72, 82, 46, 31],⟨areaIndex (0,3,7),true,(5383/40000)⟩⟩, .regular ⟨.polynomial 24,[76, 40, 18, 17, 73, 41, 37],⟨areaIndex (4,7,8),true,(55791/500000)⟩⟩,
   .regular ⟨.polynomial 25,[67, 41, 47, 14, 65, 42, 32],⟨areaIndex (3,7,8),true,(68393/500000)⟩⟩, .regular ⟨.polynomial 26,[2, 71, 47],⟨areaIndex (0,3,9),true,(12823/40000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 20, 2],⟨areaIndex (0,4,7),true,(88303/250000)⟩⟩, .regular ⟨.polynomial 28,[41, 73, 11],⟨areaIndex (0,5,7),false,(577107/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 74, 45],⟨areaIndex (0,8,9),true,(163237/500000)⟩⟩, .regular ⟨.polynomial 30,[11, 71, 62],⟨areaIndex (1,2,3),true,(322609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[69, 20, 6],⟨areaIndex (1,4,7),true,(341479/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 18, 48],⟨areaIndex (1,8,9),true,(85291/250000)⟩⟩,
   .regular ⟨.polynomial 33,[65, 21, 7],⟨areaIndex (2,3,8),true,(168963/500000)⟩⟩, .regular ⟨.polynomial 34,[61, 22, 51],⟨areaIndex (2,5,7),true,(14707/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14707/50000)⟩, ⟨areaIndex (2,3,8),true,(168963/500000)⟩, ⟨areaIndex (1,8,9),true,(85291/250000)⟩,
   ⟨areaIndex (1,4,7),true,(341479/1000000)⟩, ⟨areaIndex (1,2,3),true,(322609/1000000)⟩, ⟨areaIndex (0,8,9),true,(163237/500000)⟩,
   ⟨areaIndex (0,5,7),false,(577107/1000000)⟩, ⟨areaIndex (0,4,7),true,(88303/250000)⟩, ⟨areaIndex (0,3,9),true,(12823/40000)⟩,
   ⟨areaIndex (3,7,8),true,(68393/500000)⟩, ⟨areaIndex (4,7,8),true,(55791/500000)⟩, ⟨areaIndex (0,3,7),true,(5383/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[40, 20, 18],⟨areaIndex (2,5,7),false,(476119/1000000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(322609/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[52, 22, 83, 10, 95, 75],⟨areaIndex (1,7,9),true,(59659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[10, 56, 32, 17, 95, 3],⟨areaIndex (2,5,8),false,(29251/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[11, 57, 33, 18, 13, 62, 61],⟨areaIndex (3,8,9),true,(31117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 58, 34, 19, 90, 35, 25],⟨areaIndex (4,8,9),true,(3589/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[55, 25, 87, 21, 102, 49],⟨areaIndex (1,5,7),false,(634407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[56, 26, 88, 22, 97, 69],⟨areaIndex (2,7,9),true,(13281/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[56, 60, 89, 37, 100, 4, 49],⟨areaIndex (2,5,7),false,(3633/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[57, 61, 90, 38, 18, 4],⟨areaIndex (3,7,9),true,(11683/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[58, 62, 91, 39, 95, 4],⟨areaIndex (4,7,9),true,(181309/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(181309/1000000)⟩, ⟨areaIndex (3,7,9),true,(11683/125000)⟩, ⟨areaIndex (2,5,7),false,(3633/8000)⟩,
   ⟨areaIndex (2,7,9),true,(13281/100000)⟩, ⟨areaIndex (1,5,7),false,(634407/1000000)⟩, ⟨areaIndex (4,8,9),true,(3589/15625)⟩,
   ⟨areaIndex (3,8,9),true,(31117/200000)⟩, ⟨areaIndex (2,5,8),false,(29251/125000)⟩, ⟨areaIndex (1,7,9),true,(59659/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(322609/1000000)⟩, ⟨areaIndex (2,5,7),false,(476119/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[58, 79, 88, 28, 86, 77, 71],⟨areaIndex (4,5,7),true,(71767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[57, 2, 9, 89, 106, 101, 18],⟨areaIndex (0,7,8),true,(35509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[57, 7, 16, 87, 109, 101, 95],⟨areaIndex (0,5,8),true,(171019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[58, 8, 17, 88, 107, 64],⟨areaIndex (0,8,9),false,(220779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[59, 9, 18, 89, 59],⟨areaIndex (1,8,9),false,(526763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[9, 69, 41, 32, 94, 48],⟨areaIndex (3,5,8),true,(98901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[1, 69, 14, 42, 95, 0, 75],⟨areaIndex (3,5,7),true,(61839/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 0, 19, 86, 23, 17],⟨areaIndex (1,2,7),true,(137701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 2, 82, 21, 118, 117, 115],⟨areaIndex (0,1,8),true,(106629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 73, 44, 83, 82, 39],⟨areaIndex (5,8,9),true,(176969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[60, 73, 13, 45, 83, 0],⟨areaIndex (5,7,9),true,(5711/31250)⟩⟩, .regular ⟨.polynomial 38,[33, 74],⟨areaIndex (0,4,9),true,(88929/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(88929/125000)⟩, ⟨areaIndex (5,7,9),true,(5711/31250)⟩, ⟨areaIndex (5,8,9),true,(176969/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(106629/1000000)⟩, ⟨areaIndex (1,2,7),true,(137701/1000000)⟩, ⟨areaIndex (3,5,7),true,(61839/200000)⟩,
   ⟨areaIndex (3,5,8),true,(98901/500000)⟩, ⟨areaIndex (1,8,9),false,(526763/1000000)⟩, ⟨areaIndex (0,8,9),false,(220779/500000)⟩,
   ⟨areaIndex (0,5,8),true,(171019/1000000)⟩, ⟨areaIndex (0,7,8),true,(35509/250000)⟩, ⟨areaIndex (4,5,7),true,(71767/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[34, 75],⟨areaIndex (1,4,9),true,(88929/125000)⟩⟩, .regular ⟨.polynomial 0,[74, 105, 13],⟨areaIndex (0,4,7),false,(64257/125000)⟩⟩,
   .regular ⟨.polynomial 40,[74, 106, 3],⟨areaIndex (0,5,7),false,(56451/100000)⟩⟩, .regular ⟨.polynomial 41,[75, 32, 5],⟨areaIndex (0,5,8),false,(336819/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 108, 79],⟨areaIndex (0,8,9),true,(82009/250000)⟩⟩, .regular ⟨.polynomial 1,[13, 109, 80],⟨areaIndex (0,7,8),false,(127779/500000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 106, 97],⟨areaIndex (1,2,3),true,(323701/1000000)⟩⟩, .regular ⟨.polynomial 42,[127, 24, 7, 104, 74],⟨areaIndex (0,4,8),true,(4481/40000)⟩⟩,
   .regular ⟨.polynomial 6,[97, 89, 93, 91, 29],⟨areaIndex (4,5,9),true,(132513/1000000)⟩⟩, .regular ⟨.polynomial 43,[36, 84, 29, 43, 70],⟨areaIndex (1,7,8),true,(152377/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 85, 25, 86, 70],⟨areaIndex (2,7,8),true,(121099/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 86, 6, 87, 5],⟨areaIndex (5,8,9),true,(18161/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(18161/100000)⟩, ⟨areaIndex (2,7,8),true,(121099/1000000)⟩, ⟨areaIndex (1,7,8),true,(152377/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(132513/1000000)⟩, ⟨areaIndex (0,4,8),true,(4481/40000)⟩, ⟨areaIndex (1,2,3),true,(323701/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(127779/500000)⟩, ⟨areaIndex (0,8,9),true,(82009/250000)⟩, ⟨areaIndex (0,5,8),false,(336819/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(56451/100000)⟩, ⟨areaIndex (0,4,7),false,(64257/125000)⟩, ⟨areaIndex (1,4,9),true,(88929/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[128, 24, 116, 11, 85],⟨areaIndex (1,7,9),true,(12417/100000)⟩⟩, .regular ⟨.polynomial 14,[126, 14, 117, 98, 85],⟨areaIndex (2,7,9),true,(34239/250000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 89, 118, 31, 22],⟨areaIndex (4,7,9),true,(99109/500000)⟩⟩, .regular ⟨.polynomial 16,[100, 90, 1, 3, 77],⟨areaIndex (5,7,9),true,(92797/500000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 16, 91, 127, 0, 8, 14],⟨areaIndex (5,8,9),true,(191483/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 121, 108, 133, 117, 130, 91],⟨areaIndex (1,2,7),true,(144801/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[116, 13, 97, 134, 115, 123, 91],⟨areaIndex (1,5,8),true,(183179/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 140, 123, 120, 124, 119, 16],⟨areaIndex (1,3,9),true,(16237/50000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 141, 15, 121, 16, 88, 92],⟨areaIndex (1,3,8),true,(196583/1000000)⟩⟩, .regular ⟨.polynomial 45,[96, 142, 16, 121, 125, 0, 89],⟨areaIndex (0,7,8),true,(157637/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 142, 17, 120, 127, 119, 89],⟨areaIndex (0,5,8),true,(179303/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 7, 18, 34, 23, 99, 20],⟨areaIndex (4,8,9),true,(118721/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(118721/500000)⟩, ⟨areaIndex (0,5,8),true,(179303/1000000)⟩, ⟨areaIndex (0,7,8),true,(157637/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(196583/1000000)⟩, ⟨areaIndex (1,3,9),true,(16237/50000)⟩, ⟨areaIndex (1,5,8),true,(183179/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(144801/1000000)⟩, ⟨areaIndex (5,8,9),true,(191483/1000000)⟩, ⟨areaIndex (5,7,9),true,(92797/500000)⟩,
   ⟨areaIndex (4,7,9),true,(99109/500000)⟩, ⟨areaIndex (2,7,9),true,(34239/250000)⟩, ⟨areaIndex (1,7,9),true,(12417/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[135, 99, 15, 2, 24, 100, 96],⟨areaIndex (4,7,8),true,(58631/500000)⟩⟩, .regular ⟨.polynomial 27,[17, 3, 0],⟨areaIndex (0,4,7),true,(96731/250000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 99, 2],⟨areaIndex (0,8,9),false,(219449/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 5, 103],⟨areaIndex (0,5,7),true,(21497/50000)⟩⟩,
   .regular ⟨.polynomial 28,[100, 132, 12],⟨areaIndex (0,5,7),false,(140417/250000)⟩⟩, .regular ⟨.polynomial 28,[1, 133, 13],⟨areaIndex (0,5,9),true,(354267/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 134, 105],⟨areaIndex (0,8,9),true,(343637/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 131, 122],⟨areaIndex (1,2,3),true,(330801/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[133, 12, 98],⟨areaIndex (3,5,9),true,(39989/200000)⟩⟩, .regular ⟨.polynomial 32,[23, 20, 108],⟨areaIndex (1,8,9),true,(369547/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[120, 23, 110],⟨areaIndex (2,5,7),true,(307099/1000000)⟩⟩, .regular ⟨.polynomial 35,[99, 21, 19],⟨areaIndex (2,5,7),false,(4487/10000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(4487/10000)⟩, ⟨areaIndex (2,5,7),true,(307099/1000000)⟩, ⟨areaIndex (1,8,9),true,(369547/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(39989/200000)⟩, ⟨areaIndex (1,2,3),true,(330801/1000000)⟩, ⟨areaIndex (0,8,9),true,(343637/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(354267/500000)⟩, ⟨areaIndex (0,5,7),false,(140417/250000)⟩, ⟨areaIndex (0,5,7),true,(21497/50000)⟩,
   ⟨areaIndex (0,8,9),false,(219449/500000)⟩, ⟨areaIndex (0,4,7),true,(96731/250000)⟩, ⟨areaIndex (4,7,8),true,(58631/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 50,[25, 22, 111],⟨areaIndex (2,8,9),true,(70211/200000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(330801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[111, 23, 142, 12, 154, 37],⟨areaIndex (1,7,9),true,(31981/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[112, 15, 8, 31, 111, 30],⟨areaIndex (5,8,9),false,(74211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[11, 116, 18, 17, 155, 4],⟨areaIndex (2,5,8),false,(197621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,7, false⟩,[12, 117, 19, 18, 155, 6],⟨areaIndex (2,7,8),true,(12319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[13, 118, 20, 19, 42, 33, 27],⟨areaIndex (4,8,9),true,(3896/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[115, 27, 147, 15, 156, 128],⟨areaIndex (2,7,9),true,(137891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[116, 27, 13, 21, 116],⟨areaIndex (0,5,8),false,(152571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[18, 120, 149, 23, 0, 117],⟨areaIndex (0,5,7),false,(548827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[19, 121, 150, 24, 161, 5, 110],⟨areaIndex (2,5,7),false,(1053/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[20, 122, 151, 25, 47, 4],⟨areaIndex (4,7,9),true,(101791/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(101791/500000)⟩, ⟨areaIndex (2,5,7),false,(1053/2500)⟩, ⟨areaIndex (0,5,7),false,(548827/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(152571/500000)⟩, ⟨areaIndex (2,7,9),true,(137891/1000000)⟩, ⟨areaIndex (4,8,9),true,(3896/15625)⟩,
   ⟨areaIndex (2,7,8),true,(12319/100000)⟩, ⟨areaIndex (2,5,8),false,(197621/1000000)⟩, ⟨areaIndex (5,8,9),false,(74211/250000)⟩,
   ⟨areaIndex (1,7,9),true,(31981/250000)⟩, ⟨areaIndex (1,2,5),true,(330801/1000000)⟩, ⟨areaIndex (2,8,9),true,(70211/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[21, 123, 152, 26, 18, 31],⟨areaIndex (5,7,9),true,(47677/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[116, 6, 15, 146, 165, 122],⟨areaIndex (0,8,9),false,(16771/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[117, 7, 16, 147, 117],⟨areaIndex (1,8,9),false,(101423/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 127, 9, 137, 140, 62],⟨areaIndex (4,5,8),true,(46647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 128, 10, 138, 137, 3],⟨areaIndex (5,8,9),true,(195341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[117, 0, 16, 139, 74, 143],⟨areaIndex (2,3,8),false,(556693/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 129],⟨areaIndex (0,4,9),true,(89639/125000)⟩⟩, .regular ⟨.polynomial 39,[30, 130],⟨areaIndex (1,4,9),true,(89639/125000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 34, 132],⟨areaIndex (0,5,8),false,(29819/100000)⟩⟩, .regular ⟨.polynomial 41,[34, 26, 4],⟨areaIndex (0,5,9),true,(718281/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 162, 133],⟨areaIndex (0,7,8),false,(9331/40000)⟩⟩, .regular ⟨.polynomial 52,[49, 20, 134],⟨areaIndex (1,8,9),true,(373301/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(373301/1000000)⟩, ⟨areaIndex (0,7,8),false,(9331/40000)⟩, ⟨areaIndex (0,5,9),true,(718281/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(29819/100000)⟩, ⟨areaIndex (1,4,9),true,(89639/125000)⟩, ⟨areaIndex (0,4,9),true,(89639/125000)⟩,
   ⟨areaIndex (2,3,8),false,(556693/1000000)⟩, ⟨areaIndex (5,8,9),true,(195341/1000000)⟩, ⟨areaIndex (4,5,8),true,(46647/500000)⟩,
   ⟨areaIndex (1,8,9),false,(101423/200000)⟩, ⟨areaIndex (0,8,9),false,(16771/40000)⟩, ⟨areaIndex (5,7,9),true,(47677/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 53,[148, 146, 8],⟨areaIndex (2,4,5),true,(139647/500000)⟩⟩, .regular ⟨.polynomial 54,[19, 17, 136],⟨areaIndex (2,8,9),true,(354081/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[182, 19, 7, 159, 129],⟨areaIndex (0,4,8),true,(115567/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 30, 148, 146, 84],⟨areaIndex (4,5,9),true,(132729/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 140, 150, 75, 17],⟨areaIndex (4,5,8),true,(93359/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 140, 169, 141, 6],⟨areaIndex (5,7,9),true,(208481/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 141, 35, 142, 7],⟨areaIndex (5,8,9),true,(208481/1000000)⟩⟩, .regular ⟨.polynomial 56,[48, 142, 7, 143, 27],⟨areaIndex (1,7,8),true,(87171/500000)⟩⟩,
   .regular ⟨.polynomial 57,[154, 143, 6, 144, 28],⟨areaIndex (2,7,8),true,(35017/250000)⟩⟩, .regular ⟨.polynomial 13,[185, 21, 173, 13, 142],⟨areaIndex (1,7,9),true,(16223/125000)⟩⟩,
   .regular ⟨.polynomial 14,[183, 4, 174, 155, 142],⟨areaIndex (2,7,9),true,(145423/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 146, 175, 28, 21],⟨areaIndex (4,7,9),true,(214371/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(214371/1000000)⟩, ⟨areaIndex (2,7,9),true,(145423/1000000)⟩, ⟨areaIndex (1,7,9),true,(16223/125000)⟩,
   ⟨areaIndex (2,7,8),true,(35017/250000)⟩, ⟨areaIndex (1,7,8),true,(87171/500000)⟩, ⟨areaIndex (5,8,9),true,(208481/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(208481/1000000)⟩, ⟨areaIndex (4,5,8),true,(93359/1000000)⟩, ⟨areaIndex (4,5,9),true,(132729/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(115567/1000000)⟩, ⟨areaIndex (2,8,9),true,(354081/1000000)⟩, ⟨areaIndex (2,4,5),true,(139647/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[6, 193, 176, 173, 14, 172, 26],⟨areaIndex (1,3,9),true,(86889/250000)⟩⟩, .regular ⟨.polynomial 44,[6, 194, 42, 174, 16, 141, 145],⟨areaIndex (1,3,8),true,(236851/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[149, 195, 43, 174, 178, 0, 142],⟨areaIndex (0,7,8),true,(169371/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 195, 44, 173, 17, 172, 142],⟨areaIndex (0,5,8),true,(11753/62500)⟩⟩,
   .regular ⟨.polynomial 46,[13, 10, 45, 87, 21, 152, 30],⟨areaIndex (4,8,9),true,(255287/1000000)⟩⟩, .regular ⟨.polynomial 25,[178, 152, 44, 9, 4, 153, 143],⟨areaIndex (3,7,8),true,(18929/125000)⟩⟩,
   .regular ⟨.polynomial 58,[200, 11, 40, 47, 197, 16, 27],⟨areaIndex (0,2,5),true,(327329/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 152, 2],⟨areaIndex (0,8,9),false,(417511/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 5, 156],⟨areaIndex (0,5,7),true,(450419/1000000)⟩⟩, .regular ⟨.polynomial 28,[153, 185, 15],⟨areaIndex (0,5,7),false,(538781/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 186, 16],⟨areaIndex (0,5,9),true,(7519/10000)⟩⟩, .regular ⟨.polynomial 29,[8, 187, 158],⟨areaIndex (0,8,9),true,(355371/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(355371/1000000)⟩, ⟨areaIndex (0,5,9),true,(7519/10000)⟩, ⟨areaIndex (0,5,7),false,(538781/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(450419/1000000)⟩, ⟨areaIndex (0,8,9),false,(417511/1000000)⟩, ⟨areaIndex (0,2,5),true,(327329/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(18929/125000)⟩, ⟨areaIndex (4,8,9),true,(255287/1000000)⟩, ⟨areaIndex (0,5,8),true,(11753/62500)⟩,
   ⟨areaIndex (0,7,8),true,(169371/1000000)⟩, ⟨areaIndex (1,3,8),true,(236851/1000000)⟩, ⟨areaIndex (1,3,9),true,(86889/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[185, 11, 150],⟨areaIndex (3,5,9),true,(222761/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 15, 160],⟨areaIndex (1,8,9),true,(198563/500000)⟩⟩,
   .regular ⟨.polynomial 59,[174, 172, 21],⟨areaIndex (2,4,5),true,(279359/1000000)⟩⟩, .regular ⟨.polynomial 34,[173, 18, 163],⟨areaIndex (2,5,7),true,(81517/250000)⟩⟩,
   .regular ⟨.polynomial 35,[152, 17, 22],⟨areaIndex (2,5,7),false,(208673/500000)⟩⟩, .regular ⟨.polynomial 50,[20, 18, 164],⟨areaIndex (2,8,9),true,(378491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[163, 13, 6, 27, 162, 26],⟨areaIndex (5,8,9),false,(278493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[9, 167, 16, 15, 9],⟨areaIndex (0,5,8),false,(27641/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[10, 168, 17, 16, 13, 3],⟨areaIndex (2,5,8),false,(15761/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,7, false⟩,[11, 169, 18, 17, 207, 5],⟨areaIndex (2,7,8),true,(70537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 170, 19, 18, 39, 30, 22],⟨areaIndex (4,8,9),true,(52419/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[15, 170, 199, 20, 3, 167],⟨areaIndex (0,5,7),false,(263749/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(263749/500000)⟩, ⟨areaIndex (4,8,9),true,(52419/200000)⟩, ⟨areaIndex (2,7,8),true,(70537/500000)⟩,
   ⟨areaIndex (2,5,8),false,(15761/100000)⟩, ⟨areaIndex (0,5,8),false,(27641/100000)⟩, ⟨areaIndex (5,8,9),false,(278493/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(378491/1000000)⟩, ⟨areaIndex (2,5,7),false,(208673/500000)⟩, ⟨areaIndex (2,5,7),true,(81517/250000)⟩,
   ⟨areaIndex (2,4,5),true,(279359/1000000)⟩, ⟨areaIndex (1,8,9),true,(198563/500000)⟩, ⟨areaIndex (3,5,9),true,(222761/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[16, 171, 200, 21, 17, 3, 160],⟨areaIndex (2,5,7),false,(12183/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[17, 172, 201, 22, 210, 7],⟨areaIndex (2,7,9),true,(29181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[18, 173, 202, 23, 15, 31],⟨areaIndex (5,7,9),true,(213923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[166, 4, 13, 196, 219, 44],⟨areaIndex (0,4,8),true,(58731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[167, 5, 14, 197, 216, 173],⟨areaIndex (0,8,9),false,(80963/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[168, 6, 15, 198, 168],⟨areaIndex (1,8,9),false,(123591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[48, 24, 8, 193, 15, 185, 37],⟨areaIndex (4,5,7),true,(143753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[6, 179, 9, 189, 167, 166],⟨areaIndex (2,8,9),false,(226633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 180, 10, 190, 17, 1],⟨areaIndex (4,5,8),true,(100933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 181, 11, 191, 190, 6],⟨areaIndex (5,8,9),true,(27073/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[2, 181, 8, 12, 19, 1, 42],⟨areaIndex (4,5,7),true,(73719/500000)⟩⟩, .regular ⟨.polynomial 60,[7, 23, 12],⟨areaIndex (0,4,9),true,(45933/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(45933/62500)⟩, ⟨areaIndex (4,5,7),true,(73719/500000)⟩, ⟨areaIndex (5,8,9),true,(27073/125000)⟩,
   ⟨areaIndex (4,5,8),true,(100933/1000000)⟩, ⟨areaIndex (2,8,9),false,(226633/500000)⟩, ⟨areaIndex (4,5,7),true,(143753/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(123591/250000)⟩, ⟨areaIndex (0,8,9),false,(80963/200000)⟩, ⟨areaIndex (0,4,8),true,(58731/500000)⟩,
   ⟨areaIndex (5,7,9),true,(213923/1000000)⟩, ⟨areaIndex (2,7,9),true,(29181/200000)⟩, ⟨areaIndex (2,5,7),false,(12183/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 60,[181, 8, 24],⟨areaIndex (4,8,9),false,(78883/250000)⟩⟩, .regular ⟨.polynomial 1,[8, 213, 184],⟨areaIndex (0,7,8),false,(43763/200000)⟩⟩,
   .regular ⟨.polynomial 53,[198, 196, 5],⟨areaIndex (2,4,5),true,(286933/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 26, 196, 194, 132],⟨areaIndex (4,5,9),true,(141631/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 188, 198, 5, 15],⟨areaIndex (4,5,8),true,(103619/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 188, 217, 189, 3],⟨areaIndex (5,7,9),true,(115481/500000)⟩⟩,
   .regular ⟨.polynomial 61,[117, 19, 30, 211, 12],⟨areaIndex (0,4,8),true,(123383/1000000)⟩⟩, .regular ⟨.polynomial 62,[0, 9, 31, 2, 6],⟨areaIndex (0,5,8),true,(201393/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 191, 32, 192, 25],⟨areaIndex (0,7,8),true,(7437/40000)⟩⟩, .regular ⟨.polynomial 12,[1, 192, 33, 193, 7],⟨areaIndex (5,8,9),true,(236633/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 0, 34, 6, 190],⟨areaIndex (4,8,9),true,(66717/250000)⟩⟩, .regular ⟨.polynomial 15,[11, 194, 223, 0, 18],⟨areaIndex (4,7,9),true,(230147/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(230147/1000000)⟩, ⟨areaIndex (4,8,9),true,(66717/250000)⟩, ⟨areaIndex (5,8,9),true,(236633/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(7437/40000)⟩, ⟨areaIndex (0,5,8),true,(201393/1000000)⟩, ⟨areaIndex (0,4,8),true,(123383/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(115481/500000)⟩, ⟨areaIndex (4,5,8),true,(103619/1000000)⟩, ⟨areaIndex (4,5,9),true,(141631/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(286933/1000000)⟩, ⟨areaIndex (0,7,8),false,(43763/200000)⟩, ⟨areaIndex (4,8,9),false,(78883/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[5, 6, 36, 13, 12, 196, 24],⟨areaIndex (4,8,9),true,(282921/1000000)⟩⟩, .regular ⟨.polynomial 24,[232, 196, 9, 4, 13, 197, 193],⟨areaIndex (4,7,8),true,(126341/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 5, 0],⟨areaIndex (0,4,7),true,(435649/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 196, 2],⟨areaIndex (0,8,9),false,(382061/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[228, 0, 199],⟨areaIndex (0,7,8),false,(196061/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(196061/1000000)⟩, ⟨areaIndex (0,8,9),false,(382061/1000000)⟩, ⟨areaIndex (0,4,7),true,(435649/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(126341/1000000)⟩, ⟨areaIndex (4,8,9),true,(282921/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,9,4), 7,7,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,4,9),false,(98545607881/125000000000)⟩, ⟨areaIndex (4,7,9),true,(230147/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(435649/1000000)⟩, ⟨areaIndex (0,7,8),false,(196061/1000000)⟩, ⟨areaIndex (4,7,8),true,(126341/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : zeroInputs.all (state15.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-168114771868259/98545607881000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmmStage2
