module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30981/250000),(30977/50000)), ((106151/1000000),(319277/1000000)), ((668451/1000000),(881577/1000000)), ((392269/500000),(907/1000)), ((194411/500000),(667399/1000000)), ((392269/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((692049/1000000),(173237/200000)), ((1963/4000),(166793/250000)), ((209589/1000000),(508719/1000000)), ((241871/500000),(12677/15625)), ((203707/250000),(1)), ((59967/500000),(219719/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(245551197313/500000000000)⟩, ⟨areaIndex (4,5,9),false,(164754511249/250000000000)⟩, ⟨areaIndex (3,5,9),false,(201071749/250000000)⟩,
   ⟨areaIndex (2,5,7),false,(160926447643/250000000000)⟩, ⟨areaIndex (2,3,5),false,(937834057/1000000000)⟩, ⟨areaIndex (1,4,5),false,(667399/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(351759078517/500000000000)⟩, ⟨areaIndex (1,3,5),false,(990127957/1000000000)⟩, ⟨areaIndex (1,2,4),false,(387713/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(10934081563/20000000000)⟩, ⟨areaIndex (0,3,4),false,(154803685823/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(13373812597/25000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(194411/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(392269/500000)⟩, ⟨areaIndex (1,8,9),true,(49523706261/250000000000)⟩,
   ⟨areaIndex (1,5,9),true,(106767689539/250000000000)⟩, ⟨areaIndex (1,5,7),true,(224569493543/500000000000)⟩, ⟨areaIndex (1,4,9),true,(209530991141/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(163958570499/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(392269/500000)⟩, ⟨areaIndex (1,3,4),true,(182488173/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(42227532277/250000000000)⟩, ⟨areaIndex (1,2,7),true,(342714281/2000000000)⟩, ⟨areaIndex (1,2,5),true,(68485067903/250000000000)⟩,
   ⟨areaIndex (1,2,4),true,(174587/500000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(232734330871/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(31521373563/100000000000)⟩, ⟨areaIndex (0,2,4),true,(24760482467/50000000000)⟩,
   ⟨areaIndex (0,2,3),true,(282756044457/500000000000)⟩, ⟨areaIndex (0,1,9),true,(49851414921/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (245551197313/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (164754511249/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (201071749/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (160926447643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (937834057/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (667399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (351759078517/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990127957/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387713/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (10934081563/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (154803685823/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (13373812597/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (194411/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (392269/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (49523706261/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (106767689539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (224569493543/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (209530991141/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (163958570499/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (392269/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (182488173/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (42227532277/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (342714281/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (68485067903/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (174587/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (232734330871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (31521373563/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (24760482467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (282756044457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (49851414921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 5 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 1 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 1 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 2 4 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 0 1 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 1 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (5,7,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((440033/500000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((440033/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (4,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (5,7,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 2 3 5 8 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 2 3 5 7 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 8 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 8 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 1 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 0 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,5,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (3,4,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,5,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 8 1 2 3 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 4 8 0 1 3 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 8 1 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,2,4,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 3 7 0 1 2 4

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,3,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,5,7) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (0,3,4) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 4 8 0 1 7 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,3,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[40, 35, 27],⟨areaIndex (1,2,3),true,(357357/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 36, 28],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 1,[53, 47, 52, 48, 13],⟨areaIndex (0,2,8),true,(15931/100000)⟩⟩, .regular ⟨.polynomial 2,[40, 34, 38, 37, 10],⟨areaIndex (1,4,7),true,(196359/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[45, 30, 42, 32, 13],⟨areaIndex (2,5,9),true,(70921/500000)⟩⟩, .regular ⟨.polynomial 4,[41, 32, 40, 33, 14],⟨areaIndex (3,5,7),true,(42053/200000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 25, 53, 36, 13],⟨areaIndex (0,5,9),true,(92763/500000)⟩⟩, .regular ⟨.polynomial 6,[38, 20, 37, 22, 7],⟨areaIndex (1,5,8),true,(165927/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 23, 32, 2, 11],⟨areaIndex (3,5,8),true,(5749/40000)⟩⟩, .regular ⟨.polynomial 8,[37, 22, 4, 0, 11],⟨areaIndex (2,5,8),true,(116063/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 23, 29, 25, 10],⟨areaIndex (3,5,8),true,(4281/25000)⟩⟩, .regular ⟨.polynomial 10,[59, 27, 55, 34, 21],⟨areaIndex (2,4,9),true,(95001/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(95001/1000000)⟩, ⟨areaIndex (3,5,8),true,(4281/25000)⟩, ⟨areaIndex (2,5,8),true,(116063/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(5749/40000)⟩, ⟨areaIndex (1,5,8),true,(165927/1000000)⟩, ⟨areaIndex (0,5,9),true,(92763/500000)⟩,
   ⟨areaIndex (3,5,7),true,(42053/200000)⟩, ⟨areaIndex (2,5,9),true,(70921/500000)⟩, ⟨areaIndex (1,4,7),true,(196359/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(15931/100000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (1,2,3),true,(357357/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50, 31, 42, 38, 18],⟨areaIndex (2,5,9),true,(148197/1000000)⟩⟩, .regular ⟨.polynomial 12,[28, 45, 26, 9, 27, 46, 18],⟨areaIndex (7,8,9),true,(62317/500000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 3, 47, 42, 53, 36, 21],⟨areaIndex (2,4,8),true,(149943/1000000)⟩⟩, .regular ⟨.polynomial 14,[48, 34, 44, 37, 47, 4, 22],⟨areaIndex (4,8,9),true,(156267/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[32, 44, 39, 38, 4, 10, 18],⟨areaIndex (2,4,7),true,(63153/500000)⟩⟩, .regular ⟨.polynomial 16,[71, 30, 50, 10, 62, 47, 18],⟨areaIndex (0,1,8),true,(125821/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 32, 45, 48, 53, 5, 20],⟨areaIndex (1,2,7),true,(95241/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 33, 55, 42, 60, 37, 23],⟨areaIndex (1,7,9),true,(8451/40000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 65, 53],⟨areaIndex (0,1,4),true,(311821/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 56, 48],⟨areaIndex (1,2,3),true,(188241/500000)⟩⟩,
   .regular ⟨.polynomial 21,[57, 2, 40],⟨areaIndex (1,3,9),true,(15891/40000)⟩⟩, .regular ⟨.polynomial 22,[56, 15, 40],⟨areaIndex (1,4,5),true,(351927/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(351927/1000000)⟩, ⟨areaIndex (1,3,9),true,(15891/40000)⟩, ⟨areaIndex (1,2,3),true,(188241/500000)⟩,
   ⟨areaIndex (0,1,4),true,(311821/1000000)⟩, ⟨areaIndex (1,7,9),true,(8451/40000)⟩, ⟨areaIndex (1,2,7),true,(95241/500000)⟩,
   ⟨areaIndex (0,1,8),true,(125821/1000000)⟩, ⟨areaIndex (2,4,7),true,(63153/500000)⟩, ⟨areaIndex (4,8,9),true,(156267/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(149943/1000000)⟩, ⟨areaIndex (7,8,9),true,(62317/500000)⟩, ⟨areaIndex (2,5,9),true,(148197/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[51, 7, 45],⟨areaIndex (2,3,4),true,(156153/500000)⟩⟩, .regular ⟨.polynomial 24,[42, 9, 38],⟨areaIndex (4,5,9),true,(342267/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[41, 39, 12],⟨areaIndex (5,7,9),true,(155317/500000)⟩⟩, .regular ⟨.polynomial 26,[47],⟨areaIndex (4,5,9),false,(300533/500000)⟩⟩,
   .regular ⟨.polynomial 27,[50],⟨areaIndex (3,5,9),false,(393533/500000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (1,2,5),true,(188241/500000)⟩⟩,
   .regular ⟨.polynomial 29,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,5),false,(343847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[44, 65, 77, 14, 81, 13, 15],⟨areaIndex (2,7,8),true,(170303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[42, 60, 68, 14, 15, 30, 79],⟨areaIndex (0,7,8),true,(26571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[43, 61, 69, 15, 10, 59, 56],⟨areaIndex (4,5,7),true,(167339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[40, 52, 27, 68, 70, 56, 29],⟨areaIndex (3,7,8),true,(5467/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(5467/50000)⟩, ⟨areaIndex (4,5,7),true,(167339/1000000)⟩, ⟨areaIndex (0,7,8),true,(26571/250000)⟩,
   ⟨areaIndex (2,7,8),true,(170303/1000000)⟩, ⟨areaIndex (2,4,5),false,(343847/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(188241/500000)⟩, ⟨areaIndex (3,5,9),false,(393533/500000)⟩, ⟨areaIndex (4,5,9),false,(300533/500000)⟩,
   ⟨areaIndex (5,7,9),true,(155317/500000)⟩, ⟨areaIndex (4,5,9),true,(342267/1000000)⟩, ⟨areaIndex (2,3,4),true,(156153/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[41, 53, 28, 69, 13, 56, 55],⟨areaIndex (3,8,9),true,(35331/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[5, 54, 27, 22, 92, 16, 90],⟨areaIndex (0,1,8),true,(12993/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 55, 28, 23, 61, 54, 11],⟨areaIndex (7,8,9),true,(35113/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[10, 12, 57, 33, 17, 9, 77],⟨areaIndex (1,2,7),true,(238379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[11, 13, 58, 34, 11],⟨areaIndex (5,7,9),false,(483801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[12, 54, 4, 30, 19, 11, 79],⟨areaIndex (1,2,8),true,(253749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[1, 3, 55, 57, 64, 63, 62],⟨areaIndex (3,4,8),true,(64377/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[2, 4, 56, 58, 37, 62],⟨areaIndex (3,5,8),true,(2716/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[3, 5, 57, 59, 9, 18],⟨areaIndex (4,5,8),true,(2449/25000)⟩⟩, .regular ⟨.polynomial 31,[9, 60],⟨areaIndex (3,5,9),true,(70919/100000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 91, 79],⟨areaIndex (0,1,4),true,(31593/100000)⟩⟩, .regular ⟨.polynomial 33,[93, 90, 3],⟨areaIndex (0,3,5),true,(22489/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(22489/62500)⟩, ⟨areaIndex (0,1,4),true,(31593/100000)⟩, ⟨areaIndex (3,5,9),true,(70919/100000)⟩,
   ⟨areaIndex (4,5,8),true,(2449/25000)⟩, ⟨areaIndex (3,5,8),true,(2716/15625)⟩, ⟨areaIndex (3,4,8),true,(64377/500000)⟩,
   ⟨areaIndex (1,2,8),true,(253749/1000000)⟩, ⟨areaIndex (5,7,9),false,(483801/1000000)⟩, ⟨areaIndex (1,2,7),true,(238379/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(35113/250000)⟩, ⟨areaIndex (0,1,8),true,(12993/100000)⟩, ⟨areaIndex (3,8,9),true,(35331/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[91, 14, 63],⟨areaIndex (0,5,7),true,(73071/250000)⟩⟩, .regular ⟨.polynomial 0,[9, 84, 76],⟨areaIndex (1,2,3),true,(424379/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 34, 63],⟨areaIndex (4,5,9),true,(347227/1000000)⟩⟩, .regular ⟨.polynomial 36,[66, 64, 12],⟨areaIndex (5,7,9),true,(81613/250000)⟩⟩,
   .regular ⟨.polynomial 3,[22, 78, 90, 80, 61],⟨areaIndex (2,5,9),true,(155583/1000000)⟩⟩, .regular ⟨.polynomial 37,[80, 7, 79, 47, 22],⟨areaIndex (3,7,9),true,(94277/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[107, 82, 6, 24, 61],⟨areaIndex (0,2,5),true,(210507/1000000)⟩⟩, .regular ⟨.polynomial 39,[0, 9, 7, 2, 24],⟨areaIndex (0,5,9),true,(226319/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 69, 0, 71, 15],⟨areaIndex (0,5,8),true,(99689/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 11, 93, 4, 26],⟨areaIndex (1,5,9),true,(8579/20000)⟩⟩,
   .regular ⟨.polynomial 42,[94, 71, 0, 14, 29],⟨areaIndex (1,5,8),true,(37487/200000)⟩⟩, .regular ⟨.polynomial 8,[87, 72, 6, 15, 30],⟨areaIndex (2,5,8),true,(127061/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127061/1000000)⟩, ⟨areaIndex (1,5,8),true,(37487/200000)⟩, ⟨areaIndex (1,5,9),true,(8579/20000)⟩,
   ⟨areaIndex (0,5,8),true,(99689/1000000)⟩, ⟨areaIndex (0,5,9),true,(226319/1000000)⟩, ⟨areaIndex (0,2,5),true,(210507/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94277/1000000)⟩, ⟨areaIndex (2,5,9),true,(155583/1000000)⟩, ⟨areaIndex (5,7,9),true,(81613/250000)⟩,
   ⟨areaIndex (4,5,9),true,(347227/1000000)⟩, ⟨areaIndex (1,2,3),true,(424379/1000000)⟩, ⟨areaIndex (0,5,7),true,(73071/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[54, 73, 14, 75, 19],⟨areaIndex (3,5,8),true,(22093/125000)⟩⟩, .regular ⟨.polynomial 43,[26, 74, 10, 76, 20],⟨areaIndex (4,5,8),true,(98913/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 110, 75, 113, 25, 7, 33],⟨areaIndex (0,2,8),true,(911/5000)⟩⟩, .regular ⟨.polynomial 45,[57, 101, 11, 13, 9, 33, 34],⟨areaIndex (1,2,7),true,(245961/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 5, 86, 22, 92, 97, 32],⟨areaIndex (1,3,8),true,(225533/1000000)⟩⟩, .regular ⟨.polynomial 47,[19, 23, 12, 0, 91, 6, 34],⟨areaIndex (1,8,9),true,(128157/500000)⟩⟩,
   .regular ⟨.polynomial 14,[99, 20, 0, 88, 98, 5, 73],⟨areaIndex (4,8,9),true,(41373/250000)⟩⟩, .regular ⟨.polynomial 48,[95, 83, 14, 88, 93, 32, 38],⟨areaIndex (2,4,7),true,(130857/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 6, 96, 101, 38, 25, 75],⟨areaIndex (2,4,8),true,(165041/1000000)⟩⟩, .regular ⟨.polynomial 16,[22, 82, 102, 13, 114, 11, 41],⟨areaIndex (0,1,8),true,(37567/250000)⟩⟩,
   .regular ⟨.polynomial 50,[121, 18, 22, 93, 15, 16, 39],⟨areaIndex (0,7,9),true,(262317/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 19, 107, 94, 41, 17, 40],⟨areaIndex (1,7,9),true,(851/3125)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(851/3125)⟩, ⟨areaIndex (0,7,9),true,(262317/1000000)⟩, ⟨areaIndex (0,1,8),true,(37567/250000)⟩,
   ⟨areaIndex (2,4,8),true,(165041/1000000)⟩, ⟨areaIndex (2,4,7),true,(130857/1000000)⟩, ⟨areaIndex (4,8,9),true,(41373/250000)⟩,
   ⟨areaIndex (1,8,9),true,(128157/500000)⟩, ⟨areaIndex (1,3,8),true,(225533/1000000)⟩, ⟨areaIndex (1,2,7),true,(245961/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(911/5000)⟩, ⟨areaIndex (4,5,8),true,(98913/1000000)⟩, ⟨areaIndex (3,5,8),true,(22093/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[2, 117, 105],⟨areaIndex (0,1,4),true,(84067/250000)⟩⟩, .regular ⟨.polynomial 51,[16, 39, 88],⟨areaIndex (0,5,7),true,(298973/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 109, 101],⟨areaIndex (1,2,3),true,(431961/1000000)⟩⟩, .regular ⟨.polynomial 21,[110, 3, 21],⟨areaIndex (1,3,9),true,(459597/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[109, 17, 14],⟨areaIndex (1,4,5),true,(94837/250000)⟩⟩, .regular ⟨.polynomial 52,[8, 17, 15],⟨areaIndex (2,4,5),true,(78203/200000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 45, 93],⟨areaIndex (2,5,7),true,(97591/250000)⟩⟩, .regular ⟨.polynomial 54,[100, 25, 95],⟨areaIndex (3,4,9),true,(280277/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[74, 51, 26],⟨areaIndex (5,7,9),false,(120631/250000)⟩⟩, .regular ⟨.polynomial 24,[19, 14, 94],⟨areaIndex (4,5,9),true,(71481/200000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(599789/1000000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (1,2,5),true,(431961/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(431961/1000000)⟩, ⟨areaIndex (4,5,9),false,(599789/1000000)⟩, ⟨areaIndex (4,5,9),true,(71481/200000)⟩,
   ⟨areaIndex (5,7,9),false,(120631/250000)⟩, ⟨areaIndex (3,4,9),true,(280277/1000000)⟩, ⟨areaIndex (2,5,7),true,(97591/250000)⟩,
   ⟨areaIndex (2,4,5),true,(78203/200000)⟩, ⟨areaIndex (1,4,5),true,(94837/250000)⟩, ⟨areaIndex (1,3,9),true,(459597/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(431961/1000000)⟩, ⟨areaIndex (0,5,7),true,(298973/1000000)⟩, ⟨areaIndex (0,1,4),true,(84067/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[96, 117, 129, 14, 13, 12, 100],⟨areaIndex (7,8,9),true,(153609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[94, 112, 120, 21, 15, 22, 131],⟨areaIndex (0,7,8),true,(112627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[95, 113, 121, 22, 9, 8, 108],⟨areaIndex (4,5,7),true,(42827/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[92, 25, 28, 120, 23, 19, 8],⟨areaIndex (2,7,8),true,(184077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[59, 36, 34, 82, 13, 4, 126],⟨areaIndex (1,2,7),true,(17137/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[8, 4, 102, 104, 15, 33],⟨areaIndex (0,5,8),true,(50621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[9, 5, 103, 105, 112, 111, 10],⟨areaIndex (3,4,8),true,(25819/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 6, 104, 106, 85, 45],⟨areaIndex (3,5,8),true,(44303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[11, 7, 105, 107, 5, 10],⟨areaIndex (4,5,8),true,(50951/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[12, 8, 106, 108, 10, 109],⟨areaIndex (4,8,9),false,(350663/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[140, 4, 2],⟨areaIndex (0,3,5),true,(185727/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 9, 110],⟨areaIndex (0,5,7),true,(306869/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(306869/1000000)⟩, ⟨areaIndex (0,3,5),true,(185727/500000)⟩, ⟨areaIndex (4,8,9),false,(350663/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(50951/500000)⟩, ⟨areaIndex (3,5,8),true,(44303/250000)⟩, ⟨areaIndex (3,4,8),true,(25819/200000)⟩,
   ⟨areaIndex (0,5,8),true,(50621/500000)⟩, ⟨areaIndex (1,2,7),true,(17137/62500)⟩, ⟨areaIndex (2,7,8),true,(184077/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(42827/250000)⟩, ⟨areaIndex (0,7,8),true,(112627/1000000)⟩, ⟨areaIndex (7,8,9),true,(153609/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[7, 131, 123],⟨areaIndex (1,2,3),true,(14381/31250)⟩⟩, .regular ⟨.polynomial 35,[4, 30, 110],⟨areaIndex (4,5,9),true,(180197/500000)⟩⟩,
   .regular ⟨.polynomial 36,[113, 111, 13],⟨areaIndex (5,7,9),true,(339609/1000000)⟩⟩, .regular ⟨.polynomial 3,[15, 125, 137, 127, 108],⟨areaIndex (2,5,9),true,(163017/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[151, 54, 5, 126, 69],⟨areaIndex (0,3,9),true,(96053/200000)⟩⟩, .regular ⟨.polynomial 38,[154, 129, 6, 17, 108],⟨areaIndex (0,2,5),true,(117871/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 56, 7, 2, 71],⟨areaIndex (0,5,9),true,(25109/100000)⟩⟩, .regular ⟨.polynomial 40,[7, 116, 0, 118, 22],⟨areaIndex (0,5,8),true,(107539/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 58, 140, 4, 73],⟨areaIndex (1,5,9),true,(11969/25000)⟩⟩, .regular ⟨.polynomial 42,[141, 118, 0, 13, 76],⟨areaIndex (1,5,8),true,(12531/62500)⟩⟩,
   .regular ⟨.polynomial 8,[134, 119, 6, 14, 77],⟨areaIndex (2,5,8),true,(25881/200000)⟩⟩, .regular ⟨.polynomial 43,[20, 120, 9, 122, 26],⟨areaIndex (4,5,8),true,(51239/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(51239/500000)⟩, ⟨areaIndex (2,5,8),true,(25881/200000)⟩, ⟨areaIndex (1,5,8),true,(12531/62500)⟩,
   ⟨areaIndex (1,5,9),true,(11969/25000)⟩, ⟨areaIndex (0,5,8),true,(107539/1000000)⟩, ⟨areaIndex (0,5,9),true,(25109/100000)⟩,
   ⟨areaIndex (0,2,5),true,(117871/500000)⟩, ⟨areaIndex (0,3,9),true,(96053/200000)⟩, ⟨areaIndex (2,5,9),true,(163017/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(339609/1000000)⟩, ⟨areaIndex (4,5,9),true,(180197/500000)⟩, ⟨areaIndex (1,2,3),true,(14381/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 57,[11, 4, 136, 38, 24, 154, 115],⟨areaIndex (0,2,8),true,(209621/1000000)⟩⟩, .regular ⟨.polynomial 45,[103, 147, 10, 12, 55, 25, 80],⟨areaIndex (1,2,7),true,(275153/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[138, 126, 10, 131, 136, 23, 81],⟨areaIndex (2,4,7),true,(26441/200000)⟩⟩, .regular ⟨.polynomial 58,[35, 156, 10, 144, 163, 20, 17],⟨areaIndex (0,1,3),true,(285967/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 4, 140, 145, 28, 21, 119],⟨areaIndex (2,4,8),true,(177639/1000000)⟩⟩, .regular ⟨.polynomial 59,[67, 146, 8, 22, 37, 5, 120],⟨areaIndex (4,8,9),true,(88301/500000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 127, 147, 11, 159, 9, 31],⟨areaIndex (0,1,8),true,(82653/500000)⟩⟩, .regular ⟨.polynomial 50,[166, 16, 20, 138, 13, 61, 84],⟨areaIndex (0,7,9),true,(8573/31250)⟩⟩,
   .regular ⟨.polynomial 18,[19, 17, 152, 139, 32, 62, 85],⟨areaIndex (1,7,9),true,(297653/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 162, 150],⟨areaIndex (0,1,4),true,(175653/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 32, 133],⟨areaIndex (0,5,7),true,(156583/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 154, 146],⟨areaIndex (1,2,3),true,(461153/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(461153/1000000)⟩, ⟨areaIndex (0,5,7),true,(156583/500000)⟩, ⟨areaIndex (0,1,4),true,(175653/500000)⟩,
   ⟨areaIndex (1,7,9),true,(297653/1000000)⟩, ⟨areaIndex (0,7,9),true,(8573/31250)⟩, ⟨areaIndex (0,1,8),true,(82653/500000)⟩,
   ⟨areaIndex (4,8,9),true,(88301/500000)⟩, ⟨areaIndex (2,4,8),true,(177639/1000000)⟩, ⟨areaIndex (0,1,3),true,(285967/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(26441/200000)⟩, ⟨areaIndex (1,2,7),true,(275153/1000000)⟩, ⟨areaIndex (0,2,8),true,(209621/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[155, 3, 66],⟨areaIndex (1,3,9),true,(48493/100000)⟩⟩, .regular ⟨.polynomial 22,[154, 15, 13],⟨areaIndex (1,4,5),true,(197987/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 15, 14],⟨areaIndex (2,4,5),true,(204761/500000)⟩⟩, .regular ⟨.polynomial 53,[16, 35, 138],⟨areaIndex (2,5,7),true,(203241/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 10, 137],⟨areaIndex (4,5,9),true,(4651/12500)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(461153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[138, 159, 171, 11, 10, 9, 142],⟨areaIndex (7,8,9),true,(160103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[136, 154, 162, 17, 15, 178],⟨areaIndex (0,3,7),true,(114103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[137, 155, 163, 18, 13, 19, 174],⟨areaIndex (0,7,8),true,(118317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[138, 156, 164, 19, 7, 6, 151],⟨areaIndex (4,5,7),true,(11001/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[135, 22, 24, 163, 20, 19, 6],⟨areaIndex (2,7,8),true,(96187/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[102, 32, 77, 125, 11, 5, 169],⟨areaIndex (1,2,7),true,(295951/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(295951/1000000)⟩, ⟨areaIndex (2,7,8),true,(96187/500000)⟩, ⟨areaIndex (4,5,7),true,(11001/62500)⟩,
   ⟨areaIndex (0,7,8),true,(118317/1000000)⟩, ⟨areaIndex (0,3,7),true,(114103/1000000)⟩, ⟨areaIndex (7,8,9),true,(160103/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(461153/1000000)⟩, ⟨areaIndex (4,5,9),true,(4651/12500)⟩, ⟨areaIndex (2,5,7),true,(203241/500000)⟩,
   ⟨areaIndex (2,4,5),true,(204761/500000)⟩, ⟨areaIndex (1,4,5),true,(197987/500000)⟩, ⟨areaIndex (1,3,9),true,(48493/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[51, 5, 145, 147, 13, 29],⟨areaIndex (0,5,8),true,(6797/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[52, 6, 146, 148, 3, 8],⟨areaIndex (4,5,8),true,(52819/500000)⟩⟩,
   .regular ⟨.polynomial 33,[180, 1, 42],⟨areaIndex (0,3,5),true,(94741/250000)⟩⟩, .regular ⟨.polynomial 60,[7, 19, 81],⟨areaIndex (0,3,9),true,(120679/250000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 7, 151],⟨areaIndex (0,5,7),true,(320069/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 172, 164],⟨areaIndex (1,2,3),true,(481951/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 24, 151],⟨areaIndex (4,5,9),true,(9381/25000)⟩⟩, .regular ⟨.polynomial 36,[154, 152, 12],⟨areaIndex (5,7,9),true,(346103/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[195, 19, 28, 178, 149],⟨areaIndex (0,1,9),true,(12913/125000)⟩⟩, .regular ⟨.polynomial 3,[15, 167, 179, 169, 150],⟨areaIndex (2,5,9),true,(166929/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[195, 170, 7, 16, 149],⟨areaIndex (0,2,5),true,(15637/62500)⟩⟩, .regular ⟨.polynomial 39,[0, 97, 8, 1, 112],⟨areaIndex (0,5,9),true,(265373/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(265373/1000000)⟩, ⟨areaIndex (0,2,5),true,(15637/62500)⟩, ⟨areaIndex (2,5,9),true,(166929/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(12913/125000)⟩, ⟨areaIndex (5,7,9),true,(346103/1000000)⟩, ⟨areaIndex (4,5,9),true,(9381/25000)⟩,
   ⟨areaIndex (1,2,3),true,(481951/1000000)⟩, ⟨areaIndex (0,5,7),true,(320069/1000000)⟩, ⟨areaIndex (0,3,9),true,(120679/250000)⟩,
   ⟨areaIndex (0,3,5),true,(94741/250000)⟩, ⟨areaIndex (4,5,8),true,(52819/500000)⟩, ⟨areaIndex (0,5,8),true,(6797/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[7, 157, 0, 159, 63],⟨areaIndex (0,5,8),true,(28209/250000)⟩⟩, .regular ⟨.polynomial 41,[19, 99, 181, 3, 114],⟨areaIndex (1,5,9),true,(504969/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[182, 159, 0, 54, 117],⟨areaIndex (1,5,8),true,(206397/1000000)⟩⟩, .regular ⟨.polynomial 8,[175, 160, 5, 55, 118],⟨areaIndex (2,5,8),true,(65143/500000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 161, 9, 163, 67],⟨areaIndex (4,5,8),true,(106247/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 4, 177, 34, 23, 195, 156],⟨areaIndex (0,2,8),true,(11461/50000)⟩⟩,
   .regular ⟨.polynomial 48,[178, 166, 8, 171, 176, 20, 121],⟨areaIndex (2,4,7),true,(133223/1000000)⟩⟩, .regular ⟨.polynomial 58,[30, 196, 15, 184, 10, 60, 57],⟨areaIndex (0,1,3),true,(147331/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 3, 180, 185, 26, 61, 159],⟨areaIndex (2,4,8),true,(46383/250000)⟩⟩, .regular ⟨.polynomial 59,[107, 186, 7, 62, 32, 4, 160],⟨areaIndex (4,8,9),true,(184487/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 167, 187, 10, 199, 8, 71],⟨areaIndex (0,1,8),true,(43479/250000)⟩⟩, .regular ⟨.polynomial 50,[206, 15, 20, 178, 12, 101, 124],⟨areaIndex (0,7,9),true,(280657/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(280657/1000000)⟩, ⟨areaIndex (0,1,8),true,(43479/250000)⟩, ⟨areaIndex (4,8,9),true,(184487/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(46383/250000)⟩, ⟨areaIndex (0,1,3),true,(147331/500000)⟩, ⟨areaIndex (2,4,7),true,(133223/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(11461/50000)⟩, ⟨areaIndex (4,5,8),true,(106247/1000000)⟩, ⟨areaIndex (2,5,8),true,(65143/500000)⟩,
   ⟨areaIndex (1,5,8),true,(206397/1000000)⟩, ⟨areaIndex (1,5,9),true,(504969/1000000)⟩, ⟨areaIndex (0,5,8),true,(28209/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[18, 16, 192, 179, 30, 102, 125],⟨areaIndex (1,7,9),true,(62457/200000)⟩⟩, .regular ⟨.polynomial 19,[2, 202, 190],⟨areaIndex (0,1,4),true,(89979/250000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 29, 173],⟨areaIndex (0,5,7),true,(324153/1000000)⟩⟩, .regular ⟨.polynomial 21,[194, 2, 105],⟨areaIndex (1,3,9),true,(249781/500000)⟩⟩,
   .regular ⟨.polynomial 22,[193, 13, 11],⟨areaIndex (1,4,5),true,(101411/250000)⟩⟩, .regular ⟨.polynomial 52,[8, 13, 12],⟨areaIndex (2,4,5),true,(84413/200000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 31, 177],⟨areaIndex (2,5,7),true,(20783/50000)⟩⟩, .regular ⟨.polynomial 24,[14, 9, 176],⟨areaIndex (4,5,9),true,(191867/500000)⟩⟩,
   .regular ⟨.polynomial 28,[26],⟨areaIndex (1,2,5),true,(481951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[177, 198, 210, 10, 9, 8, 181],⟨areaIndex (7,8,9),true,(32749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[175, 193, 201, 34, 14, 217],⟨areaIndex (0,3,7),true,(28817/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[176, 194, 202, 35, 12, 17, 213],⟨areaIndex (0,7,8),true,(122097/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(122097/1000000)⟩, ⟨areaIndex (0,3,7),true,(28817/250000)⟩, ⟨areaIndex (7,8,9),true,(32749/200000)⟩,
   ⟨areaIndex (1,2,5),true,(481951/1000000)⟩, ⟨areaIndex (4,5,9),true,(191867/500000)⟩, ⟨areaIndex (2,5,7),true,(20783/50000)⟩,
   ⟨areaIndex (2,4,5),true,(84413/200000)⟩, ⟨areaIndex (1,4,5),true,(101411/250000)⟩, ⟨areaIndex (1,3,9),true,(249781/500000)⟩,
   ⟨areaIndex (0,5,7),true,(324153/1000000)⟩, ⟨areaIndex (0,1,4),true,(89979/250000)⟩, ⟨areaIndex (1,7,9),true,(62457/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[177, 195, 203, 36, 7, 6, 190],⟨areaIndex (4,5,7),true,(11187/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[174, 20, 22, 202, 37, 18, 6],⟨areaIndex (2,7,8),true,(39697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[141, 30, 116, 164, 32, 5, 208],⟨areaIndex (1,2,7),true,(155313/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[90, 5, 184, 186, 12, 27],⟨areaIndex (0,5,8),true,(113623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[91, 6, 185, 187, 3, 8],⟨areaIndex (4,5,8),true,(108457/1000000)⟩⟩, .regular ⟨.polynomial 33,[219, 1, 81],⟨areaIndex (0,3,5),true,(76767/200000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 18, 120],⟨areaIndex (0,3,9),true,(245101/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 7, 190],⟨areaIndex (0,5,7),true,(4109/12500)⟩⟩,
   .regular ⟨.polynomial 0,[5, 211, 203],⟨areaIndex (1,2,3),true,(248313/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 23, 190],⟨areaIndex (4,5,9),true,(48243/125000)⟩⟩,
   .regular ⟨.polynomial 36,[193, 191, 12],⟨areaIndex (5,7,9),true,(69949/200000)⟩⟩, .regular ⟨.polynomial 61,[234, 19, 27, 217, 188],⟨areaIndex (0,1,9),true,(10643/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(10643/100000)⟩, ⟨areaIndex (5,7,9),true,(69949/200000)⟩, ⟨areaIndex (4,5,9),true,(48243/125000)⟩,
   ⟨areaIndex (1,2,3),true,(248313/500000)⟩, ⟨areaIndex (0,5,7),true,(4109/12500)⟩, ⟨areaIndex (0,3,9),true,(245101/500000)⟩,
   ⟨areaIndex (0,3,5),true,(76767/200000)⟩, ⟨areaIndex (4,5,8),true,(108457/1000000)⟩, ⟨areaIndex (0,5,8),true,(113623/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(155313/500000)⟩, ⟨areaIndex (2,7,8),true,(39697/200000)⟩, ⟨areaIndex (4,5,7),true,(11187/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 3,[15, 206, 218, 208, 189],⟨areaIndex (2,5,9),true,(42429/250000)⟩⟩, .regular ⟨.polynomial 38,[234, 209, 7, 16, 188],⟨areaIndex (0,2,5),true,(260523/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 136, 8, 1, 151],⟨areaIndex (0,5,9),true,(275527/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 196, 0, 198, 102],⟨areaIndex (0,5,8),true,(5823/50000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 138, 220, 3, 153],⟨areaIndex (1,5,9),true,(261821/500000)⟩⟩, .regular ⟨.polynomial 42,[221, 198, 0, 93, 156],⟨areaIndex (1,5,8),true,(105301/500000)⟩⟩,
   .regular ⟨.polynomial 8,[214, 199, 5, 94, 157],⟨areaIndex (2,5,8),true,(130913/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 200, 9, 202, 106],⟨areaIndex (4,5,8),true,(108883/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 4, 216, 33, 23, 234, 195],⟨areaIndex (0,2,8),true,(120743/500000)⟩⟩, .regular ⟨.polynomial 48,[217, 205, 8, 210, 215, 20, 160],⟨areaIndex (2,4,7),true,(8369/62500)⟩⟩,
   .regular ⟨.polynomial 58,[30, 235, 15, 223, 10, 99, 96],⟨areaIndex (0,1,3),true,(150839/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 3, 219, 224, 26, 100, 198],⟨areaIndex (2,4,8),true,(9557/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(9557/50000)⟩, ⟨areaIndex (0,1,3),true,(150839/500000)⟩, ⟨areaIndex (2,4,7),true,(8369/62500)⟩,
   ⟨areaIndex (0,2,8),true,(120743/500000)⟩, ⟨areaIndex (4,5,8),true,(108883/1000000)⟩, ⟨areaIndex (2,5,8),true,(130913/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(105301/500000)⟩, ⟨areaIndex (1,5,9),true,(261821/500000)⟩, ⟨areaIndex (0,5,8),true,(5823/50000)⟩,
   ⟨areaIndex (0,5,9),true,(275527/1000000)⟩, ⟨areaIndex (0,2,5),true,(260523/1000000)⟩, ⟨areaIndex (2,5,9),true,(42429/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 59,[146, 225, 7, 101, 32, 4, 199],⟨areaIndex (4,8,9),true,(189821/1000000)⟩⟩, .regular ⟨.polynomial 16,[35, 206, 226, 10, 238, 8, 110],⟨areaIndex (0,1,8),true,(179721/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[245, 15, 20, 217, 12, 140, 163],⟨areaIndex (0,7,9),true,(284501/1000000)⟩⟩, .regular ⟨.polynomial 18,[18, 16, 231, 218, 30, 141, 164],⟨areaIndex (1,7,9),true,(322041/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 241, 229],⟨areaIndex (0,1,4),true,(365721/1000000)⟩⟩, .regular ⟨.polynomial 62,[8, 242, 5],⟨areaIndex (0,2,4),true,(262813/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 30, 213],⟨areaIndex (0,5,7),true,(331557/1000000)⟩⟩, .regular ⟨.polynomial 21,[234, 3, 145],⟨areaIndex (1,3,9),true,(254659/500000)⟩⟩,
   .regular ⟨.polynomial 22,[233, 14, 12],⟨areaIndex (1,4,5),true,(82497/200000)⟩⟩, .regular ⟨.polynomial 52,[9, 14, 13],⟨areaIndex (2,4,5),true,(53867/125000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 32, 217],⟨areaIndex (2,5,7),true,(211199/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 10, 216],⟨areaIndex (4,5,9),true,(48963/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(48963/125000)⟩, ⟨areaIndex (2,5,7),true,(211199/500000)⟩, ⟨areaIndex (2,4,5),true,(53867/125000)⟩,
   ⟨areaIndex (1,4,5),true,(82497/200000)⟩, ⟨areaIndex (1,3,9),true,(254659/500000)⟩, ⟨areaIndex (0,5,7),true,(331557/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(262813/500000)⟩, ⟨areaIndex (0,1,4),true,(365721/1000000)⟩, ⟨areaIndex (1,7,9),true,(322041/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(284501/1000000)⟩, ⟨areaIndex (0,1,8),true,(179721/1000000)⟩, ⟨areaIndex (4,8,9),true,(189821/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[27],⟨areaIndex (1,2,5),true,(248313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[214, 232, 240, 34, 14, 256],⟨areaIndex (0,3,7),true,(7263/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[215, 233, 241, 35, 12, 17, 252],⟨areaIndex (0,7,8),true,(124519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[216, 234, 242, 36, 6, 5, 229],⟨areaIndex (4,5,7),true,(90549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[213, 20, 22, 241, 37, 18, 5],⟨areaIndex (2,7,8),true,(25367/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[214, 21, 23, 242, 13, 225, 30],⟨areaIndex (7,8,9),true,(166143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[181, 31, 156, 204, 33, 5, 248],⟨areaIndex (1,2,7),true,(5011/15625)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[130, 1, 224, 226, 12, 28],⟨areaIndex (0,5,8),true,(117007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[131, 2, 225, 227, 4, 8],⟨areaIndex (4,5,8),true,(110399/1000000)⟩⟩, .regular ⟨.polynomial 33,[259, 1, 121],⟨areaIndex (0,3,5),true,(387219/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 19, 160],⟨areaIndex (0,3,9),true,(247493/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 8, 230],⟨areaIndex (0,5,7),true,(167263/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(167263/500000)⟩, ⟨areaIndex (0,3,9),true,(247493/500000)⟩, ⟨areaIndex (0,3,5),true,(387219/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(110399/1000000)⟩, ⟨areaIndex (0,5,8),true,(117007/1000000)⟩, ⟨areaIndex (1,2,7),true,(5011/15625)⟩,
   ⟨areaIndex (7,8,9),true,(166143/1000000)⟩, ⟨areaIndex (2,7,8),true,(25367/125000)⟩, ⟨areaIndex (4,5,7),true,(90549/500000)⟩,
   ⟨areaIndex (0,7,8),true,(124519/1000000)⟩, ⟨areaIndex (0,3,7),true,(7263/62500)⟩, ⟨areaIndex (1,2,5),true,(248313/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[5, 251, 243],⟨areaIndex (1,2,3),true,(31669/62500)⟩⟩, .regular ⟨.polynomial 35,[4, 24, 230],⟨areaIndex (4,5,9),true,(19661/50000)⟩⟩,
   .regular ⟨.polynomial 36,[233, 231, 8],⟨areaIndex (5,7,9),true,(352143/1000000)⟩⟩, .regular ⟨.polynomial 61,[274, 19, 28, 257, 228],⟨areaIndex (0,1,9),true,(54339/500000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 246, 258, 248, 229],⟨areaIndex (2,5,9),true,(171683/1000000)⟩⟩, .regular ⟨.polynomial 38,[274, 249, 7, 16, 228],⟨areaIndex (0,2,5),true,(267909/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 176, 8, 1, 191],⟨areaIndex (0,5,9),true,(11311/40000)⟩⟩, .regular ⟨.polynomial 40,[7, 236, 0, 238, 142],⟨areaIndex (0,5,8),true,(1859/15625)⟩⟩,
   .regular ⟨.polynomial 41,[19, 178, 260, 3, 193],⟨areaIndex (1,5,9),true,(268409/500000)⟩⟩, .regular ⟨.polynomial 42,[261, 238, 0, 133, 196],⟨areaIndex (1,5,8),true,(3337/15625)⟩⟩,
   .regular ⟨.polynomial 8,[254, 239, 5, 134, 197],⟨areaIndex (2,5,8),true,(32839/250000)⟩⟩, .regular ⟨.polynomial 43,[19, 240, 9, 242, 146],⟨areaIndex (4,5,8),true,(27673/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(27673/250000)⟩, ⟨areaIndex (2,5,8),true,(32839/250000)⟩, ⟨areaIndex (1,5,8),true,(3337/15625)⟩,
   ⟨areaIndex (1,5,9),true,(268409/500000)⟩, ⟨areaIndex (0,5,8),true,(1859/15625)⟩, ⟨areaIndex (0,5,9),true,(11311/40000)⟩,
   ⟨areaIndex (0,2,5),true,(267909/1000000)⟩, ⟨areaIndex (2,5,9),true,(171683/1000000)⟩, ⟨areaIndex (0,1,9),true,(54339/500000)⟩,
   ⟨areaIndex (5,7,9),true,(352143/1000000)⟩, ⟨areaIndex (4,5,9),true,(19661/50000)⟩, ⟨areaIndex (1,2,3),true,(31669/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 57,[11, 4, 256, 34, 23, 274, 235],⟨areaIndex (0,2,8),true,(249937/1000000)⟩⟩, .regular ⟨.polynomial 63,[284, 250, 31, 264, 32, 256, 237],⟨areaIndex (0,3,7),true,(14757/125000)⟩⟩,
   .regular ⟨.polynomial 48,[258, 246, 9, 251, 256, 22, 201],⟨areaIndex (2,4,7),true,(67193/500000)⟩⟩, .regular ⟨.polynomial 58,[31, 276, 16, 264, 11, 140, 137],⟨areaIndex (0,1,3),true,(153181/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 4, 260, 265, 27, 141, 239],⟨areaIndex (2,4,8),true,(195087/1000000)⟩⟩, .regular ⟨.polynomial 59,[187, 266, 8, 142, 33, 5, 240],⟨areaIndex (4,8,9),true,(193543/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 247, 267, 11, 279, 9, 151],⟨areaIndex (0,1,8),true,(45947/250000)⟩⟩, .regular ⟨.polynomial 50,[286, 16, 21, 258, 13, 181, 204],⟨areaIndex (0,7,9),true,(287111/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 17, 272, 259, 31, 182, 205],⟨areaIndex (1,7,9),true,(41099/125000)⟩⟩, .regular ⟨.polynomial 19,[2, 282, 270],⟨areaIndex (0,1,4),true,(92447/250000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 283, 5],⟨areaIndex (0,2,4),true,(67253/125000)⟩⟩, .regular ⟨.polynomial 64,[9, 3, 185],⟨areaIndex (0,3,9),true,(124861/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(124861/250000)⟩, ⟨areaIndex (0,2,4),true,(67253/125000)⟩, ⟨areaIndex (0,1,4),true,(92447/250000)⟩,
   ⟨areaIndex (1,7,9),true,(41099/125000)⟩, ⟨areaIndex (0,7,9),true,(287111/1000000)⟩, ⟨areaIndex (0,1,8),true,(45947/250000)⟩,
   ⟨areaIndex (4,8,9),true,(193543/1000000)⟩, ⟨areaIndex (2,4,8),true,(195087/1000000)⟩, ⟨areaIndex (0,1,3),true,(153181/500000)⟩,
   ⟨areaIndex (2,4,7),true,(67193/500000)⟩, ⟨areaIndex (0,3,7),true,(14757/125000)⟩, ⟨areaIndex (0,2,8),true,(249937/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[16, 33, 255],⟨areaIndex (0,5,7),true,(67299/200000)⟩⟩, .regular ⟨.polynomial 21,[276, 4, 187],⟨areaIndex (1,3,9),true,(516069/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[275, 16, 14],⟨areaIndex (1,4,5),true,(20863/50000)⟩⟩, .regular ⟨.polynomial 52,[10, 16, 15],⟨areaIndex (2,4,5),true,(87427/200000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 35, 259],⟨areaIndex (2,5,7),true,(106823/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 11, 258],⟨areaIndex (4,5,9),true,(79447/200000)⟩⟩,
   .regular ⟨.polynomial 28,[29],⟨areaIndex (1,2,5),true,(31669/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[256, 274, 282, 36, 12, 18, 293],⟨areaIndex (0,7,8),true,(31549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[257, 275, 283, 37, 5, 4, 270],⟨areaIndex (4,5,7),true,(22821/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[258, 276, 284, 38, 24, 28, 220],⟨areaIndex (5,7,9),false,(481181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[255, 22, 24, 283, 39, 19, 5],⟨areaIndex (2,7,8),true,(206103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[256, 23, 25, 284, 14, 267, 32],⟨areaIndex (7,8,9),true,(84109/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(84109/500000)⟩, ⟨areaIndex (2,7,8),true,(206103/1000000)⟩, ⟨areaIndex (5,7,9),false,(481181/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(22821/125000)⟩, ⟨areaIndex (0,7,8),true,(31549/250000)⟩, ⟨areaIndex (1,2,5),true,(31669/62500)⟩,
   ⟨areaIndex (4,5,9),true,(79447/200000)⟩, ⟨areaIndex (2,5,7),true,(106823/250000)⟩, ⟨areaIndex (2,4,5),true,(87427/200000)⟩,
   ⟨areaIndex (1,4,5),true,(20863/50000)⟩, ⟨areaIndex (1,3,9),true,(516069/1000000)⟩, ⟨areaIndex (0,5,7),true,(67299/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[223, 33, 198, 246, 35, 5, 290],⟨areaIndex (1,2,7),true,(6553/20000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[3, 1, 266, 268, 12, 30],⟨areaIndex (0,5,8),true,(119689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 267, 269, 276, 275, 174],⟨areaIndex (3,4,8),true,(25839/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 268, 270, 249, 209],⟨areaIndex (3,5,8),true,(177707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[6, 4, 269, 271, 7, 10],⟨areaIndex (4,5,8),true,(112061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[7, 5, 270, 272, 174, 273],⟨areaIndex (4,8,9),false,(349967/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[304, 4, 2],⟨areaIndex (0,3,5),true,(97599/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 11, 274],⟨areaIndex (0,5,7),true,(67777/200000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 295, 287],⟨areaIndex (1,2,3),true,(10273/20000)⟩⟩, .regular ⟨.polynomial 35,[4, 27, 274],⟨areaIndex (4,5,9),true,(99651/250000)⟩⟩,
   .regular ⟨.polynomial 36,[277, 275, 10],⟨areaIndex (5,7,9),true,(177109/500000)⟩⟩, .regular ⟨.polynomial 61,[318, 21, 31, 301, 272],⟨areaIndex (0,1,9),true,(11021/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(11021/100000)⟩, ⟨areaIndex (5,7,9),true,(177109/500000)⟩, ⟨areaIndex (4,5,9),true,(99651/250000)⟩,
   ⟨areaIndex (1,2,3),true,(10273/20000)⟩, ⟨areaIndex (0,5,7),true,(67777/200000)⟩, ⟨areaIndex (0,3,5),true,(97599/250000)⟩,
   ⟨areaIndex (4,8,9),false,(349967/1000000)⟩, ⟨areaIndex (4,5,8),true,(112061/1000000)⟩, ⟨areaIndex (3,5,8),true,(177707/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25839/200000)⟩, ⟨areaIndex (0,5,8),true,(119689/1000000)⟩, ⟨areaIndex (1,2,7),true,(6553/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[17, 290, 302, 292, 273],⟨areaIndex (2,5,9),true,(173033/1000000)⟩⟩, .regular ⟨.polynomial 38,[318, 293, 6, 18, 272],⟨areaIndex (0,2,5),true,(273477/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 220, 7, 1, 235],⟨areaIndex (0,5,9),true,(288311/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 280, 0, 282, 17],⟨areaIndex (0,5,8),true,(6061/50000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 222, 304, 3, 237],⟨areaIndex (1,5,9),true,(109173/200000)⟩⟩, .regular ⟨.polynomial 42,[305, 282, 0, 13, 240],⟨areaIndex (1,5,8),true,(53987/250000)⟩⟩,
   .regular ⟨.polynomial 8,[298, 283, 5, 14, 241],⟨areaIndex (2,5,8),true,(131769/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 284, 9, 286, 21],⟨areaIndex (4,5,8),true,(4493/40000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 4, 300, 37, 25, 318, 279],⟨areaIndex (0,2,8),true,(51221/200000)⟩⟩, .regular ⟨.polynomial 63,[328, 294, 34, 308, 35, 300, 281],⟨areaIndex (0,3,7),true,(120031/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[302, 290, 9, 295, 300, 25, 245],⟨areaIndex (2,4,7),true,(134719/1000000)⟩⟩, .regular ⟨.polynomial 58,[33, 320, 35, 308, 11, 20, 17],⟨areaIndex (0,1,3),true,(310547/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(310547/1000000)⟩, ⟨areaIndex (2,4,7),true,(134719/1000000)⟩, ⟨areaIndex (0,3,7),true,(120031/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(51221/200000)⟩, ⟨areaIndex (4,5,8),true,(4493/40000)⟩, ⟨areaIndex (2,5,8),true,(131769/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(53987/250000)⟩, ⟨areaIndex (1,5,9),true,(109173/200000)⟩, ⟨areaIndex (0,5,8),true,(6061/50000)⟩,
   ⟨areaIndex (0,5,9),true,(288311/1000000)⟩, ⟨areaIndex (0,2,5),true,(273477/1000000)⟩, ⟨areaIndex (2,5,9),true,(173033/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[15, 4, 304, 309, 29, 21, 283],⟨areaIndex (2,4,8),true,(49519/250000)⟩⟩, .regular ⟨.polynomial 59,[231, 310, 8, 22, 35, 5, 284],⟨areaIndex (4,8,9),true,(196383/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 291, 311, 11, 323, 9, 195],⟨areaIndex (0,1,8),true,(4667/25000)⟩⟩, .regular ⟨.polynomial 50,[330, 16, 20, 302, 13, 225, 248],⟨areaIndex (0,7,9),true,(289309/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 17, 316, 303, 33, 226, 249],⟨areaIndex (1,7,9),true,(333711/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 326, 314],⟨areaIndex (0,1,4),true,(9317/25000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 327, 5],⟨areaIndex (0,2,4),true,(547181/1000000)⟩⟩, .regular ⟨.polynomial 64,[9, 3, 229],⟨areaIndex (0,3,9),true,(503617/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 36, 299],⟨areaIndex (0,5,7),true,(5319/15625)⟩⟩, .regular ⟨.polynomial 21,[320, 4, 231],⟨areaIndex (1,3,9),true,(130247/250000)⟩⟩,
   .regular ⟨.polynomial 22,[319, 16, 14],⟨areaIndex (1,4,5),true,(421273/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 16, 15],⟨areaIndex (2,4,5),true,(44217/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(44217/100000)⟩, ⟨areaIndex (1,4,5),true,(421273/1000000)⟩, ⟨areaIndex (1,3,9),true,(130247/250000)⟩,
   ⟨areaIndex (0,5,7),true,(5319/15625)⟩, ⟨areaIndex (0,3,9),true,(503617/1000000)⟩, ⟨areaIndex (0,2,4),true,(547181/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(9317/25000)⟩, ⟨areaIndex (1,7,9),true,(333711/1000000)⟩, ⟨areaIndex (0,7,9),true,(289309/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4667/25000)⟩, ⟨areaIndex (4,8,9),true,(196383/1000000)⟩, ⟨areaIndex (2,4,8),true,(49519/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[17, 37, 303],⟨areaIndex (2,5,7),true,(53859/125000)⟩⟩, .regular ⟨.polynomial 24,[17, 11, 302],⟨areaIndex (4,5,9),true,(100427/250000)⟩⟩,
   .regular ⟨.polynomial 28,[29],⟨areaIndex (1,2,5),true,(10273/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[300, 318, 326, 38, 12, 18, 337],⟨areaIndex (0,7,8),true,(12741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[301, 319, 327, 39, 5, 4, 314],⟨areaIndex (4,5,7),true,(183781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[302, 320, 328, 40, 24, 28, 264],⟨areaIndex (5,7,9),false,(479787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[299, 22, 24, 327, 41, 19, 5],⟨areaIndex (2,7,8),true,(208457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[300, 23, 25, 328, 14, 311, 32],⟨areaIndex (7,8,9),true,(21239/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[267, 33, 242, 290, 35, 5, 334],⟨areaIndex (1,2,7),true,(332699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[3, 1, 310, 312, 12, 30],⟨areaIndex (0,5,8),true,(121869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 311, 313, 320, 319, 218],⟨areaIndex (3,4,8),true,(129301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 312, 314, 293, 253],⟨areaIndex (3,5,8),true,(178223/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(178223/1000000)⟩, ⟨areaIndex (3,4,8),true,(129301/1000000)⟩, ⟨areaIndex (0,5,8),true,(121869/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(332699/1000000)⟩, ⟨areaIndex (7,8,9),true,(21239/125000)⟩, ⟨areaIndex (2,7,8),true,(208457/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(479787/1000000)⟩, ⟨areaIndex (4,5,7),true,(183781/1000000)⟩, ⟨areaIndex (0,7,8),true,(12741/100000)⟩,
   ⟨areaIndex (1,2,5),true,(10273/20000)⟩, ⟨areaIndex (4,5,9),true,(100427/250000)⟩, ⟨areaIndex (2,5,7),true,(53859/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[6, 4, 313, 315, 7, 10],⟨areaIndex (4,5,8),true,(7093/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[7, 5, 314, 316, 218, 317],⟨areaIndex (4,8,9),false,(349241/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[348, 4, 2],⟨areaIndex (0,3,5),true,(98273/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 11, 318],⟨areaIndex (0,5,7),true,(342279/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 339, 331],⟨areaIndex (1,2,3),true,(518699/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 27, 318],⟨areaIndex (4,5,9),true,(402871/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[321, 319, 10],⟨areaIndex (5,7,9),true,(44489/125000)⟩⟩, .regular ⟨.polynomial 61,[362, 21, 31, 345, 316],⟨areaIndex (0,1,9),true,(11143/100000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 334, 346, 336, 317],⟨areaIndex (2,5,9),true,(43491/250000)⟩⟩, .regular ⟨.polynomial 38,[362, 337, 6, 18, 316],⟨areaIndex (0,2,5),true,(138807/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 264, 7, 1, 279],⟨areaIndex (0,5,9),true,(18279/62500)⟩⟩, .regular ⟨.polynomial 40,[7, 324, 0, 326, 17],⟨areaIndex (0,5,8),true,(30759/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30759/250000)⟩, ⟨areaIndex (0,5,9),true,(18279/62500)⟩, ⟨areaIndex (0,2,5),true,(138807/500000)⟩,
   ⟨areaIndex (2,5,9),true,(43491/250000)⟩, ⟨areaIndex (0,1,9),true,(11143/100000)⟩, ⟨areaIndex (5,7,9),true,(44489/125000)⟩,
   ⟨areaIndex (4,5,9),true,(402871/1000000)⟩, ⟨areaIndex (1,2,3),true,(518699/1000000)⟩, ⟨areaIndex (0,5,7),true,(342279/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(98273/250000)⟩, ⟨areaIndex (4,8,9),false,(349241/1000000)⟩, ⟨areaIndex (4,5,8),true,(7093/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[21, 266, 348, 3, 281],⟨areaIndex (1,5,9),true,(276051/500000)⟩⟩, .regular ⟨.polynomial 42,[349, 326, 0, 13, 284],⟨areaIndex (1,5,8),true,(217719/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[342, 327, 5, 14, 285],⟨areaIndex (2,5,8),true,(132093/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 328, 9, 330, 21],⟨areaIndex (4,5,8),true,(56857/500000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 4, 344, 37, 25, 362, 323],⟨areaIndex (0,2,8),true,(130309/500000)⟩⟩, .regular ⟨.polynomial 63,[372, 338, 34, 352, 35, 344, 325],⟨areaIndex (0,3,7),true,(30369/250000)⟩⟩,
   .regular ⟨.polynomial 48,[346, 334, 9, 339, 344, 25, 289],⟨areaIndex (2,4,7),true,(33743/250000)⟩⟩, .regular ⟨.polynomial 58,[33, 364, 35, 352, 11, 20, 17],⟨areaIndex (0,1,3),true,(314099/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 4, 348, 353, 29, 21, 327],⟨areaIndex (2,4,8),true,(100169/500000)⟩⟩, .regular ⟨.polynomial 59,[275, 354, 8, 22, 35, 5, 328],⟨areaIndex (4,8,9),true,(39709/200000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 335, 355, 11, 367, 9, 239],⟨areaIndex (0,1,8),true,(188739/1000000)⟩⟩, .regular ⟨.polynomial 50,[374, 16, 20, 346, 13, 269, 292],⟨areaIndex (0,7,9),true,(4548/15625)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(4548/15625)⟩, ⟨areaIndex (0,1,8),true,(188739/1000000)⟩, ⟨areaIndex (4,8,9),true,(39709/200000)⟩,
   ⟨areaIndex (2,4,8),true,(100169/500000)⟩, ⟨areaIndex (0,1,3),true,(314099/1000000)⟩, ⟨areaIndex (2,4,7),true,(33743/250000)⟩,
   ⟨areaIndex (0,3,7),true,(30369/250000)⟩, ⟨areaIndex (0,2,8),true,(130309/500000)⟩, ⟨areaIndex (4,5,8),true,(56857/500000)⟩,
   ⟨areaIndex (2,5,8),true,(132093/1000000)⟩, ⟨areaIndex (1,5,8),true,(217719/1000000)⟩, ⟨areaIndex (1,5,9),true,(276051/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 18,[19, 17, 360, 347, 33, 270, 293],⟨areaIndex (1,7,9),true,(168687/500000)⟩⟩, .regular ⟨.polynomial 19,[2, 370, 358],⟨areaIndex (0,1,4),true,(374739/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 2, 272],⟨areaIndex (0,3,9),true,(20273/40000)⟩⟩, .regular ⟨.polynomial 51,[15, 35, 342],⟨areaIndex (0,5,7),true,(171723/500000)⟩⟩,
   .regular ⟨.polynomial 21,[363, 3, 274],⟨areaIndex (1,3,9),true,(524651/1000000)⟩⟩, .regular ⟨.polynomial 22,[362, 15, 13],⟨areaIndex (1,4,5),true,(424433/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 15, 14],⟨areaIndex (2,4,5),true,(89229/200000)⟩⟩, .regular ⟨.polynomial 53,[16, 36, 346],⟨areaIndex (2,5,7),true,(8671/20000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 10, 345],⟨areaIndex (4,5,9),true,(405259/1000000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (1,2,5),true,(518699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[343, 361, 369, 37, 11, 17, 380],⟨areaIndex (0,7,8),true,(128291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[344, 362, 370, 38, 5, 4, 357],⟨areaIndex (4,5,7),true,(184737/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(184737/1000000)⟩, ⟨areaIndex (0,7,8),true,(128291/1000000)⟩, ⟨areaIndex (1,2,5),true,(518699/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(405259/1000000)⟩, ⟨areaIndex (2,5,7),true,(8671/20000)⟩, ⟨areaIndex (2,4,5),true,(89229/200000)⟩,
   ⟨areaIndex (1,4,5),true,(424433/1000000)⟩, ⟨areaIndex (1,3,9),true,(524651/1000000)⟩, ⟨areaIndex (0,5,7),true,(171723/500000)⟩,
   ⟨areaIndex (0,3,9),true,(20273/40000)⟩, ⟨areaIndex (0,1,4),true,(374739/1000000)⟩, ⟨areaIndex (1,7,9),true,(168687/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[345, 363, 371, 39, 23, 27, 307],⟨areaIndex (5,7,9),false,(478827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[342, 21, 23, 370, 40, 18, 5],⟨areaIndex (2,7,8),true,(210267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[343, 22, 24, 371, 13, 354, 31],⟨areaIndex (7,8,9),true,(171273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[310, 32, 285, 333, 34, 5, 377],⟨areaIndex (1,2,7),true,(84123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[3, 1, 353, 355, 12, 29],⟨areaIndex (0,5,8),true,(123509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 354, 356, 363, 362, 261],⟨areaIndex (3,4,8),true,(129373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 355, 357, 336, 296],⟨areaIndex (3,5,8),true,(8929/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[6, 4, 356, 358, 7, 10],⟨areaIndex (4,5,8),true,(114591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[7, 5, 357, 359, 261, 360],⟨areaIndex (4,8,9),false,(348739/1000000)⟩⟩, .regular ⟨.polynomial 33,[391, 4, 2],⟨areaIndex (0,3,5),true,(395089/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 11, 361],⟨areaIndex (0,5,7),true,(431/1250)⟩⟩, .regular ⟨.polynomial 0,[7, 382, 374],⟨areaIndex (1,2,3),true,(130623/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(130623/250000)⟩, ⟨areaIndex (0,5,7),true,(431/1250)⟩, ⟨areaIndex (0,3,5),true,(395089/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(348739/1000000)⟩, ⟨areaIndex (4,5,8),true,(114591/1000000)⟩, ⟨areaIndex (3,5,8),true,(8929/50000)⟩,
   ⟨areaIndex (3,4,8),true,(129373/1000000)⟩, ⟨areaIndex (0,5,8),true,(123509/1000000)⟩, ⟨areaIndex (1,2,7),true,(84123/250000)⟩,
   ⟨areaIndex (7,8,9),true,(171273/1000000)⟩, ⟨areaIndex (2,7,8),true,(210267/1000000)⟩, ⟨areaIndex (5,7,9),false,(478827/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 65,[33, 10, 363],⟨areaIndex (2,5,7),true,(2721/6250)⟩⟩, .regular ⟨.polynomial 35,[5, 27, 362],⟨areaIndex (4,5,9),true,(50767/125000)⟩⟩,
   .regular ⟨.polynomial 36,[365, 363, 11],⟨areaIndex (5,7,9),true,(357273/1000000)⟩⟩, .regular ⟨.polynomial 61,[406, 22, 31, 389, 360],⟨areaIndex (0,1,9),true,(112397/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 375, 390, 3, 350],⟨areaIndex (2,5,9),true,(8733/50000)⟩⟩, .regular ⟨.polynomial 38,[406, 381, 7, 19, 360],⟨areaIndex (0,2,5),true,(56133/200000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 308, 8, 1, 323],⟨areaIndex (0,5,9),true,(59107/200000)⟩⟩, .regular ⟨.polynomial 40,[8, 368, 0, 370, 18],⟨areaIndex (0,5,8),true,(7773/62500)⟩⟩,
   .regular ⟨.polynomial 41,[22, 310, 392, 3, 325],⟨areaIndex (1,5,9),true,(139163/250000)⟩⟩, .regular ⟨.polynomial 42,[393, 370, 0, 14, 328],⟨areaIndex (1,5,8),true,(219001/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[386, 371, 5, 15, 329],⟨areaIndex (2,5,8),true,(13233/100000)⟩⟩, .regular ⟨.polynomial 43,[23, 372, 9, 374, 22],⟨areaIndex (4,5,8),true,(57381/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(57381/500000)⟩, ⟨areaIndex (2,5,8),true,(13233/100000)⟩, ⟨areaIndex (1,5,8),true,(219001/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(139163/250000)⟩, ⟨areaIndex (0,5,8),true,(7773/62500)⟩, ⟨areaIndex (0,5,9),true,(59107/200000)⟩,
   ⟨areaIndex (0,2,5),true,(56133/200000)⟩, ⟨areaIndex (2,5,9),true,(8733/50000)⟩, ⟨areaIndex (0,1,9),true,(112397/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(357273/1000000)⟩, ⟨areaIndex (4,5,9),true,(50767/125000)⟩, ⟨areaIndex (2,5,7),true,(2721/6250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 57,[12, 4, 388, 37, 26, 406, 367],⟨areaIndex (0,2,8),true,(131949/500000)⟩⟩, .regular ⟨.polynomial 48,[389, 377, 8, 382, 387, 25, 332],⟨areaIndex (2,4,7),true,(135167/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[33, 407, 35, 395, 10, 20, 17],⟨areaIndex (0,1,3),true,(63353/200000)⟩⟩, .regular ⟨.polynomial 49,[15, 3, 391, 396, 29, 21, 370],⟨areaIndex (2,4,8),true,(25253/125000)⟩⟩,
   .regular ⟨.polynomial 59,[318, 397, 7, 22, 35, 4, 371],⟨areaIndex (4,8,9),true,(50039/250000)⟩⟩, .regular ⟨.polynomial 16,[39, 378, 398, 10, 410, 8, 282],⟨areaIndex (0,1,8),true,(1189/6250)⟩⟩,
   .regular ⟨.polynomial 50,[417, 15, 20, 389, 12, 312, 335],⟨areaIndex (0,7,9),true,(146221/500000)⟩⟩, .regular ⟨.polynomial 18,[19, 16, 403, 390, 33, 313, 336],⟨areaIndex (1,7,9),true,(340171/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 413, 401],⟨areaIndex (0,1,4),true,(4703/12500)⟩⟩, .regular ⟨.polynomial 51,[13, 34, 384],⟨areaIndex (0,5,7),true,(345659/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[405, 2, 316],⟨areaIndex (1,3,9),true,(65931/125000)⟩⟩, .regular ⟨.polynomial 22,[404, 13, 11],⟨areaIndex (1,4,5),true,(426763/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(426763/1000000)⟩, ⟨areaIndex (1,3,9),true,(65931/125000)⟩, ⟨areaIndex (0,5,7),true,(345659/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(4703/12500)⟩, ⟨areaIndex (1,7,9),true,(340171/1000000)⟩, ⟨areaIndex (0,7,9),true,(146221/500000)⟩,
   ⟨areaIndex (0,1,8),true,(1189/6250)⟩, ⟨areaIndex (4,8,9),true,(50039/250000)⟩, ⟨areaIndex (2,4,8),true,(25253/125000)⟩,
   ⟨areaIndex (0,1,3),true,(63353/200000)⟩, ⟨areaIndex (2,4,7),true,(135167/1000000)⟩, ⟨areaIndex (0,2,8),true,(131949/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 52,[8, 13, 12],⟨areaIndex (2,4,5),true,(112279/250000)⟩⟩, .regular ⟨.polynomial 53,[14, 35, 388],⟨areaIndex (2,5,7),true,(435597/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 9, 387],⟨areaIndex (4,5,9),true,(203959/500000)⟩⟩, .regular ⟨.polynomial 28,[27],⟨areaIndex (1,2,5),true,(130623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[385, 403, 411, 36, 10, 15, 422],⟨areaIndex (0,7,8),true,(32233/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[386, 404, 412, 37, 5, 4, 399],⟨areaIndex (4,5,7),true,(185447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[387, 405, 413, 38, 411, 14, 36],⟨areaIndex (4,7,8),true,(25049/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[388, 406, 414, 39, 22, 26, 350],⟨areaIndex (5,7,9),false,(119531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[385, 20, 22, 413, 40, 18, 6],⟨areaIndex (2,7,8),true,(211649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[386, 21, 23, 414, 13, 397, 30],⟨areaIndex (7,8,9),true,(172327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[353, 31, 328, 376, 34, 6, 420],⟨areaIndex (1,2,7),true,(67881/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[3, 1, 396, 398, 13, 28],⟨areaIndex (0,5,8),true,(62359/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(62359/500000)⟩, ⟨areaIndex (1,2,7),true,(67881/200000)⟩, ⟨areaIndex (7,8,9),true,(172327/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(211649/1000000)⟩, ⟨areaIndex (5,7,9),false,(119531/250000)⟩, ⟨areaIndex (4,7,8),true,(25049/200000)⟩,
   ⟨areaIndex (4,5,7),true,(185447/1000000)⟩, ⟨areaIndex (0,7,8),true,(32233/250000)⟩, ⟨areaIndex (1,2,5),true,(130623/250000)⟩,
   ⟨areaIndex (4,5,9),true,(203959/500000)⟩, ⟨areaIndex (2,5,7),true,(435597/1000000)⟩, ⟨areaIndex (2,4,5),true,(112279/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 397, 399, 406, 405, 304],⟨areaIndex (3,4,8),true,(129427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 398, 400, 379, 339],⟨areaIndex (3,5,8),true,(178843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[6, 4, 399, 401, 8, 11],⟨areaIndex (4,5,8),true,(23083/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[7, 5, 400, 402, 304, 403],⟨areaIndex (4,8,9),false,(34837/100000)⟩⟩,
   .regular ⟨.polynomial 67,[434, 433, 3],⟨areaIndex (0,3,4),true,(315427/1000000)⟩⟩, .regular ⟨.polynomial 33,[435, 5, 3],⟨areaIndex (0,3,5),true,(396561/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 13, 405],⟨areaIndex (0,5,7),true,(6933/20000)⟩⟩, .regular ⟨.polynomial 0,[8, 426, 418],⟨areaIndex (1,2,3),true,(105081/200000)⟩⟩,
   .regular ⟨.polynomial 65,[33, 11, 407],⟨areaIndex (2,5,7),true,(436979/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 28, 406],⟨areaIndex (4,5,9),true,(408571/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[409, 407, 12],⟨areaIndex (5,7,9),true,(358327/1000000)⟩⟩, .regular ⟨.polynomial 61,[450, 24, 32, 433, 404],⟨areaIndex (0,1,9),true,(113129/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(113129/1000000)⟩, ⟨areaIndex (5,7,9),true,(358327/1000000)⟩, ⟨areaIndex (4,5,9),true,(408571/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(436979/1000000)⟩, ⟨areaIndex (1,2,3),true,(105081/200000)⟩, ⟨areaIndex (0,5,7),true,(6933/20000)⟩,
   ⟨areaIndex (0,3,5),true,(396561/1000000)⟩, ⟨areaIndex (0,3,4),true,(315427/1000000)⟩, ⟨areaIndex (4,8,9),false,(34837/100000)⟩,
   ⟨areaIndex (4,5,8),true,(23083/200000)⟩, ⟨areaIndex (3,5,8),true,(178843/1000000)⟩, ⟨areaIndex (3,4,8),true,(129427/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 66,[20, 419, 434, 3, 394],⟨areaIndex (2,5,9),true,(175651/1000000)⟩⟩, .regular ⟨.polynomial 38,[450, 425, 7, 21, 404],⟨areaIndex (0,2,5),true,(56591/200000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 352, 8, 1, 367],⟨areaIndex (0,5,9),true,(298043/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 412, 0, 414, 19],⟨areaIndex (0,5,8),true,(125399/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 354, 436, 3, 369],⟨areaIndex (1,5,9),true,(22419/40000)⟩⟩, .regular ⟨.polynomial 42,[437, 414, 0, 15, 372],⟨areaIndex (1,5,8),true,(27507/125000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 415, 8, 417, 22],⟨areaIndex (4,5,8),true,(57771/500000)⟩⟩, .regular ⟨.polynomial 68,[35, 448, 36, 436, 7, 24, 15],⟨areaIndex (0,1,7),true,(13097/62500)⟩⟩,
   .regular ⟨.polynomial 16,[35, 417, 437, 5, 449, 3, 321],⟨areaIndex (0,1,8),true,(95727/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 10, 441, 428, 29, 351, 374],⟨areaIndex (1,7,9),true,(342323/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 451, 439],⟨areaIndex (0,1,4),true,(188727/500000)⟩⟩, .regular ⟨.polynomial 69,[453, 7, 21],⟨areaIndex (0,3,5),true,(198621/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(198621/500000)⟩, ⟨areaIndex (0,1,4),true,(188727/500000)⟩, ⟨areaIndex (1,7,9),true,(342323/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(95727/500000)⟩, ⟨areaIndex (0,1,7),true,(13097/62500)⟩, ⟨areaIndex (4,5,8),true,(57771/500000)⟩,
   ⟨areaIndex (1,5,8),true,(27507/125000)⟩, ⟨areaIndex (1,5,9),true,(22419/40000)⟩, ⟨areaIndex (0,5,8),true,(125399/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(298043/1000000)⟩, ⟨areaIndex (0,2,5),true,(56591/200000)⟩, ⟨areaIndex (2,5,9),true,(175651/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 51,[8, 31, 423],⟨areaIndex (0,5,7),true,(347331/1000000)⟩⟩, .regular ⟨.polynomial 22,[442, 7, 6],⟨areaIndex (1,4,5),true,(214299/500000)⟩⟩,
   .regular ⟨.polynomial 55,[381, 356, 15],⟨areaIndex (3,5,7),false,(167231/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[420, 438, 446, 28, 10, 14, 382],⟨areaIndex (5,7,9),false,(477479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[417, 9, 10, 445, 6, 428, 17],⟨areaIndex (7,8,9),true,(10821/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 0, 426, 428, 407, 367],⟨areaIndex (3,5,8),true,(44771/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(44771/250000)⟩, ⟨areaIndex (7,8,9),true,(10821/62500)⟩, ⟨areaIndex (5,7,9),false,(477479/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(167231/500000)⟩, ⟨areaIndex (1,4,5),true,(214299/500000)⟩, ⟨areaIndex (0,5,7),true,(347331/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(188727/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(13097/62500)⟩,
   ⟨areaIndex (0,3,4),true,(315427/1000000)⟩, ⟨areaIndex (0,3,5),true,(198621/500000)⟩, ⟨areaIndex (0,5,7),true,(347331/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(105081/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(214299/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(27507/125000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(280277/1000000)⟩, ⟨areaIndex (3,5,7),false,(167231/500000)⟩, ⟨areaIndex (3,5,8),true,(44771/250000)⟩,
   ⟨areaIndex (3,5,9),true,(70919/100000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(358327/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmmStage1
