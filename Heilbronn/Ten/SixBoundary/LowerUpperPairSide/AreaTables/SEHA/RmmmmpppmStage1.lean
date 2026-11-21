module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((135589/500000),(57337/100000)), ((127603/1000000),(90773/250000)), ((282111/500000),(799711/1000000)), ((416029/500000),(907/1000)), ((422629/1000000),(136447/200000)), ((416029/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4839/8000),(32429/40000)), ((70187/200000),(509953/1000000)), ((240927/1000000),(118491/250000)), ((52967/125000),(79851/125000)), ((206877/250000),(1)), ((13837/100000),(213/1000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(16030005817/25000000000)⟩, ⟨areaIndex (3,5,9),false,(196167939/250000000)⟩, ⟨areaIndex (3,4,5),false,(83971/500000)⟩,
   ⟨areaIndex (2,5,9),false,(277978643/500000000)⟩, ⟨areaIndex (2,4,5),false,(87745519299/125000000000)⟩, ⟨areaIndex (2,3,9),false,(16747602207/50000000000)⟩,
   ⟨areaIndex (2,3,5),false,(473763677/500000000)⟩, ⟨areaIndex (1,4,9),false,(41578712619/50000000000)⟩, ⟨areaIndex (1,4,5),false,(136447/200000)⟩,
   ⟨areaIndex (1,3,9),false,(67055050611/100000000000)⟩, ⟨areaIndex (0,4,9),false,(20485706647/25000000000)⟩, ⟨areaIndex (0,3,9),false,(76863/100000)⟩,
   ⟨areaIndex (0,3,7),false,(1971668727/4000000000)⟩, ⟨areaIndex (0,2,9),false,(18502065893/50000000000)⟩, ⟨areaIndex (0,2,4),false,(95981761659/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(84017758093/100000000000)⟩, ⟨areaIndex (0,1,4),false,(54607902191/100000000000)⟩, ⟨areaIndex (0,1,3),false,(17362709599/25000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(207108073563/1000000000000)⟩, ⟨areaIndex (3,5,9),true,(309529/500000)⟩, ⟨areaIndex (3,5,8),true,(773/4000)⟩,
   ⟨areaIndex (3,4,9),true,(19671496537/100000000000)⟩, ⟨areaIndex (3,4,8),true,(419198059/3125000000)⟩, ⟨areaIndex (3,4,7),true,(1073127339/8000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(416029/500000)⟩, ⟨areaIndex (1,5,9),true,(54582761021/125000000000)⟩, ⟨areaIndex (1,4,9),true,(396438541/1000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(416029/500000)⟩,
   ⟨areaIndex (1,3,4),true,(347445299/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(8367591277/50000000000)⟩,
   ⟨areaIndex (1,2,4),true,(20113/100000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(854133209/7812500000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(4042/15625)⟩,
   ⟨areaIndex (0,3,4),true,(3980318739/20000000000)⟩, ⟨areaIndex (0,2,7),true,(33786692493/200000000000)⟩, ⟨areaIndex (0,2,5),true,(570146331/3906250000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(22022555261/125000000000)⟩, ⟨areaIndex (0,1,7),true,(174206025221/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(4284349633/12500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (16030005817/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (196167939/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (83971/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (277978643/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (87745519299/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (16747602207/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473763677/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (41578712619/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (136447/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (67055050611/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (20485706647/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (76863/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (1971668727/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (18502065893/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (95981761659/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (84017758093/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (54607902191/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (17362709599/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (207108073563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (309529/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true true
      [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10])] (773/4000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (19671496537/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (419198059/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (1073127339/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (416029/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (54582761021/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (396438541/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (416029/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (347445299/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (8367591277/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (20113/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (854133209/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (4042/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (3980318739/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (33786692493/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (570146331/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (22022555261/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (174206025221/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (4284349633/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,7) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 1 3 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 2 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 1 3 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 4 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 4 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 0 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 2 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 1 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 1 2 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 2 3 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 1 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,3,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,2,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,7,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,5,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (4,7,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((86163/100000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,4,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,5,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,8,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 3 4 5 7 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 3 0 7 8 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 7 1 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 5 8 0 2 3 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 5 9 0 2 3 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,3,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,5,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,5,7,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,4,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,2,3) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 8 9 0 2 3 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,2,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,5,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,4,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 5 1 3 7 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,2,5,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,3,5,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,3,7,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,3,8,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 7 9 1 2 4 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (0,2,3,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,4,7,9)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (0,2,3) 7

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 1 4 0 3 8 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 5 0 1 4 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (2,3,5,8)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,3,8,9)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 57, 52],⟨areaIndex (3,7,8),false,(153459/500000)⟩⟩, .regular ⟨.polynomial 1,[39, 37, 30],⟨areaIndex (2,3,4),true,(16007/50000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 40, 36],⟨areaIndex (3,5,7),false,(71941/125000)⟩⟩, .regular ⟨.polynomial 3,[27, 26, 23],⟨areaIndex (4,5,9),true,(98277/250000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 56, 69, 61, 16],⟨areaIndex (0,1,8),true,(19507/200000)⟩⟩, .regular ⟨.polynomial 5,[68, 57, 66, 62, 17],⟨areaIndex (0,2,8),true,(162811/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 56, 63, 60, 17],⟨areaIndex (0,4,8),true,(2161/20000)⟩⟩, .regular ⟨.polynomial 7,[64, 58, 63, 59, 19],⟨areaIndex (0,8,9),true,(29697/200000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 42, 70, 46, 14],⟨areaIndex (0,2,7),true,(109337/500000)⟩⟩, .regular ⟨.polynomial 9,[56, 35, 53, 42, 15],⟨areaIndex (1,5,8),true,(57899/500000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 29, 43, 35, 13],⟨areaIndex (3,5,8),true,(242741/1000000)⟩⟩, .regular ⟨.polynomial 11,[68, 32, 63, 0, 10],⟨areaIndex (0,5,8),true,(101733/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(101733/1000000)⟩, ⟨areaIndex (3,5,8),true,(242741/1000000)⟩, ⟨areaIndex (1,5,8),true,(57899/500000)⟩,
   ⟨areaIndex (0,2,7),true,(109337/500000)⟩, ⟨areaIndex (0,8,9),true,(29697/200000)⟩, ⟨areaIndex (0,4,8),true,(2161/20000)⟩,
   ⟨areaIndex (0,2,8),true,(162811/1000000)⟩, ⟨areaIndex (0,1,8),true,(19507/200000)⟩, ⟨areaIndex (4,5,9),true,(98277/250000)⟩,
   ⟨areaIndex (3,5,7),false,(71941/125000)⟩, ⟨areaIndex (2,3,4),true,(16007/50000)⟩, ⟨areaIndex (3,7,8),false,(153459/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 47, 66, 58, 19],⟨areaIndex (0,2,9),true,(34181/250000)⟩⟩, .regular ⟨.polynomial 13,[67, 33, 66, 36, 13],⟨areaIndex (0,7,9),true,(35281/250000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 34, 39, 37, 14],⟨areaIndex (3,7,9),true,(1479/12500)⟩⟩, .regular ⟨.polynomial 15,[60, 9, 43, 83, 57, 78, 29],⟨areaIndex (1,3,8),true,(43493/250000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 68, 50, 73, 54, 4, 13],⟨areaIndex (0,2,8),true,(7839/40000)⟩⟩, .regular ⟨.polynomial 17,[62, 3, 46, 81, 60, 71, 28],⟨areaIndex (1,4,7),true,(178509/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 63, 41, 62, 14, 61, 27],⟨areaIndex (4,5,7),true,(54527/250000)⟩⟩, .regular ⟨.polynomial 19,[37, 64, 41, 62, 42, 3, 28],⟨areaIndex (4,7,8),true,(111011/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[78, 62, 72, 65, 77, 2, 36],⟨areaIndex (3,7,8),true,(137087/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 62, 40, 69, 53, 63, 29],⟨areaIndex (2,8,9),true,(11949/100000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 55, 50, 69, 64, 61, 26],⟨areaIndex (1,3,8),true,(188247/1000000)⟩⟩, .regular ⟨.polynomial 23,[72, 43, 61, 63, 66, 55, 24],⟨areaIndex (1,2,7),true,(1842/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1842/15625)⟩, ⟨areaIndex (1,3,8),true,(188247/1000000)⟩, ⟨areaIndex (2,8,9),true,(11949/100000)⟩,
   ⟨areaIndex (3,7,8),true,(137087/1000000)⟩, ⟨areaIndex (4,7,8),true,(111011/1000000)⟩, ⟨areaIndex (4,5,7),true,(54527/250000)⟩,
   ⟨areaIndex (1,4,7),true,(178509/1000000)⟩, ⟨areaIndex (0,2,8),true,(7839/40000)⟩, ⟨areaIndex (1,3,8),true,(43493/250000)⟩,
   ⟨areaIndex (3,7,9),true,(1479/12500)⟩, ⟨areaIndex (0,7,9),true,(35281/250000)⟩, ⟨areaIndex (0,2,9),true,(34181/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[87, 42, 61, 76, 11, 3, 35],⟨areaIndex (2,7,8),true,(119607/1000000)⟩⟩, .regular ⟨.polynomial 25,[74, 45, 69, 56, 72, 10, 31],⟨areaIndex (1,7,9),true,(32487/250000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 83, 3],⟨areaIndex (0,1,3),true,(189391/500000)⟩⟩, .regular ⟨.polynomial 27,[42, 10, 84],⟨areaIndex (2,3,8),false,(551203/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 80, 7],⟨areaIndex (0,3,7),true,(323087/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 81, 50],⟨areaIndex (0,5,7),true,(287733/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 22, 49],⟨areaIndex (0,5,9),true,(171609/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 74, 69],⟨areaIndex (1,2,3),true,(18993/62500)⟩⟩,
   .regular ⟨.polynomial 32,[65, 7, 53],⟨areaIndex (2,5,7),true,(305607/1000000)⟩⟩, .regular ⟨.polynomial 33,[66, 11, 52],⟨areaIndex (2,5,9),true,(30549/100000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 19, 52],⟨areaIndex (3,8,9),true,(348407/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 58, 55],⟨areaIndex (4,5,9),true,(101027/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(101027/250000)⟩, ⟨areaIndex (3,8,9),true,(348407/1000000)⟩, ⟨areaIndex (2,5,9),true,(30549/100000)⟩,
   ⟨areaIndex (2,5,7),true,(305607/1000000)⟩, ⟨areaIndex (1,2,3),true,(18993/62500)⟩, ⟨areaIndex (0,5,9),true,(171609/500000)⟩,
   ⟨areaIndex (0,5,7),true,(287733/1000000)⟩, ⟨areaIndex (0,3,7),true,(323087/1000000)⟩, ⟨areaIndex (2,3,8),false,(551203/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(189391/500000)⟩, ⟨areaIndex (1,7,9),true,(32487/250000)⟩, ⟨areaIndex (2,7,8),true,(119607/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[16, 59, 54],⟨areaIndex (4,8,9),true,(297011/1000000)⟩⟩, .regular ⟨.polynomial 37,[67],⟨areaIndex (3,5,9),false,(76863/100000)⟩⟩,
   .support 38 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [7, 41] ⟨areaIndex (0,2,5),true,(156693/1000000)⟩, .regular ⟨.polynomial 39,[7],⟨areaIndex (1,2,5),true,(18993/62500)⟩⟩,
   .regular ⟨.polynomial 40,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 41,[39],⟨areaIndex (2,4,5),false,(33993/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[58, 84, 35, 37, 13, 85, 71],⟨areaIndex (3,7,8),true,(139533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[58, 81, 14, 34, 58],⟨areaIndex (0,2,7),false,(424091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[59, 82, 15, 35, 5, 3],⟨areaIndex (2,5,7),false,(110119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[60, 83, 16, 36, 105, 43],⟨areaIndex (3,4,7),true,(145137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[61, 84, 17, 37, 105, 85],⟨areaIndex (3,5,7),true,(348599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, true⟩,[59, 4, 99, 104, 106, 17],⟨areaIndex (0,5,8),true,(51547/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(51547/500000)⟩, ⟨areaIndex (3,5,7),true,(348599/1000000)⟩, ⟨areaIndex (3,4,7),true,(145137/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(110119/250000)⟩, ⟨areaIndex (0,2,7),false,(424091/1000000)⟩, ⟨areaIndex (3,7,8),true,(139533/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(33993/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(18993/62500)⟩,
   ⟨areaIndex (0,2,5),true,(156693/1000000)⟩, ⟨areaIndex (3,5,9),false,(76863/100000)⟩, ⟨areaIndex (4,8,9),true,(297011/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[60, 5, 100, 105, 104, 34],⟨areaIndex (0,8,9),true,(31513/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[60, 34, 35, 20, 117, 17, 95],⟨areaIndex (1,2,7),true,(3293/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,9, true⟩,[61, 35, 36, 21, 63, 55],⟨areaIndex (2,7,9),false,(26007/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[62, 36, 37, 22, 106, 81, 15],⟨areaIndex (4,5,7),true,(45257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[63, 17, 3, 109, 112, 106],⟨areaIndex (0,4,8),true,(124767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[64, 18, 4, 110, 64],⟨areaIndex (3,8,9),false,(103613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[65, 19, 5, 111, 109, 84, 18],⟨areaIndex (4,5,8),true,(34511/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[64, 40, 29, 98, 97, 83, 18],⟨areaIndex (4,7,8),true,(129267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[64, 1, 46, 98, 24, 54, 95],⟨areaIndex (2,3,8),true,(94661/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[65, 2, 47, 99, 7, 93, 24],⟨areaIndex (2,7,8),true,(16227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[66, 3, 48, 100, 104, 93, 24],⟨areaIndex (2,8,9),true,(2399/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 12, 26, 97, 127, 32, 125],⟨areaIndex (0,1,7),true,(47323/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(47323/250000)⟩, ⟨areaIndex (2,8,9),true,(2399/15625)⟩, ⟨areaIndex (2,7,8),true,(16227/125000)⟩,
   ⟨areaIndex (2,3,8),true,(94661/250000)⟩, ⟨areaIndex (4,7,8),true,(129267/1000000)⟩, ⟨areaIndex (4,5,8),true,(34511/250000)⟩,
   ⟨areaIndex (3,8,9),false,(103613/200000)⟩, ⟨areaIndex (0,4,8),true,(124767/1000000)⟩, ⟨areaIndex (4,5,7),true,(45257/200000)⟩,
   ⟨areaIndex (2,7,9),false,(26007/125000)⟩, ⟨areaIndex (1,2,7),true,(3293/25000)⟩, ⟨areaIndex (0,8,9),true,(31513/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[19, 13, 27, 98, 75, 119],⟨areaIndex (0,3,7),false,(444413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[20, 14, 28, 99, 20],⟨areaIndex (3,5,7),false,(508393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[21, 51, 95, 5, 130, 35, 128],⟨areaIndex (0,1,8),true,(61151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[22, 52, 96, 6, 22],⟨areaIndex (3,5,8),false,(108839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[19, 85, 6, 97, 62, 94, 18],⟨areaIndex (3,4,8),true,(30393/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[20, 86, 7, 98, 104, 18],⟨areaIndex (3,5,8),true,(124639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[28, 86, 51, 19, 34, 26, 112],⟨areaIndex (1,2,7),true,(150979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[13, 85, 52, 24, 123, 18],⟨areaIndex (0,7,9),true,(20071/125000)⟩⟩,
   .regular ⟨.polynomial 42,[120, 10],⟨areaIndex (0,2,3),true,(364833/500000)⟩⟩, .regular ⟨.polynomial 43,[6, 126, 46],⟨areaIndex (0,1,3),true,(403549/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[127, 122, 27],⟨areaIndex (0,3,7),true,(325533/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 128, 123],⟨areaIndex (3,7,8),false,(258413/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(258413/1000000)⟩, ⟨areaIndex (0,3,7),true,(325533/1000000)⟩, ⟨areaIndex (0,1,3),true,(403549/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(364833/500000)⟩, ⟨areaIndex (0,7,9),true,(20071/125000)⟩, ⟨areaIndex (1,2,7),true,(150979/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(124639/500000)⟩, ⟨areaIndex (3,4,8),true,(30393/200000)⟩, ⟨areaIndex (3,5,8),false,(108839/250000)⟩,
   ⟨areaIndex (0,1,8),true,(61151/500000)⟩, ⟨areaIndex (3,5,7),false,(508393/1000000)⟩, ⟨areaIndex (0,3,7),false,(444413/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[19, 124, 16],⟨areaIndex (0,4,7),true,(173517/500000)⟩⟩, .regular ⟨.polynomial 45,[25, 24, 92],⟨areaIndex (0,5,9),true,(353659/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 117, 112],⟨areaIndex (1,2,3),true,(336979/1000000)⟩⟩, .regular ⟨.polynomial 1,[113, 111, 29],⟨areaIndex (2,3,4),true,(331137/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[109, 18, 97],⟨areaIndex (2,5,7),true,(39477/125000)⟩⟩, .regular ⟨.polynomial 48,[110, 18, 96],⟨areaIndex (2,5,9),true,(21221/62500)⟩⟩,
   .regular ⟨.polynomial 49,[35, 63, 96],⟨areaIndex (3,8,9),true,(350853/1000000)⟩⟩, .regular ⟨.polynomial 3,[27, 102, 99],⟨areaIndex (4,5,9),true,(82457/200000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 103, 98],⟨areaIndex (4,8,9),true,(315267/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 133, 21, 138, 20],⟨areaIndex (0,1,8),true,(6203/50000)⟩⟩,
   .regular ⟨.polynomial 7,[139, 14, 138, 134, 21],⟨areaIndex (0,8,9),true,(178831/1000000)⟩⟩, .regular ⟨.polynomial 51,[143, 121, 12, 7, 98],⟨areaIndex (3,4,7),true,(15033/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(15033/100000)⟩, ⟨areaIndex (0,8,9),true,(178831/1000000)⟩, ⟨areaIndex (0,1,8),true,(6203/50000)⟩,
   ⟨areaIndex (4,8,9),true,(315267/1000000)⟩, ⟨areaIndex (4,5,9),true,(82457/200000)⟩, ⟨areaIndex (3,8,9),true,(350853/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(21221/62500)⟩, ⟨areaIndex (2,5,7),true,(39477/125000)⟩, ⟨areaIndex (2,3,4),true,(331137/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(336979/1000000)⟩, ⟨areaIndex (0,5,9),true,(353659/1000000)⟩, ⟨areaIndex (0,4,7),true,(173517/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[143, 122, 13, 123, 99],⟨areaIndex (3,5,7),true,(351021/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 19, 129, 118, 44],⟨areaIndex (1,5,8),true,(33767/200000)⟩⟩,
   .regular ⟨.polynomial 53,[125, 107, 119, 1, 41],⟨areaIndex (3,5,8),true,(249789/1000000)⟩⟩, .regular ⟨.polynomial 11,[144, 108, 139, 0, 15],⟨areaIndex (0,5,8),true,(24673/200000)⟩⟩,
   .regular ⟨.polynomial 54,[31, 107, 121, 9, 24],⟨areaIndex (2,8,9),true,(155833/1000000)⟩⟩, .regular ⟨.polynomial 55,[145, 107, 6, 74, 35],⟨areaIndex (0,7,9),true,(6617/40000)⟩⟩,
   .regular ⟨.polynomial 56,[110, 150, 113, 149, 10, 19, 101],⟨areaIndex (4,5,7),true,(28749/125000)⟩⟩, .regular ⟨.polynomial 16,[130, 143, 14, 148, 129, 3, 29],⟨areaIndex (0,2,8),true,(116273/500000)⟩⟩,
   .regular ⟨.polynomial 17,[137, 2, 8, 156, 135, 146, 103],⟨areaIndex (1,4,7),true,(38641/200000)⟩⟩, .regular ⟨.polynomial 20,[22, 135, 145, 138, 150, 0, 109],⟨areaIndex (3,7,8),true,(29503/200000)⟩⟩,
   .regular ⟨.polynomial 57,[146, 131, 112, 25, 11, 132, 66],⟨areaIndex (0,7,9),true,(84487/500000)⟩⟩, .regular ⟨.polynomial 22,[140, 128, 30, 55, 137, 134, 53],⟨areaIndex (1,3,8),true,(229273/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(229273/1000000)⟩, ⟨areaIndex (0,7,9),true,(84487/500000)⟩, ⟨areaIndex (3,7,8),true,(29503/200000)⟩,
   ⟨areaIndex (1,4,7),true,(38641/200000)⟩, ⟨areaIndex (0,2,8),true,(116273/500000)⟩, ⟨areaIndex (4,5,7),true,(28749/125000)⟩,
   ⟨areaIndex (0,7,9),true,(6617/40000)⟩, ⟨areaIndex (2,8,9),true,(155833/1000000)⟩, ⟨areaIndex (0,5,8),true,(24673/200000)⟩,
   ⟨areaIndex (3,5,8),true,(249789/1000000)⟩, ⟨areaIndex (1,5,8),true,(33767/200000)⟩, ⟨areaIndex (3,5,7),true,(351021/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[21, 5, 140, 132, 56, 12, 55],⟨areaIndex (1,4,7),true,(55283/250000)⟩⟩, .regular ⟨.polynomial 59,[28, 118, 135, 9, 26, 130, 53],⟨areaIndex (3,5,8),true,(5169/20000)⟩⟩,
   .regular ⟨.polynomial 60,[29, 118, 136, 24, 27, 20, 60],⟨areaIndex (0,2,7),true,(274877/1000000)⟩⟩, .regular ⟨.polynomial 25,[24, 119, 143, 130, 59, 84, 58],⟨areaIndex (1,7,9),true,(15951/100000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 157, 4],⟨areaIndex (0,1,3),true,(446333/1000000)⟩⟩, .regular ⟨.polynomial 27,[116, 9, 158],⟨areaIndex (2,3,8),false,(64329/125000)⟩⟩,
   .regular ⟨.polynomial 28,[159, 154, 8],⟨areaIndex (0,3,7),true,(66703/200000)⟩⟩, .regular ⟨.polynomial 30,[15, 20, 122],⟨areaIndex (0,5,9),true,(98799/250000)⟩⟩,
   .regular ⟨.polynomial 61,[142, 140, 20],⟨areaIndex (2,3,4),true,(33633/100000)⟩⟩, .regular ⟨.polynomial 62,[64, 143, 28],⟨areaIndex (3,5,7),false,(62273/125000)⟩⟩,
   .regular ⟨.polynomial 63,[61, 55, 126],⟨areaIndex (2,5,9),false,(138883/250000)⟩⟩, .regular ⟨.polynomial 33,[140, 18, 126],⟨areaIndex (2,5,9),true,(341833/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(341833/1000000)⟩, ⟨areaIndex (2,5,9),false,(138883/250000)⟩, ⟨areaIndex (3,5,7),false,(62273/125000)⟩,
   ⟨areaIndex (2,3,4),true,(33633/100000)⟩, ⟨areaIndex (0,5,9),true,(98799/250000)⟩, ⟨areaIndex (0,3,7),true,(66703/200000)⟩,
   ⟨areaIndex (2,3,8),false,(64329/125000)⟩, ⟨areaIndex (0,1,3),true,(446333/1000000)⟩, ⟨areaIndex (1,7,9),true,(15951/100000)⟩,
   ⟨areaIndex (0,2,7),true,(274877/1000000)⟩, ⟨areaIndex (3,5,8),true,(5169/20000)⟩, ⟨areaIndex (1,4,7),true,(55283/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[14, 93, 126],⟨areaIndex (3,8,9),true,(71767/200000)⟩⟩, .regular ⟨.polynomial 35,[18, 132, 129],⟨areaIndex (4,5,9),true,(51999/125000)⟩⟩,
   .support 38 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 3] ⟨areaIndex (0,2,5),true,(180587/1000000)⟩, .regular ⟨.polynomial 39,[36],⟨areaIndex (1,2,5),true,(336979/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (2,4,5),false,(66367/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[129, 155, 60, 31, 44, 38, 8],⟨areaIndex (2,3,8),true,(80693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[130, 156, 61, 32, 15, 47, 150],⟨areaIndex (2,7,8),true,(137221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[130, 153, 12, 16, 130],⟨areaIndex (0,2,7),false,(413663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[131, 154, 13, 17, 5, 75],⟨areaIndex (2,5,7),false,(213287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[132, 155, 14, 18, 177, 12],⟨areaIndex (3,4,7),true,(77769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[133, 156, 15, 19, 177, 157],⟨areaIndex (3,5,7),true,(179463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,1, false⟩,[134, 5, 176, 27, 187, 18],⟨areaIndex (0,1,8),true,(133831/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(133831/1000000)⟩, ⟨areaIndex (3,5,7),true,(179463/500000)⟩, ⟨areaIndex (3,4,7),true,(77769/500000)⟩,
   ⟨areaIndex (2,5,7),false,(213287/500000)⟩, ⟨areaIndex (0,2,7),false,(413663/1000000)⟩, ⟨areaIndex (2,7,8),true,(137221/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(80693/200000)⟩, ⟨areaIndex (2,4,5),false,(66367/100000)⟩, ⟨areaIndex (1,2,5),true,(336979/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(180587/1000000)⟩, ⟨areaIndex (4,5,9),true,(51999/125000)⟩, ⟨areaIndex (3,8,9),true,(71767/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[135, 6, 177, 28, 107, 131],⟨areaIndex (0,8,9),false,(299309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[60, 27, 173, 178, 177, 26],⟨areaIndex (0,8,9),true,(18059/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[61, 28, 174, 179, 6, 160],⟨areaIndex (2,7,8),false,(13817/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,9, true⟩,[134, 108, 28, 20, 136, 128],⟨areaIndex (2,7,9),false,(50441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[135, 109, 29, 21, 179, 154, 14],⟨areaIndex (4,5,7),true,(117831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[136, 16, 3, 182, 185, 179],⟨areaIndex (0,4,8),true,(130729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[137, 17, 4, 183, 137],⟨areaIndex (3,8,9),false,(1547/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[138, 18, 5, 184, 182, 157, 17],⟨areaIndex (4,5,8),true,(139703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[138, 151, 33, 55, 184, 155],⟨areaIndex (3,7,9),true,(119329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[138, 0, 29, 172, 171, 64, 48],⟨areaIndex (4,7,8),true,(137853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[138, 2, 44, 172, 55, 25, 169],⟨areaIndex (2,3,8),true,(202019/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[139, 3, 45, 173, 177, 166, 23],⟨areaIndex (2,8,9),true,(3459/20000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(3459/20000)⟩, ⟨areaIndex (2,3,8),true,(202019/500000)⟩, ⟨areaIndex (4,7,8),true,(137853/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(119329/1000000)⟩, ⟨areaIndex (4,5,8),true,(139703/1000000)⟩, ⟨areaIndex (3,8,9),false,(1547/3125)⟩,
   ⟨areaIndex (0,4,8),true,(130729/1000000)⟩, ⟨areaIndex (4,5,7),true,(117831/500000)⟩, ⟨areaIndex (2,7,9),false,(50441/250000)⟩,
   ⟨areaIndex (2,7,8),false,(13817/62500)⟩, ⟨areaIndex (0,8,9),true,(18059/100000)⟩, ⟨areaIndex (0,8,9),false,(299309/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[91, 13, 55, 170, 200, 31, 198],⟨areaIndex (0,1,7),true,(21603/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[92, 14, 56, 171, 148, 192],⟨areaIndex (0,3,7),false,(108739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[93, 36, 167, 3, 59, 22],⟨areaIndex (1,2,8),true,(36933/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[18, 156, 20, 168, 30, 165, 17],⟨areaIndex (3,4,8),true,(39921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[9, 154, 7, 42, 192, 14],⟨areaIndex (0,7,9),true,(43477/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[10, 155, 8, 43, 62, 2, 183],⟨areaIndex (1,2,7),true,(16093/100000)⟩⟩,
   .regular ⟨.polynomial 42,[190, 23],⟨areaIndex (0,2,3),true,(737071/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 196, 43],⟨areaIndex (0,1,3),true,(57013/125000)⟩⟩,
   .regular ⟨.polynomial 45,[52, 18, 159],⟨areaIndex (0,5,9),true,(79391/200000)⟩⟩, .regular ⟨.polynomial 46,[3, 184, 179],⟨areaIndex (1,2,3),true,(34693/100000)⟩⟩,
   .regular ⟨.polynomial 1,[180, 178, 24],⟨areaIndex (2,3,4),true,(170769/500000)⟩⟩, .regular ⟨.polynomial 47,[176, 28, 164],⟨areaIndex (2,5,7),true,(323221/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(323221/1000000)⟩, ⟨areaIndex (2,3,4),true,(170769/500000)⟩, ⟨areaIndex (1,2,3),true,(34693/100000)⟩,
   ⟨areaIndex (0,5,9),true,(79391/200000)⟩, ⟨areaIndex (0,1,3),true,(57013/125000)⟩, ⟨areaIndex (0,2,3),true,(737071/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(16093/100000)⟩, ⟨areaIndex (0,7,9),true,(43477/250000)⟩, ⟨areaIndex (3,4,8),true,(39921/250000)⟩,
   ⟨areaIndex (1,2,8),true,(36933/200000)⟩, ⟨areaIndex (0,3,7),false,(108739/250000)⟩, ⟨areaIndex (0,1,7),true,(21603/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[177, 12, 163],⟨areaIndex (2,5,9),true,(7179/20000)⟩⟩, .regular ⟨.polynomial 3,[20, 168, 165],⟨areaIndex (4,5,9),true,(210831/500000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 169, 164],⟨areaIndex (4,8,9),true,(323853/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 199, 14, 204, 13],⟨areaIndex (0,1,8),true,(4491/31250)⟩⟩,
   .regular ⟨.polynomial 7,[205, 11, 204, 200, 14],⟨areaIndex (0,8,9),true,(185571/1000000)⟩⟩, .regular ⟨.polynomial 51,[209, 187, 46, 6, 164],⟨areaIndex (3,4,7),true,(31521/200000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 180, 194, 7, 109],⟨areaIndex (1,3,4),true,(34889/100000)⟩⟩, .regular ⟨.polynomial 65,[59, 172, 203, 184, 28],⟨areaIndex (0,5,8),true,(136949/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 170, 204, 5, 31],⟨areaIndex (4,7,8),true,(28249/200000)⟩⟩, .regular ⟨.polynomial 67,[209, 176, 16, 180, 163],⟨areaIndex (3,7,9),true,(120513/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[174, 214, 177, 213, 8, 51, 165],⟨areaIndex (4,5,7),true,(119171/500000)⟩⟩, .regular ⟨.polynomial 16,[194, 207, 11, 212, 193, 3, 49],⟨areaIndex (0,2,8),true,(24123/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(24123/100000)⟩, ⟨areaIndex (4,5,7),true,(119171/500000)⟩, ⟨areaIndex (3,7,9),true,(120513/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(28249/200000)⟩, ⟨areaIndex (0,5,8),true,(136949/1000000)⟩, ⟨areaIndex (1,3,4),true,(34889/100000)⟩,
   ⟨areaIndex (3,4,7),true,(31521/200000)⟩, ⟨areaIndex (0,8,9),true,(185571/1000000)⟩, ⟨areaIndex (0,1,8),true,(4491/31250)⟩,
   ⟨areaIndex (4,8,9),true,(323853/1000000)⟩, ⟨areaIndex (4,5,9),true,(210831/500000)⟩, ⟨areaIndex (2,5,9),true,(7179/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[53, 198, 208, 5, 213, 59, 172],⟨areaIndex (3,7,8),true,(38469/250000)⟩⟩, .regular ⟨.polynomial 57,[209, 194, 175, 18, 8, 195, 55],⟨areaIndex (0,7,9),true,(91769/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 191, 22, 46, 200, 197, 45],⟨areaIndex (1,3,8),true,(49313/200000)⟩⟩, .regular ⟨.polynomial 58,[17, 4, 203, 195, 47, 9, 118],⟨areaIndex (1,4,7),true,(235037/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 181, 198, 8, 57, 193, 44],⟨areaIndex (3,5,8),true,(135739/500000)⟩⟩, .regular ⟨.polynomial 60,[22, 181, 199, 20, 58, 16, 123],⟨areaIndex (0,2,7),true,(146481/500000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 182, 206, 193, 50, 8, 121],⟨areaIndex (1,7,9),true,(82831/500000)⟩⟩, .regular ⟨.polynomial 26,[15, 220, 4],⟨areaIndex (0,1,3),true,(483277/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 221, 33],⟨areaIndex (0,2,3),true,(184567/250000)⟩⟩, .regular ⟨.polynomial 27,[180, 9, 222],⟨areaIndex (2,3,8),false,(126487/250000)⟩⟩,
   .regular ⟨.polynomial 28,[223, 218, 9],⟨areaIndex (0,3,7),true,(84969/250000)⟩⟩, .regular ⟨.polynomial 68,[41, 219, 14],⟨areaIndex (0,4,7),true,(182487/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(182487/500000)⟩, ⟨areaIndex (0,3,7),true,(84969/250000)⟩, ⟨areaIndex (2,3,8),false,(126487/250000)⟩,
   ⟨areaIndex (0,2,3),true,(184567/250000)⟩, ⟨areaIndex (0,1,3),true,(483277/1000000)⟩, ⟨areaIndex (1,7,9),true,(82831/500000)⟩,
   ⟨areaIndex (0,2,7),true,(146481/500000)⟩, ⟨areaIndex (3,5,8),true,(135739/500000)⟩, ⟨areaIndex (1,4,7),true,(235037/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(49313/200000)⟩, ⟨areaIndex (0,7,9),true,(91769/500000)⟩, ⟨areaIndex (3,7,8),true,(38469/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[16, 19, 187],⟨areaIndex (0,5,9),true,(2597/6250)⟩⟩, .regular ⟨.polynomial 61,[207, 205, 19],⟨areaIndex (2,3,4),true,(68721/200000)⟩⟩,
   .regular ⟨.polynomial 62,[129, 208, 26],⟨areaIndex (3,5,7),false,(490779/1000000)⟩⟩, .regular ⟨.polynomial 63,[54, 47, 191],⟨areaIndex (2,5,9),false,(267669/500000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 18, 190],⟨areaIndex (3,8,9),true,(367389/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 196, 193],⟨areaIndex (4,5,9),true,(212171/500000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 197, 192],⟨areaIndex (4,8,9),true,(65449/200000)⟩⟩, .support 38 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 3] ⟨areaIndex (0,2,5),true,(198077/1000000)⟩,
   .regular ⟨.polynomial 39,[34],⟨areaIndex (1,2,5),true,(34693/100000)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (2,4,5),false,(131279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[194, 220, 52, 30, 13, 36, 8],⟨areaIndex (2,3,8),true,(205807/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[195, 221, 53, 31, 17, 41, 215],⟨areaIndex (2,7,8),true,(35829/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(35829/250000)⟩, ⟨areaIndex (2,3,8),true,(205807/500000)⟩, ⟨areaIndex (2,4,5),false,(131279/200000)⟩,
   ⟨areaIndex (1,2,5),true,(34693/100000)⟩, ⟨areaIndex (0,2,5),true,(198077/1000000)⟩, ⟨areaIndex (4,8,9),true,(65449/200000)⟩,
   ⟨areaIndex (4,5,9),true,(212171/500000)⟩, ⟨areaIndex (3,8,9),true,(367389/1000000)⟩, ⟨areaIndex (2,5,9),false,(267669/500000)⟩,
   ⟨areaIndex (3,5,7),false,(490779/1000000)⟩, ⟨areaIndex (2,3,4),true,(68721/200000)⟩, ⟨areaIndex (0,5,9),true,(2597/6250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[195, 218, 13, 18, 195],⟨areaIndex (0,2,7),false,(203651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[196, 219, 14, 19, 5, 140],⟨areaIndex (2,5,7),false,(417771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[197, 220, 15, 20, 242, 12],⟨areaIndex (3,4,7),true,(161027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[198, 221, 16, 21, 242, 222],⟨areaIndex (3,5,7),true,(14609/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[199, 5, 241, 28, 171, 195],⟨areaIndex (0,8,9),false,(145927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[51, 28, 237, 242, 21, 52],⟨areaIndex (0,1,8),true,(74761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[52, 29, 238, 243, 242, 28],⟨areaIndex (0,8,9),true,(18763/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[53, 30, 239, 244, 6, 225],⟨areaIndex (2,7,8),false,(213243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[199, 34, 30, 21, 243, 218, 14],⟨areaIndex (4,5,7),true,(121037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[200, 16, 2, 246, 249, 243],⟨areaIndex (0,4,8),true,(132551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[201, 17, 3, 247, 201],⟨areaIndex (3,8,9),false,(61/125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[201, 214, 33, 23, 247, 218],⟨areaIndex (3,7,9),true,(4913/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4913/40000)⟩, ⟨areaIndex (3,8,9),false,(61/125)⟩, ⟨areaIndex (0,4,8),true,(132551/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(121037/500000)⟩, ⟨areaIndex (2,7,8),false,(213243/1000000)⟩, ⟨areaIndex (0,8,9),true,(18763/100000)⟩,
   ⟨areaIndex (0,1,8),true,(74761/500000)⟩, ⟨areaIndex (0,8,9),false,(145927/500000)⟩, ⟨areaIndex (3,5,7),true,(14609/40000)⟩,
   ⟨areaIndex (3,4,7),true,(161027/1000000)⟩, ⟨areaIndex (2,5,7),false,(417771/1000000)⟩, ⟨areaIndex (0,2,7),false,(203651/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[201, 0, 29, 235, 234, 56, 17],⟨areaIndex (4,7,8),true,(70981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[152, 9, 49, 231, 261, 29, 259],⟨areaIndex (0,1,7),true,(2901/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[153, 10, 50, 232, 209, 253],⟨areaIndex (0,3,7),false,(428097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[154, 11, 51, 233, 17, 197],⟨areaIndex (4,5,7),false,(16601/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[155, 35, 229, 17, 54, 19],⟨areaIndex (1,2,8),true,(24127/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[156, 36, 230, 18, 156],⟨areaIndex (3,5,8),false,(201193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[16, 219, 18, 231, 16],⟨areaIndex (2,5,8),false,(36291/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 220, 19, 232, 29, 229, 16],⟨areaIndex (3,4,8),true,(16393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 218, 8, 43, 58, 3, 246],⟨areaIndex (1,2,7),true,(33313/200000)⟩⟩, .regular ⟨.polynomial 43,[15, 258, 42],⟨areaIndex (0,1,3),true,(489087/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[46, 259, 23],⟨areaIndex (0,2,3),true,(186461/250000)⟩⟩, .regular ⟨.polynomial 45,[51, 16, 222],⟨areaIndex (0,5,9),true,(417579/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(417579/1000000)⟩, ⟨areaIndex (0,2,3),true,(186461/250000)⟩, ⟨areaIndex (0,1,3),true,(489087/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33313/200000)⟩, ⟨areaIndex (3,4,8),true,(16393/100000)⟩, ⟨areaIndex (2,5,8),false,(36291/200000)⟩,
   ⟨areaIndex (3,5,8),false,(201193/500000)⟩, ⟨areaIndex (1,2,8),true,(24127/125000)⟩, ⟨areaIndex (4,5,7),false,(16601/40000)⟩,
   ⟨areaIndex (0,3,7),false,(428097/1000000)⟩, ⟨areaIndex (0,1,7),true,(2901/12500)⟩, ⟨areaIndex (4,7,8),true,(70981/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[3, 247, 242],⟨areaIndex (1,2,3),true,(70513/200000)⟩⟩, .regular ⟨.polynomial 1,[243, 241, 22],⟨areaIndex (2,3,4),true,(347027/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[239, 26, 227],⟨areaIndex (2,5,7),true,(82329/250000)⟩⟩, .regular ⟨.polynomial 49,[50, 15, 225],⟨areaIndex (3,8,9),true,(369701/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 231, 228],⟨areaIndex (4,5,9),true,(214037/500000)⟩⟩, .regular ⟨.polynomial 50,[16, 232, 227],⟨areaIndex (4,8,9),true,(163981/500000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 262, 16, 267, 15],⟨areaIndex (0,1,8),true,(78333/500000)⟩⟩, .regular ⟨.polynomial 7,[268, 53, 267, 263, 16],⟨areaIndex (0,8,9),true,(47659/250000)⟩⟩,
   .regular ⟨.polynomial 51,[272, 250, 45, 6, 227],⟨areaIndex (3,4,7),true,(162411/1000000)⟩⟩, .regular ⟨.polynomial 64,[8, 243, 257, 7, 172],⟨areaIndex (1,3,4),true,(44313/125000)⟩⟩,
   .regular ⟨.polynomial 70,[250, 234, 7, 237, 18],⟨areaIndex (2,7,9),true,(94633/1000000)⟩⟩, .regular ⟨.polynomial 65,[59, 236, 267, 248, 27],⟨areaIndex (0,5,8),true,(29153/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(29153/200000)⟩, ⟨areaIndex (2,7,9),true,(94633/1000000)⟩, ⟨areaIndex (1,3,4),true,(44313/125000)⟩,
   ⟨areaIndex (3,4,7),true,(162411/1000000)⟩, ⟨areaIndex (0,8,9),true,(47659/250000)⟩, ⟨areaIndex (0,1,8),true,(78333/500000)⟩,
   ⟨areaIndex (4,8,9),true,(163981/500000)⟩, ⟨areaIndex (4,5,9),true,(214037/500000)⟩, ⟨areaIndex (3,8,9),true,(369701/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(82329/250000)⟩, ⟨areaIndex (2,3,4),true,(347027/1000000)⟩, ⟨areaIndex (1,2,3),true,(70513/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 66,[26, 234, 268, 6, 31],⟨areaIndex (4,7,8),true,(146743/1000000)⟩⟩, .regular ⟨.polynomial 54,[38, 236, 250, 9, 19],⟨areaIndex (2,8,9),true,(90289/500000)⟩⟩,
   .regular ⟨.polynomial 56,[238, 278, 241, 277, 9, 51, 229],⟨areaIndex (4,5,7),true,(244667/1000000)⟩⟩, .regular ⟨.polynomial 16,[258, 271, 12, 276, 257, 3, 48],⟨areaIndex (0,2,8),true,(49539/200000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 262, 272, 6, 277, 60, 236],⟨areaIndex (3,7,8),true,(39571/250000)⟩⟩, .regular ⟨.polynomial 57,[273, 258, 239, 18, 9, 259, 55],⟨areaIndex (0,7,9),true,(11827/62500)⟩⟩,
   .regular ⟨.polynomial 22,[8, 255, 22, 45, 264, 261, 44],⟨areaIndex (1,3,8),true,(127379/500000)⟩⟩, .regular ⟨.polynomial 58,[18, 4, 267, 259, 46, 10, 182],⟨areaIndex (1,4,7),true,(15159/62500)⟩⟩,
   .regular ⟨.polynomial 59,[21, 245, 262, 8, 57, 257, 43],⟨areaIndex (3,5,8),true,(281187/1000000)⟩⟩, .regular ⟨.polynomial 71,[22, 243, 263, 13, 58, 7, 34],⟨areaIndex (0,2,7),true,(60847/200000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 283, 3],⟨areaIndex (0,1,3),true,(63053/125000)⟩⟩, .regular ⟨.polynomial 27,[7, 284, 48],⟨areaIndex (0,2,3),true,(752309/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(752309/1000000)⟩, ⟨areaIndex (0,1,3),true,(63053/125000)⟩, ⟨areaIndex (0,2,7),true,(60847/200000)⟩,
   ⟨areaIndex (3,5,8),true,(281187/1000000)⟩, ⟨areaIndex (1,4,7),true,(15159/62500)⟩, ⟨areaIndex (1,3,8),true,(127379/500000)⟩,
   ⟨areaIndex (0,7,9),true,(11827/62500)⟩, ⟨areaIndex (3,7,8),true,(39571/250000)⟩, ⟨areaIndex (0,2,8),true,(49539/200000)⟩,
   ⟨areaIndex (4,5,7),true,(244667/1000000)⟩, ⟨areaIndex (2,8,9),true,(90289/500000)⟩, ⟨areaIndex (4,7,8),true,(146743/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[243, 8, 285],⟨areaIndex (2,3,8),false,(499483/1000000)⟩⟩, .regular ⟨.polynomial 72,[9, 13, 30],⟨areaIndex (0,2,5),true,(42401/200000)⟩⟩,
   .regular ⟨.polynomial 73,[241, 26, 255],⟨areaIndex (0,3,5),true,(268007/1000000)⟩⟩, .regular ⟨.polynomial 28,[288, 283, 10],⟨areaIndex (0,3,7),true,(86071/250000)⟩⟩,
   .regular ⟨.polynomial 68,[42, 284, 15],⟨areaIndex (0,4,7),true,(186147/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 285, 254],⟨areaIndex (0,5,7),true,(66353/200000)⟩⟩,
   .regular ⟨.polynomial 61,[272, 270, 21],⟨areaIndex (2,3,4),true,(348411/1000000)⟩⟩, .regular ⟨.polynomial 62,[194, 273, 28],⟨areaIndex (3,5,7),false,(121171/250000)⟩⟩,
   .regular ⟨.polynomial 74,[272, 21, 259],⟨areaIndex (2,4,9),true,(280633/1000000)⟩⟩, .regular ⟨.polynomial 33,[270, 19, 256],⟨areaIndex (2,5,9),true,(183289/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 46, 256],⟨areaIndex (3,8,9),true,(374109/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 262, 259],⟨areaIndex (4,5,9),true,(430667/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(430667/1000000)⟩, ⟨areaIndex (3,8,9),true,(374109/1000000)⟩, ⟨areaIndex (2,5,9),true,(183289/500000)⟩,
   ⟨areaIndex (2,4,9),true,(280633/1000000)⟩, ⟨areaIndex (3,5,7),false,(121171/250000)⟩, ⟨areaIndex (2,3,4),true,(348411/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(66353/200000)⟩, ⟨areaIndex (0,4,7),true,(186147/500000)⟩, ⟨areaIndex (0,3,7),true,(86071/250000)⟩,
   ⟨areaIndex (0,3,5),true,(268007/1000000)⟩, ⟨areaIndex (0,2,5),true,(42401/200000)⟩, ⟨areaIndex (2,3,8),false,(499483/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[23, 263, 258],⟨areaIndex (4,8,9),true,(332743/1000000)⟩⟩, .regular ⟨.polynomial 75,[3],⟨areaIndex (4,5,9),false,(316711/500000)⟩⟩,
   .regular ⟨.polynomial 39,[37],⟨areaIndex (1,2,5),true,(70513/200000)⟩⟩, .regular ⟨.polynomial 41,[8],⟨areaIndex (2,4,5),false,(651589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[260, 286, 54, 33, 16, 39, 9],⟨areaIndex (2,3,8),true,(83641/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[261, 287, 55, 34, 19, 44, 281],⟨areaIndex (2,7,8),true,(14683/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[261, 284, 14, 20, 261],⟨areaIndex (0,2,7),false,(201447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[262, 285, 15, 21, 17, 206],⟨areaIndex (2,5,7),false,(411471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[263, 286, 16, 22, 308, 13],⟨areaIndex (3,4,7),true,(164799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[264, 287, 17, 23, 18, 288],⟨areaIndex (3,5,7),true,(185311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[265, 5, 307, 30, 265],⟨areaIndex (0,2,8),false,(328973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[266, 6, 308, 31, 238, 262],⟨areaIndex (0,8,9),false,(4466/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(4466/15625)⟩, ⟨areaIndex (0,2,8),false,(328973/1000000)⟩, ⟨areaIndex (3,5,7),true,(185311/500000)⟩,
   ⟨areaIndex (3,4,7),true,(164799/1000000)⟩, ⟨areaIndex (2,5,7),false,(411471/1000000)⟩, ⟨areaIndex (0,2,7),false,(201447/500000)⟩,
   ⟨areaIndex (2,7,8),true,(14683/100000)⟩, ⟨areaIndex (2,3,8),true,(83641/200000)⟩, ⟨areaIndex (2,4,5),false,(651589/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(70513/200000)⟩, ⟨areaIndex (4,5,9),false,(316711/500000)⟩, ⟨areaIndex (4,8,9),true,(332743/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[57, 31, 304, 309, 25, 58],⟨areaIndex (0,1,8),true,(79999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[58, 32, 305, 310, 309, 31],⟨areaIndex (0,8,9),true,(191873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[59, 33, 306, 311, 7, 292],⟨areaIndex (2,7,8),false,(207641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[266, 63, 33, 23, 310, 285, 15],⟨areaIndex (4,5,7),true,(30857/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[267, 17, 2, 313, 316, 310],⟨areaIndex (0,4,8),true,(2673/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[268, 18, 3, 314, 268],⟨areaIndex (3,8,9),false,(483757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[268, 281, 36, 25, 314, 285],⟨areaIndex (3,7,9),true,(3881/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[218, 9, 52, 297, 327, 32, 325],⟨areaIndex (0,1,7),true,(12119/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[219, 10, 53, 298, 275, 29],⟨areaIndex (0,3,7),false,(52687/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[220, 11, 54, 299, 17, 263],⟨areaIndex (4,5,7),false,(204587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[221, 37, 295, 17, 57, 19],⟨areaIndex (1,2,8),true,(198713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[222, 38, 296, 18, 222],⟨areaIndex (3,5,8),false,(79159/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(79159/200000)⟩, ⟨areaIndex (1,2,8),true,(198713/1000000)⟩, ⟨areaIndex (4,5,7),false,(204587/500000)⟩,
   ⟨areaIndex (0,3,7),false,(52687/125000)⟩, ⟨areaIndex (0,1,7),true,(12119/50000)⟩, ⟨areaIndex (3,7,9),true,(3881/31250)⟩,
   ⟨areaIndex (3,8,9),false,(483757/1000000)⟩, ⟨areaIndex (0,4,8),true,(2673/20000)⟩, ⟨areaIndex (4,5,7),true,(30857/125000)⟩,
   ⟨areaIndex (2,7,8),false,(207641/1000000)⟩, ⟨areaIndex (0,8,9),true,(191873/1000000)⟩, ⟨areaIndex (0,1,8),true,(79999/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 285, 18, 297, 29, 294, 15],⟨areaIndex (3,4,8),true,(33391/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[7, 283, 6, 44, 60, 2, 311],⟨areaIndex (1,2,7),true,(170039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[24, 286, 289, 10, 29, 28],⟨areaIndex (2,7,9),true,(5939/62500)⟩⟩, .regular ⟨.polynomial 43,[14, 324, 44],⟨areaIndex (0,1,3),true,(126939/250000)⟩⟩,
   .regular ⟨.polynomial 69,[48, 325, 23],⟨areaIndex (0,2,3),true,(7589/10000)⟩⟩, .regular ⟨.polynomial 46,[3, 312, 307],⟨areaIndex (1,2,3),true,(356039/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[308, 306, 21],⟨areaIndex (2,3,4),true,(350799/1000000)⟩⟩, .regular ⟨.polynomial 47,[304, 25, 292],⟨areaIndex (2,5,7),true,(33283/100000)⟩⟩,
   .regular ⟨.polynomial 49,[51, 13, 290],⟨areaIndex (3,8,9),true,(93869/250000)⟩⟩, .regular ⟨.polynomial 3,[17, 296, 293],⟨areaIndex (4,5,9),true,(54107/125000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 326, 14, 331, 13],⟨areaIndex (0,1,8),true,(20689/125000)⟩⟩, .regular ⟨.polynomial 7,[332, 53, 331, 327, 14],⟨areaIndex (0,8,9),true,(97439/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(97439/500000)⟩, ⟨areaIndex (0,1,8),true,(20689/125000)⟩, ⟨areaIndex (4,5,9),true,(54107/125000)⟩,
   ⟨areaIndex (3,8,9),true,(93869/250000)⟩, ⟨areaIndex (2,5,7),true,(33283/100000)⟩, ⟨areaIndex (2,3,4),true,(350799/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(356039/1000000)⟩, ⟨areaIndex (0,2,3),true,(7589/10000)⟩, ⟨areaIndex (0,1,3),true,(126939/250000)⟩,
   ⟨areaIndex (2,7,9),true,(5939/62500)⟩, ⟨areaIndex (1,2,7),true,(170039/1000000)⟩, ⟨areaIndex (3,4,8),true,(33391/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[336, 314, 44, 5, 291],⟨areaIndex (3,4,7),true,(82889/500000)⟩⟩, .regular ⟨.polynomial 64,[7, 307, 321, 6, 236],⟨areaIndex (1,3,4),true,(4479/12500)⟩⟩,
   .regular ⟨.polynomial 76,[46, 11, 56, 316, 31],⟨areaIndex (3,7,9),true,(124881/1000000)⟩⟩, .regular ⟨.polynomial 70,[315, 299, 7, 302, 17],⟨areaIndex (2,7,9),true,(19357/200000)⟩⟩,
   .regular ⟨.polynomial 65,[60, 301, 332, 313, 25],⟨areaIndex (0,5,8),true,(152593/1000000)⟩⟩, .regular ⟨.polynomial 66,[24, 299, 333, 40, 29],⟨areaIndex (4,7,8),true,(18969/125000)⟩⟩,
   .regular ⟨.polynomial 54,[37, 301, 315, 9, 18],⟨areaIndex (2,8,9),true,(186491/1000000)⟩⟩, .regular ⟨.polynomial 56,[303, 343, 306, 52, 9, 51, 294],⟨areaIndex (4,5,7),true,(250391/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[323, 336, 12, 341, 322, 3, 33],⟨areaIndex (3,5,7),true,(372449/1000000)⟩⟩, .regular ⟨.polynomial 16,[324, 337, 13, 342, 323, 4, 49],⟨areaIndex (0,2,8),true,(50559/200000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 328, 338, 8, 343, 62, 302],⟨areaIndex (3,7,8),true,(160963/1000000)⟩⟩, .regular ⟨.polynomial 57,[339, 324, 305, 18, 11, 325, 58],⟨areaIndex (0,7,9),true,(97451/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(97451/500000)⟩, ⟨areaIndex (3,7,8),true,(160963/1000000)⟩, ⟨areaIndex (0,2,8),true,(50559/200000)⟩,
   ⟨areaIndex (3,5,7),true,(372449/1000000)⟩, ⟨areaIndex (4,5,7),true,(250391/1000000)⟩, ⟨areaIndex (2,8,9),true,(186491/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(18969/125000)⟩, ⟨areaIndex (0,5,8),true,(152593/1000000)⟩, ⟨areaIndex (2,7,9),true,(19357/200000)⟩,
   ⟨areaIndex (3,7,9),true,(124881/1000000)⟩, ⟨areaIndex (1,3,4),true,(4479/12500)⟩, ⟨areaIndex (3,4,7),true,(82889/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[10, 321, 23, 45, 330, 327, 44],⟨areaIndex (1,3,8),true,(260237/1000000)⟩⟩, .regular ⟨.polynomial 77,[332, 322, 2, 46, 0, 17, 248],⟨areaIndex (1,7,8),true,(419/2500)⟩⟩,
   .regular ⟨.polynomial 59,[21, 311, 328, 9, 58, 323, 43],⟨areaIndex (3,5,8),true,(28987/100000)⟩⟩, .regular ⟨.polynomial 71,[22, 309, 329, 15, 59, 8, 33],⟨areaIndex (0,2,7),true,(158041/500000)⟩⟩,
   .regular ⟨.polynomial 71,[23, 310, 330, 16, 60, 9, 45],⟨areaIndex (3,8,9),true,(189761/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 350, 48],⟨areaIndex (0,2,3),true,(191/250)⟩⟩,
   .regular ⟨.polynomial 27,[309, 8, 351],⟨areaIndex (2,3,8),false,(494383/1000000)⟩⟩, .regular ⟨.polynomial 78,[3, 61, 47],⟨areaIndex (0,2,5),true,(29547/125000)⟩⟩,
   .regular ⟨.polynomial 79,[10, 44, 13],⟨areaIndex (0,2,9),true,(76731/500000)⟩⟩, .regular ⟨.polynomial 80,[36, 63, 12],⟨areaIndex (0,3,5),true,(141359/500000)⟩⟩,
   .regular ⟨.polynomial 28,[355, 350, 11],⟨areaIndex (0,3,7),true,(346963/1000000)⟩⟩, .regular ⟨.polynomial 81,[0, 310, 11],⟨areaIndex (3,7,9),false,(45353/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(45353/200000)⟩, ⟨areaIndex (0,3,7),true,(346963/1000000)⟩, ⟨areaIndex (0,3,5),true,(141359/500000)⟩,
   ⟨areaIndex (0,2,9),true,(76731/500000)⟩, ⟨areaIndex (0,2,5),true,(29547/125000)⟩, ⟨areaIndex (2,3,8),false,(494383/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(191/250)⟩, ⟨areaIndex (3,8,9),true,(189761/500000)⟩, ⟨areaIndex (0,2,7),true,(158041/500000)⟩,
   ⟨areaIndex (3,5,8),true,(28987/100000)⟩, ⟨areaIndex (1,7,8),true,(419/2500)⟩, ⟨areaIndex (1,3,8),true,(260237/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 68,[43, 352, 18],⟨areaIndex (0,4,7),true,(189201/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 353, 322],⟨areaIndex (0,5,7),true,(338593/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[340, 338, 25],⟨areaIndex (2,3,4),true,(175889/500000)⟩⟩, .regular ⟨.polynomial 62,[262, 341, 31],⟨areaIndex (3,5,7),false,(48117/100000)⟩⟩,
   .regular ⟨.polynomial 74,[340, 24, 327],⟨areaIndex (2,4,9),true,(56557/200000)⟩⟩, .regular ⟨.polynomial 33,[338, 22, 324],⟨areaIndex (2,5,9),true,(372491/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 329, 326],⟨areaIndex (4,5,9),true,(436391/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 330, 325],⟨areaIndex (4,8,9),true,(42219/125000)⟩⟩,
   .regular ⟨.polynomial 75,[2],⟨areaIndex (4,5,9),false,(627509/1000000)⟩⟩, .regular ⟨.polynomial 39,[39],⟨areaIndex (1,2,5),true,(356039/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (2,4,5),false,(324111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[327, 353, 54, 36, 17, 41, 8],⟨areaIndex (2,3,8),true,(26439/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(26439/62500)⟩, ⟨areaIndex (2,4,5),false,(324111/500000)⟩, ⟨areaIndex (1,2,5),true,(356039/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(627509/1000000)⟩, ⟨areaIndex (4,8,9),true,(42219/125000)⟩, ⟨areaIndex (4,5,9),true,(436391/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(372491/1000000)⟩, ⟨areaIndex (2,4,9),true,(56557/200000)⟩, ⟨areaIndex (3,5,7),false,(48117/100000)⟩,
   ⟨areaIndex (2,3,4),true,(175889/500000)⟩, ⟨areaIndex (0,5,7),true,(338593/1000000)⟩, ⟨areaIndex (0,4,7),true,(189201/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[328, 354, 55, 37, 20, 46, 348],⟨areaIndex (2,7,8),true,(74923/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[328, 351, 14, 21, 328],⟨areaIndex (0,2,7),false,(80043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[329, 352, 15, 22, 18, 273],⟨areaIndex (2,5,7),false,(405881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[330, 353, 16, 23, 375, 12],⟨areaIndex (3,4,7),true,(1673/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[331, 354, 17, 24, 18, 355],⟨areaIndex (3,5,7),true,(46863/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[332, 5, 374, 31, 332],⟨areaIndex (0,2,8),false,(162077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[333, 6, 375, 32, 21, 329],⟨areaIndex (0,8,9),false,(279563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[58, 32, 371, 376, 375, 31],⟨areaIndex (0,8,9),true,(196129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, true⟩,[59, 33, 372, 377, 337, 363],⟨areaIndex (1,3,8),false,(367513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[60, 34, 373, 378, 7, 359],⟨areaIndex (2,7,8),false,(203087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, false⟩,[61, 35, 374, 379, 333, 22],⟨areaIndex (3,8,9),false,(479479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[334, 44, 35, 24, 378, 353, 16],⟨areaIndex (4,5,7),true,(250661/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(250661/1000000)⟩, ⟨areaIndex (3,8,9),false,(479479/1000000)⟩, ⟨areaIndex (2,7,8),false,(203087/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(367513/1000000)⟩, ⟨areaIndex (0,8,9),true,(196129/1000000)⟩, ⟨areaIndex (0,8,9),false,(279563/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(162077/500000)⟩, ⟨areaIndex (3,5,7),true,(46863/125000)⟩, ⟨areaIndex (3,4,7),true,(1673/10000)⟩,
   ⟨areaIndex (2,5,7),false,(405881/1000000)⟩, ⟨areaIndex (0,2,7),false,(80043/200000)⟩, ⟨areaIndex (2,7,8),true,(74923/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[335, 31, 4, 381, 384, 378],⟨areaIndex (0,4,8),true,(4211/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[335, 348, 37, 24, 381, 352],⟨areaIndex (3,7,9),true,(125553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[285, 9, 54, 364, 341, 28],⟨areaIndex (0,3,7),false,(104183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[286, 10, 55, 365, 16, 329],⟨areaIndex (4,5,7),false,(202757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[287, 37, 361, 16, 58, 18],⟨areaIndex (1,2,8),true,(202563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[288, 38, 362, 17, 288],⟨areaIndex (3,5,8),false,(6109/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 351, 17, 363, 27, 360, 14],⟨areaIndex (3,4,8),true,(84659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 349, 5, 44, 61, 2, 377],⟨areaIndex (1,2,7),true,(43177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[23, 352, 355, 8, 27, 26],⟨areaIndex (2,7,9),true,(19423/200000)⟩⟩, .regular ⟨.polynomial 69,[47, 390, 21],⟨areaIndex (0,2,3),true,(768819/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 391, 386],⟨areaIndex (3,7,8),false,(57683/250000)⟩⟩, .regular ⟨.polynomial 44,[10, 387, 53],⟨areaIndex (0,4,7),true,(23719/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(23719/62500)⟩, ⟨areaIndex (3,7,8),false,(57683/250000)⟩, ⟨areaIndex (0,2,3),true,(768819/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19423/200000)⟩, ⟨areaIndex (1,2,7),true,(43177/250000)⟩, ⟨areaIndex (3,4,8),true,(84659/500000)⟩,
   ⟨areaIndex (3,5,8),false,(6109/15625)⟩, ⟨areaIndex (1,2,8),true,(202563/1000000)⟩, ⟨areaIndex (4,5,7),false,(202757/500000)⟩,
   ⟨areaIndex (0,3,7),false,(104183/250000)⟩, ⟨areaIndex (3,7,9),true,(125553/1000000)⟩, ⟨areaIndex (0,4,8),true,(4211/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[4, 379, 374],⟨areaIndex (1,2,3),true,(89677/250000)⟩⟩, .regular ⟨.polynomial 1,[375, 373, 21],⟨areaIndex (2,3,4),true,(3533/10000)⟩⟩,
   .regular ⟨.polynomial 47,[371, 25, 359],⟨areaIndex (2,5,7),true,(167923/500000)⟩⟩, .regular ⟨.polynomial 3,[15, 362, 359],⟨areaIndex (4,5,9),true,(436661/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[3, 370, 384, 2, 299],⟨areaIndex (1,3,4),true,(45111/125000)⟩⟩, .regular ⟨.polynomial 82,[42, 377, 5, 379, 27],⟨areaIndex (3,4,7),true,(42203/250000)⟩⟩,
   .regular ⟨.polynomial 76,[43, 9, 54, 380, 28],⟨areaIndex (3,7,9),true,(129483/1000000)⟩⟩, .regular ⟨.polynomial 70,[379, 363, 4, 366, 15],⟨areaIndex (2,7,9),true,(1967/20000)⟩⟩,
   .regular ⟨.polynomial 83,[401, 54, 396, 55, 9],⟨areaIndex (0,1,8),true,(86223/500000)⟩⟩, .regular ⟨.polynomial 84,[402, 32, 397, 33, 27],⟨areaIndex (3,7,8),true,(41089/250000)⟩⟩,
   .regular ⟨.polynomial 65,[60, 367, 398, 379, 24],⟨areaIndex (0,5,8),true,(3167/20000)⟩⟩, .regular ⟨.polynomial 85,[61, 365, 399, 64, 25],⟨areaIndex (0,8,9),true,(201163/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(201163/1000000)⟩, ⟨areaIndex (0,5,8),true,(3167/20000)⟩, ⟨areaIndex (3,7,8),true,(41089/250000)⟩,
   ⟨areaIndex (0,1,8),true,(86223/500000)⟩, ⟨areaIndex (2,7,9),true,(1967/20000)⟩, ⟨areaIndex (3,7,9),true,(129483/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(42203/250000)⟩, ⟨areaIndex (1,3,4),true,(45111/125000)⟩, ⟨areaIndex (4,5,9),true,(436661/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(167923/500000)⟩, ⟨areaIndex (2,3,4),true,(3533/10000)⟩, ⟨areaIndex (1,2,3),true,(89677/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 86,[405, 40, 0, 17, 25],⟨areaIndex (0,4,8),true,(136547/1000000)⟩⟩, .regular ⟨.polynomial 66,[0, 367, 401, 41, 30],⟨areaIndex (4,7,8),true,(157781/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 369, 383, 57, 20],⟨areaIndex (2,8,9),true,(95449/500000)⟩⟩, .regular ⟨.polynomial 56,[371, 411, 374, 53, 11, 52, 362],⟨areaIndex (4,5,7),true,(255397/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[391, 404, 13, 409, 390, 5, 34],⟨areaIndex (3,5,7),true,(380503/1000000)⟩⟩, .regular ⟨.polynomial 16,[392, 405, 14, 410, 391, 6, 49],⟨areaIndex (0,2,8),true,(16021/62500)⟩⟩,
   .regular ⟨.polynomial 57,[406, 391, 372, 20, 6, 392, 59],⟨areaIndex (0,7,9),true,(199961/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 388, 24, 45, 397, 394, 44],⟨areaIndex (1,3,8),true,(264149/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 389, 25, 46, 398, 395, 35],⟨areaIndex (2,4,5),true,(465909/1000000)⟩⟩, .regular ⟨.polynomial 77,[400, 390, 11, 47, 1, 18, 316],⟨areaIndex (1,7,8),true,(85931/500000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 379, 396, 11, 59, 391, 44],⟨areaIndex (3,5,8),true,(74019/250000)⟩⟩, .regular ⟨.polynomial 71,[25, 377, 397, 11, 60, 8, 36],⟨areaIndex (0,2,7),true,(81569/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(81569/250000)⟩, ⟨areaIndex (3,5,8),true,(74019/250000)⟩, ⟨areaIndex (1,7,8),true,(85931/500000)⟩,
   ⟨areaIndex (2,4,5),true,(465909/1000000)⟩, ⟨areaIndex (1,3,8),true,(264149/1000000)⟩, ⟨areaIndex (0,7,9),true,(199961/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(16021/62500)⟩, ⟨areaIndex (3,5,7),true,(380503/1000000)⟩, ⟨areaIndex (4,5,7),true,(255397/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(95449/500000)⟩, ⟨areaIndex (4,7,8),true,(157781/1000000)⟩, ⟨areaIndex (0,4,8),true,(136547/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 71,[26, 378, 398, 12, 61, 9, 46],⟨areaIndex (3,8,9),true,(390897/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 418, 49],⟨areaIndex (0,2,3),true,(19309/25000)⟩⟩,
   .regular ⟨.polynomial 78,[2, 60, 47],⟨areaIndex (0,2,5),true,(64747/250000)⟩⟩, .regular ⟨.polynomial 79,[9, 44, 12],⟨areaIndex (0,2,9),true,(167671/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[37, 62, 11],⟨areaIndex (0,3,5),true,(75591/250000)⟩⟩, .regular ⟨.polynomial 28,[422, 417, 19],⟨areaIndex (0,3,7),true,(87589/250000)⟩⟩,
   .regular ⟨.polynomial 87,[423, 377, 18],⟨areaIndex (3,8,9),false,(474467/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 419, 17],⟨areaIndex (0,4,7),true,(6052/15625)⟩⟩,
   .regular ⟨.polynomial 29,[21, 420, 389],⟨areaIndex (0,5,7),true,(6887/20000)⟩⟩, .regular ⟨.polynomial 61,[407, 405, 27],⟨areaIndex (2,3,4),true,(88703/250000)⟩⟩,
   .regular ⟨.polynomial 74,[406, 26, 393],⟨areaIndex (2,4,9),true,(5687/20000)⟩⟩, .regular ⟨.polynomial 33,[404, 20, 390],⟨areaIndex (2,5,9),true,(188449/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(188449/500000)⟩, ⟨areaIndex (2,4,9),true,(5687/20000)⟩, ⟨areaIndex (2,3,4),true,(88703/250000)⟩,
   ⟨areaIndex (0,5,7),true,(6887/20000)⟩, ⟨areaIndex (0,4,7),true,(6052/15625)⟩, ⟨areaIndex (3,8,9),false,(474467/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(87589/250000)⟩, ⟨areaIndex (0,3,5),true,(75591/250000)⟩, ⟨areaIndex (0,2,9),true,(167671/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(64747/250000)⟩, ⟨areaIndex (0,2,3),true,(19309/25000)⟩, ⟨areaIndex (3,8,9),true,(390897/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[26, 5, 390],⟨areaIndex (3,7,9),false,(217111/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 396, 393],⟨areaIndex (4,5,9),true,(441397/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 397, 392],⟨areaIndex (4,8,9),true,(343781/1000000)⟩⟩, .regular ⟨.polynomial 75,[3],⟨areaIndex (4,5,9),false,(311551/500000)⟩⟩,
   .regular ⟨.polynomial 39,[39],⟨areaIndex (1,2,5),true,(89677/250000)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (2,4,5),false,(161297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[394, 420, 29, 33, 16, 41, 8],⟨areaIndex (2,3,8),true,(26681/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[395, 421, 30, 34, 19, 47, 415],⟨areaIndex (2,7,8),true,(152659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[395, 418, 14, 20, 395],⟨areaIndex (0,2,7),false,(198411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[396, 419, 15, 21, 18, 340],⟨areaIndex (2,5,7),false,(79943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[397, 420, 16, 22, 442, 12],⟨areaIndex (3,4,7),true,(84993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[398, 4, 440, 29, 398],⟨areaIndex (0,2,8),false,(160141/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(160141/500000)⟩, ⟨areaIndex (3,4,7),true,(84993/500000)⟩, ⟨areaIndex (2,5,7),false,(79943/200000)⟩,
   ⟨areaIndex (0,2,7),false,(198411/500000)⟩, ⟨areaIndex (2,7,8),true,(152659/1000000)⟩, ⟨areaIndex (2,3,8),true,(26681/62500)⟩,
   ⟨areaIndex (2,4,5),false,(161297/250000)⟩, ⟨areaIndex (1,2,5),true,(89677/250000)⟩, ⟨areaIndex (4,5,9),false,(311551/500000)⟩,
   ⟨areaIndex (4,8,9),true,(343781/1000000)⟩, ⟨areaIndex (4,5,9),true,(441397/1000000)⟩, ⟨areaIndex (3,7,9),false,(217111/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[399, 5, 441, 30, 20, 395],⟨areaIndex (0,8,9),false,(17153/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[58, 39, 437, 442, 4, 423],⟨areaIndex (2,7,8),false,(39791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, false⟩,[59, 40, 438, 443, 397, 13],⟨areaIndex (3,8,9),false,(474019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[346, 34, 48, 425, 402, 22],⟨areaIndex (0,3,7),false,(102981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[347, 35, 49, 426, 10, 390],⟨areaIndex (4,5,7),false,(201159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[348, 30, 422, 10, 52, 12],⟨areaIndex (1,2,8),true,(51403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[349, 31, 423, 11, 349],⟨areaIndex (3,5,8),false,(12097/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[9, 412, 11, 424, 13, 427],⟨areaIndex (2,4,8),false,(80831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 413, 12, 425, 22, 422, 9],⟨areaIndex (3,4,8),true,(85913/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[6, 411, 50, 47, 56, 3, 439],⟨areaIndex (1,2,7),true,(175891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[7, 412, 51, 48, 433, 427, 22],⟨areaIndex (2,5,7),true,(168217/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[19, 415, 418, 43, 24, 23],⟨areaIndex (2,7,9),true,(98693/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(98693/1000000)⟩, ⟨areaIndex (2,5,7),true,(168217/500000)⟩, ⟨areaIndex (1,2,7),true,(175891/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(85913/500000)⟩, ⟨areaIndex (2,4,8),false,(80831/250000)⟩, ⟨areaIndex (3,5,8),false,(12097/31250)⟩,
   ⟨areaIndex (1,2,8),true,(51403/250000)⟩, ⟨areaIndex (4,5,7),false,(201159/500000)⟩, ⟨areaIndex (0,3,7),false,(102981/250000)⟩,
   ⟨areaIndex (3,8,9),false,(474019/1000000)⟩, ⟨areaIndex (2,7,8),false,(39791/200000)⟩, ⟨areaIndex (0,8,9),false,(17153/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 69,[42, 453, 17],⟨areaIndex (0,2,3),true,(97029/125000)⟩⟩, .regular ⟨.polynomial 0,[9, 454, 449],⟨areaIndex (3,7,8),false,(56481/250000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 441, 436],⟨areaIndex (1,2,3),true,(361891/1000000)⟩⟩, .regular ⟨.polynomial 1,[437, 435, 16],⟨areaIndex (2,3,4),true,(177993/500000)⟩⟩,
   .regular ⟨.polynomial 2,[359, 438, 5],⟨areaIndex (3,5,7),false,(238783/500000)⟩⟩, .regular ⟨.polynomial 47,[434, 21, 422],⟨areaIndex (2,5,7),true,(338659/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[3, 45, 25, 2, 361],⟨areaIndex (1,2,4),true,(65337/200000)⟩⟩, .regular ⟨.polynomial 89,[4, 436, 26, 24, 362],⟨areaIndex (1,2,8),true,(205939/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[38, 440, 36, 442, 23],⟨areaIndex (3,4,7),true,(34577/200000)⟩⟩, .regular ⟨.polynomial 76,[39, 9, 50, 443, 24],⟨areaIndex (3,7,9),true,(133999/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[442, 426, 4, 429, 17],⟨areaIndex (2,7,9),true,(49891/500000)⟩⟩, .regular ⟨.polynomial 83,[464, 49, 459, 51, 9],⟨areaIndex (0,1,8),true,(4487/25000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4487/25000)⟩, ⟨areaIndex (2,7,9),true,(49891/500000)⟩, ⟨areaIndex (3,7,9),true,(133999/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(34577/200000)⟩, ⟨areaIndex (1,2,8),true,(205939/1000000)⟩, ⟨areaIndex (1,2,4),true,(65337/200000)⟩,
   ⟨areaIndex (2,5,7),true,(338659/1000000)⟩, ⟨areaIndex (3,5,7),false,(238783/500000)⟩, ⟨areaIndex (2,3,4),true,(177993/500000)⟩,
   ⟨areaIndex (1,2,3),true,(361891/1000000)⟩, ⟨areaIndex (3,7,8),false,(56481/250000)⟩, ⟨areaIndex (0,2,3),true,(97029/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 84,[465, 28, 460, 29, 24],⟨areaIndex (3,7,8),true,(42071/250000)⟩⟩, .regular ⟨.polynomial 65,[55, 430, 461, 442, 23],⟨areaIndex (0,5,8),true,(81647/500000)⟩⟩,
   .regular ⟨.polynomial 85,[56, 428, 462, 59, 24],⟨areaIndex (0,8,9),true,(6533/31250)⟩⟩, .regular ⟨.polynomial 86,[468, 36, 0, 18, 24],⟨areaIndex (0,4,8),true,(35807/250000)⟩⟩,
   .regular ⟨.polynomial 66,[0, 430, 464, 37, 27],⟨areaIndex (4,7,8),true,(41257/250000)⟩⟩, .regular ⟨.polynomial 54,[34, 432, 446, 52, 22],⟨areaIndex (2,8,9),true,(196471/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[434, 474, 437, 49, 40, 48, 425],⟨areaIndex (4,5,7),true,(261861/1000000)⟩⟩, .regular ⟨.polynomial 16,[454, 467, 13, 472, 453, 5, 14],⟨areaIndex (0,2,8),true,(259781/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 1, 460, 452, 39, 11, 375],⟨areaIndex (1,4,7),true,(258171/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 438, 455, 7, 51, 450, 36],⟨areaIndex (3,5,8),true,(302299/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[15, 436, 460, 11, 14, 441, 26],⟨areaIndex (1,7,9),true,(181903/1000000)⟩⟩, .regular ⟨.polynomial 71,[22, 437, 457, 8, 53, 5, 32],⟨areaIndex (0,2,7),true,(338523/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(338523/1000000)⟩, ⟨areaIndex (1,7,9),true,(181903/1000000)⟩, ⟨areaIndex (3,5,8),true,(302299/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(258171/1000000)⟩, ⟨areaIndex (0,2,8),true,(259781/1000000)⟩, ⟨areaIndex (4,5,7),true,(261861/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(196471/1000000)⟩, ⟨areaIndex (4,7,8),true,(41257/250000)⟩, ⟨areaIndex (0,4,8),true,(35807/250000)⟩,
   ⟨areaIndex (0,8,9),true,(6533/31250)⟩, ⟨areaIndex (0,5,8),true,(81647/500000)⟩, ⟨areaIndex (3,7,8),true,(42071/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 71,[23, 438, 458, 9, 54, 6, 39],⟨areaIndex (3,8,9),true,(404379/1000000)⟩⟩, .regular ⟨.polynomial 91,[1, 55, 459],⟨areaIndex (0,2,3),true,(781879/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[437, 2, 460],⟨areaIndex (0,3,7),false,(81731/200000)⟩⟩, .regular ⟨.polynomial 78,[3, 54, 41],⟨areaIndex (0,2,5),true,(141579/500000)⟩⟩,
   .regular ⟨.polynomial 28,[481, 476, 15],⟨areaIndex (0,3,7),true,(88571/250000)⟩⟩, .regular ⟨.polynomial 87,[482, 14, 4],⟨areaIndex (0,3,9),true,(141287/200000)⟩⟩,
   .regular ⟨.polynomial 87,[483, 437, 15],⟨areaIndex (3,8,9),false,(233287/500000)⟩⟩, .regular ⟨.polynomial 68,[15, 479, 14],⟨areaIndex (0,4,7),true,(50157/125000)⟩⟩,
   .regular ⟨.polynomial 92,[11, 9, 451],⟨areaIndex (1,4,9),true,(266537/500000)⟩⟩, .regular ⟨.polynomial 61,[467, 465, 24],⟨areaIndex (2,3,4),true,(71777/200000)⟩⟩,
   .regular ⟨.polynomial 33,[463, 16, 449],⟨areaIndex (2,5,9),true,(382471/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 4, 449],⟨areaIndex (3,7,9),false,(20529/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(20529/100000)⟩, ⟨areaIndex (2,5,9),true,(382471/1000000)⟩, ⟨areaIndex (2,3,4),true,(71777/200000)⟩,
   ⟨areaIndex (1,4,9),true,(266537/500000)⟩, ⟨areaIndex (0,4,7),true,(50157/125000)⟩, ⟨areaIndex (3,8,9),false,(233287/500000)⟩,
   ⟨areaIndex (0,3,9),true,(141287/200000)⟩, ⟨areaIndex (0,3,7),true,(88571/250000)⟩, ⟨areaIndex (0,2,5),true,(141579/500000)⟩,
   ⟨areaIndex (0,3,7),false,(81731/200000)⟩, ⟨areaIndex (0,2,3),true,(781879/1000000)⟩, ⟨areaIndex (3,8,9),true,(404379/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 36,[19, 455, 450],⟨areaIndex (4,8,9),true,(87757/250000)⟩⟩, .regular ⟨.polynomial 39,[34],⟨areaIndex (1,2,5),true,(361891/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(128223/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[451, 477, 23, 27, 13, 36, 5],⟨areaIndex (2,3,8),true,(431711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[452, 478, 24, 28, 16, 42, 472],⟨areaIndex (2,7,8),true,(78277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[452, 475, 12, 17, 452],⟨areaIndex (0,2,7),false,(196447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[453, 476, 13, 18, 14, 397],⟨areaIndex (2,5,7),false,(392799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[454, 477, 14, 19, 499, 9],⟨areaIndex (3,4,7),true,(86681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[455, 4, 497, 24, 455],⟨areaIndex (0,2,8),false,(315467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[18, 32, 493, 498, 3, 479],⟨areaIndex (2,7,8),false,(24113/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, false⟩,[19, 33, 494, 499, 453, 10],⟨areaIndex (3,8,9),false,(232753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[402, 25, 476, 7, 44, 9],⟨areaIndex (1,2,8),true,(104679/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(104679/500000)⟩, ⟨areaIndex (3,8,9),false,(232753/500000)⟩, ⟨areaIndex (2,7,8),false,(24113/125000)⟩,
   ⟨areaIndex (0,2,8),false,(315467/1000000)⟩, ⟨areaIndex (3,4,7),true,(86681/500000)⟩, ⟨areaIndex (2,5,7),false,(392799/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(196447/500000)⟩, ⟨areaIndex (2,7,8),true,(78277/500000)⟩, ⟨areaIndex (2,3,8),true,(431711/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(128223/200000)⟩, ⟨areaIndex (1,2,5),true,(361891/1000000)⟩, ⟨areaIndex (4,8,9),true,(87757/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[403, 26, 477, 8, 403],⟨areaIndex (3,5,8),false,(382289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 466, 8, 478, 15, 475, 5],⟨areaIndex (3,4,8),true,(87489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 464, 40, 37, 47, 2, 492],⟨areaIndex (1,2,7),true,(90107/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[4, 465, 41, 38, 486, 480, 16],⟨areaIndex (2,5,7),true,(21581/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[5, 466, 42, 39, 12, 34],⟨areaIndex (2,7,8),true,(78637/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[6, 467, 43, 40, 31, 468],⟨areaIndex (5,7,8),true,(47007/500000)⟩⟩,
   .regular ⟨.polynomial 93,[30, 25, 488],⟨areaIndex (0,2,3),true,(785807/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 494, 489],⟨areaIndex (1,2,3),true,(183107/500000)⟩⟩,
   .regular ⟨.polynomial 1,[490, 488, 12],⟨areaIndex (2,3,4),true,(179681/500000)⟩⟩, .regular ⟨.polynomial 2,[412, 491, 5],⟨areaIndex (3,5,7),false,(14647/31250)⟩⟩,
   .regular ⟨.polynomial 64,[2, 484, 498, 1, 413],⟨areaIndex (1,3,4),true,(367219/1000000)⟩⟩, .regular ⟨.polynomial 82,[30, 491, 27, 493, 17],⟨areaIndex (3,4,7),true,(4471/25000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4471/25000)⟩, ⟨areaIndex (1,3,4),true,(367219/1000000)⟩, ⟨areaIndex (3,5,7),false,(14647/31250)⟩,
   ⟨areaIndex (2,3,4),true,(179681/500000)⟩, ⟨areaIndex (1,2,3),true,(183107/500000)⟩, ⟨areaIndex (0,2,3),true,(785807/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(47007/500000)⟩, ⟨areaIndex (2,7,8),true,(78637/500000)⟩, ⟨areaIndex (2,5,7),true,(21581/62500)⟩,
   ⟨areaIndex (1,2,7),true,(90107/500000)⟩, ⟨areaIndex (3,4,8),true,(87489/500000)⟩, ⟨areaIndex (3,5,8),false,(382289/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 84,[513, 7, 508, 20, 15],⟨areaIndex (3,7,8),true,(173633/1000000)⟩⟩, .regular ⟨.polynomial 65,[41, 7, 509, 490, 15],⟨areaIndex (0,5,8),true,(171443/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[42, 476, 510, 44, 16],⟨areaIndex (0,8,9),true,(219961/1000000)⟩⟩, .regular ⟨.polynomial 86,[516, 26, 0, 13, 16],⟨areaIndex (0,4,8),true,(152809/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 479, 493, 39, 15],⟨areaIndex (2,8,9),true,(50849/250000)⟩⟩, .regular ⟨.polynomial 94,[43, 479, 4, 480, 18],⟨areaIndex (5,7,8),true,(47541/500000)⟩⟩,
   .regular ⟨.polynomial 16,[501, 514, 14, 519, 500, 4, 8],⟨areaIndex (0,2,8),true,(267627/1000000)⟩⟩, .regular ⟨.polynomial 95,[520, 34, 4, 8, 37, 505, 20],⟨areaIndex (0,1,4),true,(8423/20000)⟩⟩,
   .regular ⟨.polynomial 96,[0, 497, 506, 40, 4, 30, 29],⟨areaIndex (0,1,8),true,(188423/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 3, 503, 7, 40, 498, 27],⟨areaIndex (3,5,8),true,(31461/100000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 484, 504, 7, 41, 5, 23],⟨areaIndex (0,2,7),true,(177867/500000)⟩⟩, .regular ⟨.polynomial 71,[16, 485, 505, 8, 42, 6, 29],⟨areaIndex (3,8,9),true,(210739/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(210739/500000)⟩, ⟨areaIndex (0,2,7),true,(177867/500000)⟩, ⟨areaIndex (3,5,8),true,(31461/100000)⟩,
   ⟨areaIndex (0,1,8),true,(188423/1000000)⟩, ⟨areaIndex (0,1,4),true,(8423/20000)⟩, ⟨areaIndex (0,2,8),true,(267627/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(47541/500000)⟩, ⟨areaIndex (2,8,9),true,(50849/250000)⟩, ⟨areaIndex (0,4,8),true,(152809/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(219961/1000000)⟩, ⟨areaIndex (0,5,8),true,(171443/1000000)⟩, ⟨areaIndex (3,7,8),true,(173633/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 91,[1, 43, 506],⟨areaIndex (0,2,3),true,(401509/500000)⟩⟩, .regular ⟨.polynomial 91,[484, 2, 507],⟨areaIndex (0,3,7),false,(97861/250000)⟩⟩,
   .regular ⟨.polynomial 27,[485, 7, 527],⟨areaIndex (2,3,8),false,(479551/1000000)⟩⟩, .regular ⟨.polynomial 28,[528, 523, 14],⟨areaIndex (0,3,7),true,(359633/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[529, 483, 4],⟨areaIndex (0,8,9),false,(31769/125000)⟩⟩, .regular ⟨.polynomial 87,[530, 14, 5],⟨areaIndex (0,3,9),true,(734439/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[531, 485, 15],⟨areaIndex (3,8,9),false,(455669/1000000)⟩⟩, .regular ⟨.polynomial 61,[513, 511, 19],⟨areaIndex (2,3,4),true,(9121/25000)⟩⟩,
   .regular ⟨.polynomial 97,[40, 509, 10],⟨areaIndex (2,3,5),true,(839321/1000000)⟩⟩, .regular ⟨.polynomial 98,[6, 16, 9],⟨areaIndex (2,3,9),true,(145323/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[511, 17, 497],⟨areaIndex (2,5,9),true,(97349/250000)⟩⟩, .regular ⟨.polynomial 34,[22, 4, 497],⟨areaIndex (3,7,9),false,(47259/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(47259/250000)⟩, ⟨areaIndex (2,5,9),true,(97349/250000)⟩, ⟨areaIndex (2,3,9),true,(145323/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(839321/1000000)⟩, ⟨areaIndex (2,3,4),true,(9121/25000)⟩, ⟨areaIndex (3,8,9),false,(455669/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(734439/1000000)⟩, ⟨areaIndex (0,8,9),false,(31769/125000)⟩, ⟨areaIndex (0,3,7),true,(359633/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(479551/1000000)⟩, ⟨areaIndex (0,3,7),false,(97861/250000)⟩, ⟨areaIndex (0,2,3),true,(401509/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[496, 522, 20, 15, 11, 28, 4],⟨areaIndex (2,3,8),true,(54981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[496, 519, 9, 14, 496],⟨areaIndex (0,2,7),false,(77509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[497, 520, 10, 15, 8, 4],⟨areaIndex (3,7,9),true,(287/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[13, 26, 535, 540, 1, 521],⟨areaIndex (2,7,8),false,(181303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, false⟩,[14, 27, 536, 541, 495, 4],⟨areaIndex (3,8,9),false,(448317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[444, 19, 518, 4, 7, 6],⟨areaIndex (2,8,9),true,(203737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[445, 20, 519, 5, 445],⟨areaIndex (3,5,8),false,(46769/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 505, 4, 30, 10, 520, 8],⟨areaIndex (2,5,7),true,(90653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[3, 506, 5, 31, 7, 2],⟨areaIndex (2,7,8),true,(3403/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[4, 507, 6, 32, 23, 508],⟨areaIndex (5,7,8),true,(50641/500000)⟩⟩,
   .regular ⟨.polynomial 2,[449, 528, 2],⟨areaIndex (3,5,7),false,(112847/250000)⟩⟩, .regular ⟨.polynomial 47,[524, 2, 1],⟨areaIndex (2,5,7),true,(22777/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(22777/62500)⟩, ⟨areaIndex (3,5,7),false,(112847/250000)⟩, ⟨areaIndex (5,7,8),true,(50641/500000)⟩,
   ⟨areaIndex (2,7,8),true,(3403/20000)⟩, ⟨areaIndex (2,5,7),true,(90653/250000)⟩, ⟨areaIndex (3,5,8),false,(46769/125000)⟩,
   ⟨areaIndex (2,8,9),true,(203737/1000000)⟩, ⟨areaIndex (3,8,9),false,(448317/1000000)⟩, ⟨areaIndex (2,7,8),false,(181303/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(287/2000)⟩, ⟨areaIndex (0,2,7),false,(77509/200000)⟩, ⟨areaIndex (2,3,8),true,(54981/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 99,[8, 1, 530, 2, 0],⟨areaIndex (3,7,8),false,(198717/1000000)⟩⟩, .regular ⟨.polynomial 84,[550, 4, 545, 12, 0],⟨areaIndex (0,2,8),true,(7137/25000)⟩⟩,
   .regular ⟨.polynomial 85,[21, 10, 0, 512, 546],⟨areaIndex (2,8,9),false,(52497/250000)⟩⟩, .regular ⟨.polynomial 54,[14, 514, 528, 27, 8],⟨areaIndex (2,8,9),true,(53523/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(53523/250000)⟩, ⟨areaIndex (2,8,9),false,(52497/250000)⟩, ⟨areaIndex (0,2,8),true,(7137/25000)⟩,
   ⟨areaIndex (3,7,8),false,(198717/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (2,8,9)) (low := (53523/250000))
    (high := (52497/250000)) hb42
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpppmStage1
