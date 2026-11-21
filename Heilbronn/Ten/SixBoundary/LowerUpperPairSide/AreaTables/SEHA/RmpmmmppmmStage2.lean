module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((20891/100000),(74863/125000)), ((117559/1000000),(3023/10000)), ((174209/250000),(881577/1000000)), ((2496/3125),(907/1000)), ((214299/500000),(662027/1000000)), ((2496/3125),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((727123/1000000),(865719/1000000)), ((522389/1000000),(663593/1000000)), ((24381/100000),(24817/50000)), ((101997/200000),(49871/62500)), ((420859/500000),(1)), ((30431/250000),(212693/1000000))]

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
  [⟨areaIndex (5,7,9),false,(238590196609/500000000000)⟩, ⟨areaIndex (4,5,9),false,(162367407723/250000000000)⟩, ⟨areaIndex (3,5,9),false,(399998113/500000000)⟩,
   ⟨areaIndex (2,5,7),false,(157824622937/250000000000)⟩, ⟨areaIndex (2,3,5),false,(233798563/250000000)⟩, ⟨areaIndex (1,4,5),false,(662027/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(173239934679/250000000000)⟩, ⟨areaIndex (1,3,5),false,(989067013/1000000000)⟩, ⟨areaIndex (1,2,3),false,(346482163/500000000)⟩,
   ⟨areaIndex (0,7,9),false,(265080788367/500000000000)⟩, ⟨areaIndex (0,3,4),false,(26914930681/50000000000)⟩, ⟨areaIndex (0,2,3),false,(6800893339/7812500000)⟩,
   ⟨areaIndex (0,1,4),false,(64717742401/125000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(168719102793/500000000000)⟩,
   ⟨areaIndex (4,5,7),true,(72091683693/500000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(214299/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(2496/3125)⟩,
   ⟨areaIndex (1,5,9),true,(5845513877/12500000000)⟩, ⟨areaIndex (1,5,7),true,(24861641063/50000000000)⟩, ⟨areaIndex (1,4,9),true,(462906585189/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(2496/3125)⟩,
   ⟨areaIndex (1,3,4),true,(371427611/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(25762658313/125000000000)⟩,
   ⟨areaIndex (1,2,5),true,(15386904/48828125)⟩, ⟨areaIndex (1,2,4),true,(49317/125000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(251569492553/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(368023009037/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(33511699303/62500000000)⟩,
   ⟨areaIndex (0,2,3),true,(15497771029/25000000000)⟩, ⟨areaIndex (0,1,9),true,(7474348979/50000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (238590196609/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (162367407723/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (399998113/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (157824622937/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (233798563/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (662027/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (173239934679/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989067013/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (346482163/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (265080788367/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (26914930681/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (6800893339/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (64717742401/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (168719102793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (72091683693/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (214299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (2496/3125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (5845513877/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (24861641063/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (462906585189/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (2496/3125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (371427611/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (25762658313/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (15386904/48828125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (49317/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (251569492553/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (368023009037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (33511699303/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15497771029/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (7474348979/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 2 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 5 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 5 2 4 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 0 1 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 1 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (5,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((219569/250000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((219569/250000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (4,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (5,7,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 5 0 2 3 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 8 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 8 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 5 1 4 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (3,4,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (3,5,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 8 1 2 3 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 2 3 5 7 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 7 2 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 8 1 3 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 1 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,5,7) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 34, 28],⟨areaIndex (1,2,3),true,(392101/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 35, 29],⟨areaIndex (1,2,7),false,(101393/200000)⟩⟩,
   .regular ⟨.polynomial 1,[50, 45, 49, 46, 12],⟨areaIndex (0,2,8),true,(39947/200000)⟩⟩, .regular ⟨.polynomial 2,[55, 30, 51, 40, 11],⟨areaIndex (0,2,9),true,(23919/250000)⟩⟩,
   .regular ⟨.polynomial 3,[43, 31, 41, 33, 12],⟨areaIndex (2,5,9),true,(37371/250000)⟩⟩, .regular ⟨.polynomial 4,[40, 33, 39, 34, 13],⟨areaIndex (3,5,7),true,(107193/500000)⟩⟩,
   .regular ⟨.polynomial 5,[53, 39, 49, 46, 18],⟨areaIndex (2,4,8),true,(83591/500000)⟩⟩, .regular ⟨.polynomial 6,[50, 39, 49, 40, 19],⟨areaIndex (4,8,9),true,(173527/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[58, 28, 53, 38, 15],⟨areaIndex (0,5,9),true,(197169/1000000)⟩⟩, .regular ⟨.polynomial 8,[40, 22, 39, 24, 9],⟨areaIndex (1,5,8),true,(11753/62500)⟩⟩,
   .regular ⟨.polynomial 9,[39, 25, 35, 4, 13],⟨areaIndex (3,5,8),true,(74623/500000)⟩⟩, .regular ⟨.polynomial 10,[40, 25, 6, 5, 13],⟨areaIndex (2,5,7),true,(159307/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(159307/500000)⟩, ⟨areaIndex (3,5,8),true,(74623/500000)⟩, ⟨areaIndex (1,5,8),true,(11753/62500)⟩,
   ⟨areaIndex (0,5,9),true,(197169/1000000)⟩, ⟨areaIndex (4,8,9),true,(173527/1000000)⟩, ⟨areaIndex (2,4,8),true,(83591/500000)⟩,
   ⟨areaIndex (3,5,7),true,(107193/500000)⟩, ⟨areaIndex (2,5,9),true,(37371/250000)⟩, ⟨areaIndex (0,2,9),true,(23919/250000)⟩,
   ⟨areaIndex (0,2,8),true,(39947/200000)⟩, ⟨areaIndex (1,2,7),false,(101393/200000)⟩, ⟨areaIndex (1,2,3),true,(392101/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[41, 25, 7, 1, 14],⟨areaIndex (2,5,8),true,(120739/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 26, 33, 28, 13],⟨areaIndex (3,5,8),true,(177039/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 27, 31, 29, 14],⟨areaIndex (4,5,8),true,(18773/200000)⟩⟩, .regular ⟨.polynomial 14,[11, 31, 57, 39, 24],⟨areaIndex (2,4,9),true,(105043/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[53, 36, 46, 43, 22],⟨areaIndex (2,5,9),true,(1559/10000)⟩⟩, .regular ⟨.polynomial 16,[53, 63, 39, 69, 51, 64, 28],⟨areaIndex (1,4,7),true,(56061/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 51, 33, 58, 5, 0, 23],⟨areaIndex (2,7,8),true,(70539/500000)⟩⟩, .regular ⟨.polynomial 18,[34, 51, 32, 1, 33, 52, 24],⟨areaIndex (7,8,9),true,(67861/500000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 49, 44, 43, 4, 14, 22],⟨areaIndex (2,4,7),true,(32953/250000)⟩⟩, .regular ⟨.polynomial 20,[72, 34, 54, 12, 64, 51, 22],⟨areaIndex (0,1,8),true,(135147/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 36, 50, 52, 56, 5, 24],⟨areaIndex (1,2,7),true,(13077/62500)⟩⟩, .regular ⟨.polynomial 22,[22, 37, 58, 47, 62, 42, 27],⟨areaIndex (1,7,9),true,(113871/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(113871/500000)⟩, ⟨areaIndex (1,2,7),true,(13077/62500)⟩, ⟨areaIndex (0,1,8),true,(135147/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(32953/250000)⟩, ⟨areaIndex (7,8,9),true,(67861/500000)⟩, ⟨areaIndex (2,7,8),true,(70539/500000)⟩,
   ⟨areaIndex (1,4,7),true,(56061/250000)⟩, ⟨areaIndex (2,5,9),true,(1559/10000)⟩, ⟨areaIndex (2,4,9),true,(105043/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(18773/200000)⟩, ⟨areaIndex (3,5,8),true,(177039/1000000)⟩, ⟨areaIndex (2,5,8),true,(120739/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[2, 67, 57],⟨areaIndex (0,1,4),true,(321147/1000000)⟩⟩, .regular ⟨.polynomial 24,[69, 66, 11],⟨areaIndex (0,3,5),true,(363039/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 60, 54],⟨areaIndex (1,2,3),true,(12351/31250)⟩⟩, .regular ⟨.polynomial 26,[61, 3, 46],⟨areaIndex (1,3,9),true,(206871/500000)⟩⟩,
   .regular ⟨.polynomial 27,[61, 18, 13],⟨areaIndex (1,4,5),true,(374913/1000000)⟩⟩, .regular ⟨.polynomial 28,[57, 8, 51],⟨areaIndex (2,3,4),true,(79453/250000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 11, 45],⟨areaIndex (2,5,7),true,(354817/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 23, 44],⟨areaIndex (4,5,9),true,(45049/125000)⟩⟩,
   .regular ⟨.polynomial 31,[47, 45, 12],⟨areaIndex (5,7,9),true,(160861/500000)⟩⟩, .regular ⟨.polynomial 32,[54],⟨areaIndex (4,5,9),false,(149819/250000)⟩⟩,
   .regular ⟨.polynomial 33,[57],⟨areaIndex (3,5,9),false,(196319/250000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (1,2,5),true,(12351/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12351/31250)⟩, ⟨areaIndex (3,5,9),false,(196319/250000)⟩, ⟨areaIndex (4,5,9),false,(149819/250000)⟩,
   ⟨areaIndex (5,7,9),true,(160861/500000)⟩, ⟨areaIndex (4,5,9),true,(45049/125000)⟩, ⟨areaIndex (2,5,7),true,(354817/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(79453/250000)⟩, ⟨areaIndex (1,4,5),true,(374913/1000000)⟩, ⟨areaIndex (1,3,9),true,(206871/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12351/31250)⟩, ⟨areaIndex (0,3,5),true,(363039/1000000)⟩, ⟨areaIndex (0,1,4),true,(321147/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(170547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[50, 71, 81, 16, 84, 15, 17],⟨areaIndex (2,7,8),true,(47037/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[47, 67, 73, 16, 17, 36, 83],⟨areaIndex (0,7,8),true,(5649/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[48, 68, 74, 17, 11, 66, 63],⟨areaIndex (4,5,7),true,(175873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[46, 26, 31, 74, 14, 11, 70],⟨areaIndex (2,3,8),true,(79269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[47, 27, 32, 75, 76, 64, 36],⟨areaIndex (3,7,8),true,(27513/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[48, 28, 33, 76, 15, 64, 63],⟨areaIndex (3,8,9),true,(178201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[7, 38, 13, 72, 7],⟨areaIndex (2,5,7),false,(299807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[8, 39, 14, 73, 72, 65],⟨areaIndex (3,7,9),true,(46571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 32, 33, 4, 72, 69],⟨areaIndex (4,5,8),true,(48019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 0, 34, 40, 71, 63, 14],⟨areaIndex (7,8,9),true,(37263/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(37263/250000)⟩, ⟨areaIndex (4,5,8),true,(48019/500000)⟩, ⟨areaIndex (3,7,9),true,(46571/500000)⟩,
   ⟨areaIndex (2,5,7),false,(299807/500000)⟩, ⟨areaIndex (3,8,9),true,(178201/500000)⟩, ⟨areaIndex (3,7,8),true,(27513/250000)⟩,
   ⟨areaIndex (2,3,8),true,(79269/200000)⟩, ⟨areaIndex (4,5,7),true,(175873/1000000)⟩, ⟨areaIndex (0,7,8),true,(5649/50000)⟩,
   ⟨areaIndex (2,7,8),true,(47037/250000)⟩, ⟨areaIndex (2,4,5),false,(170547/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 63, 9, 35, 74, 7],⟨areaIndex (4,5,8),true,(101889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[14, 16, 3, 43, 22, 13, 86],⟨areaIndex (1,2,7),true,(25267/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[15, 63, 6, 36, 23, 14, 87],⟨areaIndex (1,2,8),true,(132981/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[16, 64, 7, 37, 86, 81],⟨areaIndex (1,5,8),true,(10001/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[18, 65, 44, 3, 27, 102, 101],⟨areaIndex (0,1,8),true,(138009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[53, 5, 66, 68, 12, 21],⟨areaIndex (4,5,8),true,(20903/200000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 69],⟨areaIndex (3,5,9),true,(354951/500000)⟩⟩, .regular ⟨.polynomial 38,[2, 98, 88],⟨areaIndex (0,1,4),true,(324009/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[97, 16, 71],⟨areaIndex (0,5,7),true,(14949/50000)⟩⟩, .regular ⟨.polynomial 0,[7, 91, 85],⟨areaIndex (1,2,3),true,(43867/100000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 50, 71],⟨areaIndex (4,5,9),true,(185521/500000)⟩⟩, .regular ⟨.polynomial 41,[74, 72, 11],⟨areaIndex (5,7,9),true,(83763/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(83763/250000)⟩, ⟨areaIndex (4,5,9),true,(185521/500000)⟩, ⟨areaIndex (1,2,3),true,(43867/100000)⟩,
   ⟨areaIndex (0,5,7),true,(14949/50000)⟩, ⟨areaIndex (0,1,4),true,(324009/1000000)⟩, ⟨areaIndex (3,5,9),true,(354951/500000)⟩,
   ⟨areaIndex (4,5,8),true,(20903/200000)⟩, ⟨areaIndex (0,1,8),true,(138009/1000000)⟩, ⟨areaIndex (1,5,8),true,(10001/50000)⟩,
   ⟨areaIndex (1,2,8),true,(132981/500000)⟩, ⟨areaIndex (1,2,7),true,(25267/100000)⟩, ⟨areaIndex (4,5,8),true,(101889/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[24, 87, 97, 89, 68],⟨areaIndex (2,5,9),true,(32047/200000)⟩⟩, .regular ⟨.polynomial 42,[89, 6, 88, 55, 24],⟨areaIndex (3,7,9),true,(23693/250000)⟩⟩,
   .regular ⟨.polynomial 43,[112, 91, 36, 26, 69],⟨areaIndex (0,2,5),true,(55043/250000)⟩⟩, .regular ⟨.polynomial 7,[113, 8, 37, 93, 70],⟨areaIndex (0,5,9),true,(238399/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 77, 0, 79, 64],⟨areaIndex (0,5,8),true,(26183/250000)⟩⟩, .regular ⟨.polynomial 12,[59, 78, 10, 80, 65],⟨areaIndex (3,5,8),true,(90069/500000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 79, 7, 81, 66],⟨areaIndex (4,5,8),true,(10659/100000)⟩⟩, .regular ⟨.polynomial 45,[115, 15, 25, 117, 111, 31, 74],⟨areaIndex (0,2,8),true,(39959/200000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 16, 91, 17, 97, 101, 30],⟨areaIndex (1,3,8),true,(238327/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 18, 8, 0, 96, 17, 32],⟨areaIndex (1,8,9),true,(270779/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[103, 15, 0, 93, 102, 4, 77],⟨areaIndex (4,8,9),true,(4413/25000)⟩⟩, .regular ⟨.polynomial 20,[15, 84, 104, 7, 114, 101, 37],⟨areaIndex (0,1,8),true,(3197/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3197/20000)⟩, ⟨areaIndex (4,8,9),true,(4413/25000)⟩, ⟨areaIndex (1,8,9),true,(270779/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(238327/1000000)⟩, ⟨areaIndex (0,2,8),true,(39959/200000)⟩, ⟨areaIndex (4,5,8),true,(10659/100000)⟩,
   ⟨areaIndex (3,5,8),true,(90069/500000)⟩, ⟨areaIndex (0,5,8),true,(26183/250000)⟩, ⟨areaIndex (0,5,9),true,(238399/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(55043/250000)⟩, ⟨areaIndex (3,7,9),true,(23693/250000)⟩, ⟨areaIndex (2,5,9),true,(32047/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[14, 12, 100, 102, 106, 11, 37],⟨areaIndex (1,2,7),true,(10461/40000)⟩⟩, .regular ⟨.polynomial 49,[121, 13, 47, 97, 10, 11, 36],⟨areaIndex (0,7,9),true,(289229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 14, 109, 98, 38, 12, 37],⟨areaIndex (1,7,9),true,(142621/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 118, 108],⟨areaIndex (0,1,4),true,(6917/20000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 36, 91],⟨areaIndex (0,5,7),true,(38839/125000)⟩⟩, .regular ⟨.polynomial 25,[4, 111, 105],⟨areaIndex (1,2,3),true,(17901/40000)⟩⟩,
   .regular ⟨.polynomial 26,[112, 3, 16],⟨areaIndex (1,3,9),true,(236507/500000)⟩⟩, .regular ⟨.polynomial 27,[112, 27, 12],⟨areaIndex (1,4,5),true,(39961/100000)⟩⟩,
   .regular ⟨.polynomial 51,[102, 18, 96],⟨areaIndex (3,4,9),true,(70193/250000)⟩⟩, .regular ⟨.polynomial 52,[75, 46, 19],⟨areaIndex (5,7,9),false,(238059/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 11, 95],⟨areaIndex (4,5,9),true,(37611/100000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(9336/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(9336/15625)⟩, ⟨areaIndex (4,5,9),true,(37611/100000)⟩, ⟨areaIndex (5,7,9),false,(238059/500000)⟩,
   ⟨areaIndex (3,4,9),true,(70193/250000)⟩, ⟨areaIndex (1,4,5),true,(39961/100000)⟩, ⟨areaIndex (1,3,9),true,(236507/500000)⟩,
   ⟨areaIndex (1,2,3),true,(17901/40000)⟩, ⟨areaIndex (0,5,7),true,(38839/125000)⟩, ⟨areaIndex (0,1,4),true,(6917/20000)⟩,
   ⟨areaIndex (1,7,9),true,(142621/500000)⟩, ⟨areaIndex (0,7,9),true,(289229/1000000)⟩, ⟨areaIndex (1,2,7),true,(10461/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(17901/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[97, 118, 128, 13, 11, 10, 101],⟨areaIndex (7,8,9),true,(162779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[94, 114, 120, 13, 14, 18, 130],⟨areaIndex (0,7,8),true,(7269/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[95, 115, 121, 14, 7, 113, 110],⟨areaIndex (4,5,7),true,(44797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[53, 28, 26, 82, 10, 3, 125],⟨areaIndex (1,2,7),true,(5741/20000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[7, 3, 102, 104, 12, 25],⟨areaIndex (0,5,8),true,(107257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 4, 103, 105, 113, 112, 9],⟨areaIndex (3,4,8),true,(129677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 104, 106, 85, 36],⟨areaIndex (3,5,8),true,(9027/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[10, 6, 105, 107, 4, 9],⟨areaIndex (4,5,8),true,(54233/500000)⟩⟩, .regular ⟨.polynomial 53,[137, 3, 1],⟨areaIndex (0,3,5),true,(380797/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 7, 109],⟨areaIndex (0,5,7),true,(316561/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 129, 123],⟨areaIndex (1,2,3),true,(9461/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(9461/20000)⟩, ⟨areaIndex (0,5,7),true,(316561/1000000)⟩, ⟨areaIndex (0,3,5),true,(380797/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(54233/500000)⟩, ⟨areaIndex (3,5,8),true,(9027/50000)⟩, ⟨areaIndex (3,4,8),true,(129677/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(107257/1000000)⟩, ⟨areaIndex (1,2,7),true,(5741/20000)⟩, ⟨areaIndex (4,5,7),true,(44797/250000)⟩,
   ⟨areaIndex (0,7,8),true,(7269/62500)⟩, ⟨areaIndex (7,8,9),true,(162779/1000000)⟩, ⟨areaIndex (1,2,5),true,(17901/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[3, 25, 109],⟨areaIndex (4,5,9),true,(188993/500000)⟩⟩, .regular ⟨.polynomial 41,[112, 110, 11],⟨areaIndex (5,7,9),true,(348779/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 125, 135, 127, 106],⟨areaIndex (2,5,9),true,(167253/1000000)⟩⟩, .regular ⟨.polynomial 43,[149, 128, 5, 14, 106],⟨areaIndex (0,2,5),true,(247401/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 45, 6, 1, 63],⟨areaIndex (0,5,9),true,(131929/500000)⟩⟩, .regular ⟨.polynomial 44,[6, 114, 0, 116, 19],⟨areaIndex (0,5,8),true,(113373/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 47, 137, 3, 65],⟨areaIndex (1,5,9),true,(12439/25000)⟩⟩, .regular ⟨.polynomial 56,[138, 116, 0, 11, 68],⟨areaIndex (1,5,8),true,(26123/125000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 117, 7, 119, 22],⟨areaIndex (4,5,8),true,(3401/31250)⟩⟩, .regular ⟨.polynomial 57,[9, 3, 134, 33, 20, 149, 112],⟨areaIndex (0,2,8),true,(22539/100000)⟩⟩,
   .regular ⟨.polynomial 58,[100, 143, 8, 10, 44, 21, 71],⟨areaIndex (1,2,7),true,(9047/31250)⟩⟩, .regular ⟨.polynomial 59,[136, 123, 8, 129, 134, 19, 72],⟨areaIndex (2,4,7),true,(135621/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(135621/1000000)⟩, ⟨areaIndex (1,2,7),true,(9047/31250)⟩, ⟨areaIndex (0,2,8),true,(22539/100000)⟩,
   ⟨areaIndex (4,5,8),true,(3401/31250)⟩, ⟨areaIndex (1,5,8),true,(26123/125000)⟩, ⟨areaIndex (1,5,9),true,(12439/25000)⟩,
   ⟨areaIndex (0,5,8),true,(113373/1000000)⟩, ⟨areaIndex (0,5,9),true,(131929/500000)⟩, ⟨areaIndex (0,2,5),true,(247401/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(167253/1000000)⟩, ⟨areaIndex (5,7,9),true,(348779/1000000)⟩, ⟨areaIndex (4,5,9),true,(188993/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 60,[53, 141, 5, 17, 29, 3, 115],⟨areaIndex (4,8,9),true,(92017/500000)⟩⟩, .regular ⟨.polynomial 20,[33, 122, 142, 8, 152, 6, 25],⟨areaIndex (0,1,8),true,(172343/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[158, 12, 16, 134, 10, 48, 73],⟨areaIndex (0,7,9),true,(303277/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 13, 146, 135, 26, 49, 74],⟨areaIndex (1,7,9),true,(155283/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 155, 145],⟨areaIndex (0,1,4),true,(358343/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 26, 128],⟨areaIndex (0,5,7),true,(322677/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 148, 142],⟨areaIndex (1,2,3),true,(29719/62500)⟩⟩, .regular ⟨.polynomial 26,[149, 3, 53],⟨areaIndex (1,3,9),true,(249169/500000)⟩⟩,
   .regular ⟨.polynomial 27,[149, 12, 11],⟨areaIndex (1,4,5),true,(6419/15625)⟩⟩, .regular ⟨.polynomial 28,[145, 9, 139],⟨areaIndex (2,3,4),true,(321621/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 9, 131],⟨areaIndex (4,5,9),true,(192933/500000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(29719/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(29719/62500)⟩, ⟨areaIndex (4,5,9),true,(192933/500000)⟩, ⟨areaIndex (2,3,4),true,(321621/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(6419/15625)⟩, ⟨areaIndex (1,3,9),true,(249169/500000)⟩, ⟨areaIndex (1,2,3),true,(29719/62500)⟩,
   ⟨areaIndex (0,5,7),true,(322677/1000000)⟩, ⟨areaIndex (0,1,4),true,(358343/1000000)⟩, ⟨areaIndex (1,7,9),true,(155283/500000)⟩,
   ⟨areaIndex (0,7,9),true,(303277/1000000)⟩, ⟨areaIndex (0,1,8),true,(172343/1000000)⟩, ⟨areaIndex (4,8,9),true,(92017/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[132, 153, 163, 10, 9, 8, 136],⟨areaIndex (7,8,9),true,(169851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[129, 149, 155, 14, 11, 15, 165],⟨areaIndex (0,7,8),true,(24283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[130, 150, 156, 15, 158, 4],⟨areaIndex (3,4,7),true,(93011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[131, 151, 157, 16, 6, 149, 146],⟨areaIndex (4,5,7),true,(45173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[129, 19, 20, 157, 158, 1, 118],⟨areaIndex (3,7,8),true,(22011/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[90, 27, 63, 119, 10, 5, 162],⟨areaIndex (1,2,7),true,(309051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[44, 5, 139, 141, 12, 25],⟨areaIndex (0,5,8),true,(114567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[45, 6, 140, 142, 150, 4, 46],⟨areaIndex (3,4,8),true,(129679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[46, 7, 141, 143, 4, 9],⟨areaIndex (4,5,8),true,(22133/200000)⟩⟩, .regular ⟨.polynomial 37,[4, 144],⟨areaIndex (3,5,9),true,(141981/200000)⟩⟩,
   .regular ⟨.polynomial 53,[174, 3, 38],⟨areaIndex (0,3,5),true,(388107/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 9, 146],⟨areaIndex (0,5,7),true,(164491/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(164491/500000)⟩, ⟨areaIndex (0,3,5),true,(388107/1000000)⟩, ⟨areaIndex (3,5,9),true,(141981/200000)⟩,
   ⟨areaIndex (4,5,8),true,(22133/200000)⟩, ⟨areaIndex (3,4,8),true,(129679/1000000)⟩, ⟨areaIndex (0,5,8),true,(114567/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(309051/1000000)⟩, ⟨areaIndex (3,7,8),true,(22011/200000)⟩, ⟨areaIndex (4,5,7),true,(45173/250000)⟩,
   ⟨areaIndex (3,4,7),true,(93011/1000000)⟩, ⟨areaIndex (0,7,8),true,(24283/200000)⟩, ⟨areaIndex (7,8,9),true,(169851/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[6, 166, 160],⟨areaIndex (1,2,3),true,(495051/1000000)⟩⟩, .regular ⟨.polynomial 61,[161, 25, 10],⟨areaIndex (2,3,4),true,(10051/31250)⟩⟩,
   .regular ⟨.polynomial 40,[5, 25, 147],⟨areaIndex (4,5,9),true,(387699/1000000)⟩⟩, .regular ⟨.polynomial 41,[150, 148, 14],⟨areaIndex (5,7,9),true,(355851/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 163, 173, 165, 144],⟨areaIndex (2,5,9),true,(2672/15625)⟩⟩, .regular ⟨.polynomial 62,[173, 165, 171, 3, 145],⟨areaIndex (3,4,7),true,(23253/250000)⟩⟩,
   .regular ⟨.polynomial 43,[188, 167, 7, 18, 145],⟨areaIndex (0,2,5),true,(32711/125000)⟩⟩, .regular ⟨.polynomial 54,[0, 9, 8, 2, 102],⟨areaIndex (0,5,9),true,(69499/250000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 153, 0, 155, 58],⟨areaIndex (0,5,8),true,(741/6250)⟩⟩, .regular ⟨.polynomial 55,[21, 11, 176, 4, 104],⟨areaIndex (1,5,9),true,(522767/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[177, 155, 0, 50, 107],⟨areaIndex (1,5,8),true,(214779/1000000)⟩⟩, .regular ⟨.polynomial 11,[172, 156, 6, 51, 108],⟨areaIndex (2,5,8),true,(33477/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33477/250000)⟩, ⟨areaIndex (1,5,8),true,(214779/1000000)⟩, ⟨areaIndex (1,5,9),true,(522767/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(741/6250)⟩, ⟨areaIndex (0,5,9),true,(69499/250000)⟩, ⟨areaIndex (0,2,5),true,(32711/125000)⟩,
   ⟨areaIndex (3,4,7),true,(23253/250000)⟩, ⟨areaIndex (2,5,9),true,(2672/15625)⟩, ⟨areaIndex (5,7,9),true,(355851/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(387699/1000000)⟩, ⟨areaIndex (2,3,4),true,(10051/31250)⟩, ⟨areaIndex (1,2,3),true,(495051/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[138, 157, 14, 159, 62],⟨areaIndex (3,5,8),true,(180541/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 158, 10, 160, 63],⟨areaIndex (4,5,8),true,(111023/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 5, 175, 36, 26, 190, 153],⟨areaIndex (0,2,8),true,(60807/250000)⟩⟩, .regular ⟨.polynomial 59,[176, 163, 10, 9, 174, 23, 112],⟨areaIndex (2,4,7),true,(68123/500000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 2, 177, 181, 28, 20, 155],⟨areaIndex (2,4,8),true,(24127/125000)⟩⟩, .regular ⟨.polynomial 60,[19, 182, 7, 21, 33, 3, 156],⟨areaIndex (4,8,9),true,(19123/100000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 163, 183, 10, 193, 8, 66],⟨areaIndex (0,1,8),true,(180411/1000000)⟩⟩, .regular ⟨.polynomial 49,[199, 15, 20, 175, 12, 89, 114],⟨areaIndex (0,7,9),true,(310353/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 16, 187, 176, 32, 90, 115],⟨areaIndex (1,7,9),true,(32581/100000)⟩⟩, .regular ⟨.polynomial 23,[2, 196, 186],⟨areaIndex (0,1,4),true,(366411/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 32, 169],⟨areaIndex (0,5,7),true,(13319/40000)⟩⟩, .regular ⟨.polynomial 26,[189, 2, 93],⟨areaIndex (1,3,9),true,(256791/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(256791/500000)⟩, ⟨areaIndex (0,5,7),true,(13319/40000)⟩, ⟨areaIndex (0,1,4),true,(366411/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(32581/100000)⟩, ⟨areaIndex (0,7,9),true,(310353/1000000)⟩, ⟨areaIndex (0,1,8),true,(180411/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(19123/100000)⟩, ⟨areaIndex (2,4,8),true,(24127/125000)⟩, ⟨areaIndex (2,4,7),true,(68123/500000)⟩,
   ⟨areaIndex (0,2,8),true,(60807/250000)⟩, ⟨areaIndex (4,5,8),true,(111023/1000000)⟩, ⟨areaIndex (3,5,8),true,(180541/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[189, 13, 10],⟨areaIndex (1,4,5),true,(209401/500000)⟩⟩, .regular ⟨.polynomial 28,[185, 9, 19],⟨areaIndex (2,3,4),true,(161129/500000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 14, 12],⟨areaIndex (2,4,5),true,(437947/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 97, 175],⟨areaIndex (3,4,9),true,(17549/62500)⟩⟩,
   .regular ⟨.polynomial 30,[14, 10, 173],⟨areaIndex (4,5,9),true,(395253/1000000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (4,5,9),false,(149373/250000)⟩⟩,
   .regular ⟨.polynomial 34,[29],⟨areaIndex (1,2,5),true,(495051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[175, 196, 206, 12, 11, 10, 179],⟨areaIndex (7,8,9),true,(173861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[172, 192, 198, 38, 13, 17, 208],⟨areaIndex (0,7,8),true,(31223/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[173, 193, 199, 39, 201, 7],⟨areaIndex (3,4,7),true,(11637/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[174, 194, 200, 40, 9, 7, 189],⟨areaIndex (4,5,7),true,(91509/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[172, 21, 24, 200, 201, 1, 161],⟨areaIndex (3,7,8),true,(110083/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(110083/1000000)⟩, ⟨areaIndex (4,5,7),true,(91509/500000)⟩, ⟨areaIndex (3,4,7),true,(11637/125000)⟩,
   ⟨areaIndex (0,7,8),true,(31223/250000)⟩, ⟨areaIndex (7,8,9),true,(173861/1000000)⟩, ⟨areaIndex (1,2,5),true,(495051/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(149373/250000)⟩, ⟨areaIndex (4,5,9),true,(395253/1000000)⟩, ⟨areaIndex (3,4,9),true,(17549/62500)⟩,
   ⟨areaIndex (2,4,5),true,(437947/1000000)⟩, ⟨areaIndex (2,3,4),true,(161129/500000)⟩, ⟨areaIndex (1,4,5),true,(209401/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[133, 32, 106, 162, 35, 5, 205],⟨areaIndex (1,2,7),true,(323713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[87, 5, 182, 184, 14, 29],⟨areaIndex (0,5,8),true,(5967/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[88, 6, 183, 185, 193, 4, 10],⟨areaIndex (3,4,8),true,(64849/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[89, 7, 184, 186, 4, 10],⟨areaIndex (4,5,8),true,(112953/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 187],⟨areaIndex (3,5,9),true,(709933/1000000)⟩⟩, .regular ⟨.polynomial 53,[217, 3, 28],⟨areaIndex (0,3,5),true,(392881/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 9, 189],⟨areaIndex (0,5,7),true,(21077/62500)⟩⟩, .regular ⟨.polynomial 0,[6, 209, 203],⟨areaIndex (1,2,3),true,(509713/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[204, 28, 10],⟨areaIndex (2,3,4),true,(161171/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 27, 190],⟨areaIndex (4,5,9),true,(397183/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[193, 191, 14],⟨areaIndex (5,7,9),true,(359861/1000000)⟩⟩, .regular ⟨.polynomial 3,[16, 206, 216, 208, 187],⟨areaIndex (2,5,9),true,(173631/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(173631/1000000)⟩, ⟨areaIndex (5,7,9),true,(359861/1000000)⟩, ⟨areaIndex (4,5,9),true,(397183/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161171/500000)⟩, ⟨areaIndex (1,2,3),true,(509713/1000000)⟩, ⟨areaIndex (0,5,7),true,(21077/62500)⟩,
   ⟨areaIndex (0,3,5),true,(392881/1000000)⟩, ⟨areaIndex (3,5,9),true,(709933/1000000)⟩, ⟨areaIndex (4,5,8),true,(112953/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64849/500000)⟩, ⟨areaIndex (0,5,8),true,(5967/50000)⟩, ⟨areaIndex (1,2,7),true,(323713/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 62,[216, 208, 214, 3, 188],⟨areaIndex (3,4,7),true,(23277/250000)⟩⟩, .regular ⟨.polynomial 42,[209, 8, 208, 175, 144],⟨areaIndex (3,7,9),true,(3791/40000)⟩⟩,
   .regular ⟨.polynomial 43,[232, 211, 8, 19, 189],⟨areaIndex (0,2,5),true,(67937/250000)⟩⟩, .regular ⟨.polynomial 54,[0, 10, 9, 3, 146],⟨areaIndex (0,5,9),true,(57583/200000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 197, 0, 199, 102],⟨areaIndex (0,5,8),true,(122109/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 12, 220, 5, 148],⟨areaIndex (1,5,9),true,(67549/125000)⟩⟩,
   .regular ⟨.polynomial 56,[221, 199, 0, 41, 151],⟨areaIndex (1,5,8),true,(13677/62500)⟩⟩, .regular ⟨.polynomial 11,[216, 200, 7, 42, 152],⟨areaIndex (2,5,8),true,(134511/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 201, 10, 203, 106],⟨areaIndex (4,5,8),true,(11333/100000)⟩⟩, .regular ⟨.polynomial 57,[13, 4, 218, 38, 26, 233, 196],⟨areaIndex (0,2,8),true,(255167/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[219, 206, 10, 9, 217, 23, 155],⟨areaIndex (2,4,7),true,(136853/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 2, 220, 224, 28, 20, 198],⟨areaIndex (2,4,8),true,(198423/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(198423/1000000)⟩, ⟨areaIndex (2,4,7),true,(136853/1000000)⟩, ⟨areaIndex (0,2,8),true,(255167/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11333/100000)⟩, ⟨areaIndex (2,5,8),true,(134511/1000000)⟩, ⟨areaIndex (1,5,8),true,(13677/62500)⟩,
   ⟨areaIndex (1,5,9),true,(67549/125000)⟩, ⟨areaIndex (0,5,8),true,(122109/1000000)⟩, ⟨areaIndex (0,5,9),true,(57583/200000)⟩,
   ⟨areaIndex (0,2,5),true,(67937/250000)⟩, ⟨areaIndex (3,7,9),true,(3791/40000)⟩, ⟨areaIndex (3,4,7),true,(23277/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 60,[19, 225, 6, 21, 36, 3, 199],⟨areaIndex (4,8,9),true,(196463/1000000)⟩⟩, .regular ⟨.polynomial 20,[39, 206, 226, 9, 236, 7, 31],⟨areaIndex (0,1,8),true,(92979/500000)⟩⟩,
   .regular ⟨.polynomial 49,[242, 15, 20, 218, 11, 12, 157],⟨areaIndex (0,7,9),true,(62927/200000)⟩⟩, .regular ⟨.polynomial 22,[19, 16, 230, 219, 32, 13, 158],⟨areaIndex (1,7,9),true,(16793/50000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 239, 229],⟨areaIndex (0,1,4),true,(185979/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 32, 212],⟨areaIndex (0,5,7),true,(340001/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[232, 2, 16],⟨areaIndex (1,3,9),true,(104727/200000)⟩⟩, .regular ⟨.polynomial 27,[232, 12, 10],⟨areaIndex (1,4,5),true,(212581/500000)⟩⟩,
   .regular ⟨.polynomial 28,[228, 9, 19],⟨areaIndex (2,3,4),true,(322961/1000000)⟩⟩, .regular ⟨.polynomial 64,[9, 13, 12],⟨areaIndex (2,4,5),true,(55783/125000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 20, 218],⟨areaIndex (3,4,9),true,(280883/1000000)⟩⟩, .regular ⟨.polynomial 52,[197, 168, 21],⟨areaIndex (5,7,9),false,(95223/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(95223/200000)⟩, ⟨areaIndex (3,4,9),true,(280883/1000000)⟩, ⟨areaIndex (2,4,5),true,(55783/125000)⟩,
   ⟨areaIndex (2,3,4),true,(322961/1000000)⟩, ⟨areaIndex (1,4,5),true,(212581/500000)⟩, ⟨areaIndex (1,3,9),true,(104727/200000)⟩,
   ⟨areaIndex (0,5,7),true,(340001/1000000)⟩, ⟨areaIndex (0,1,4),true,(185979/500000)⟩, ⟨areaIndex (1,7,9),true,(16793/50000)⟩,
   ⟨areaIndex (0,7,9),true,(62927/200000)⟩, ⟨areaIndex (0,1,8),true,(92979/500000)⟩, ⟨areaIndex (4,8,9),true,(196463/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[15, 11, 217],⟨areaIndex (4,5,9),true,(402793/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(597393/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[30],⟨areaIndex (1,2,5),true,(509713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[219, 240, 250, 13, 12, 11, 223],⟨areaIndex (7,8,9),true,(35287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[216, 236, 242, 39, 14, 18, 252],⟨areaIndex (0,7,8),true,(127239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[217, 237, 243, 40, 245, 8],⟨areaIndex (3,4,7),true,(93191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[218, 238, 244, 41, 10, 8, 233],⟨areaIndex (4,5,7),true,(46247/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[216, 22, 24, 244, 245, 1, 205],⟨areaIndex (3,7,8),true,(22023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[177, 33, 30, 206, 36, 5, 249],⟨areaIndex (1,2,7),true,(20891/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 5, 226, 228, 15, 29],⟨areaIndex (0,5,8),true,(122651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[10, 6, 227, 229, 237, 4, 11],⟨areaIndex (3,4,8),true,(16217/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[11, 7, 228, 230, 209, 42],⟨areaIndex (3,5,8),true,(45137/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(45137/250000)⟩, ⟨areaIndex (3,4,8),true,(16217/125000)⟩, ⟨areaIndex (0,5,8),true,(122651/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(20891/62500)⟩, ⟨areaIndex (3,7,8),true,(22023/200000)⟩, ⟨areaIndex (4,5,7),true,(46247/250000)⟩,
   ⟨areaIndex (3,4,7),true,(93191/1000000)⟩, ⟨areaIndex (0,7,8),true,(127239/1000000)⟩, ⟨areaIndex (7,8,9),true,(35287/200000)⟩,
   ⟨areaIndex (1,2,5),true,(509713/1000000)⟩, ⟨areaIndex (4,5,9),false,(597393/1000000)⟩, ⟨areaIndex (4,5,9),true,(402793/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[12, 8, 229, 231, 5, 11],⟨areaIndex (4,5,8),true,(114811/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 232],⟨areaIndex (3,5,9),true,(141993/200000)⟩⟩,
   .regular ⟨.polynomial 53,[262, 4, 2],⟨areaIndex (0,3,5),true,(396199/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 10, 234],⟨areaIndex (0,5,7),true,(34289/100000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 254, 248],⟨areaIndex (1,2,3),true,(8129/15625)⟩⟩, .regular ⟨.polynomial 61,[249, 30, 11],⟨areaIndex (2,3,4),true,(80761/250000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 29, 235],⟨areaIndex (4,5,9),true,(202137/500000)⟩⟩, .regular ⟨.polynomial 41,[238, 236, 15],⟨areaIndex (5,7,9),true,(72487/200000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 251, 261, 253, 232],⟨areaIndex (2,5,9),true,(175599/1000000)⟩⟩, .regular ⟨.polynomial 62,[261, 253, 259, 3, 233],⟨areaIndex (3,4,7),true,(46601/500000)⟩⟩,
   .regular ⟨.polynomial 42,[254, 8, 253, 220, 189],⟨areaIndex (3,7,9),true,(94779/1000000)⟩⟩, .regular ⟨.polynomial 43,[277, 256, 8, 20, 234],⟨areaIndex (0,2,5),true,(139641/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(139641/500000)⟩, ⟨areaIndex (3,7,9),true,(94779/1000000)⟩, ⟨areaIndex (3,4,7),true,(46601/500000)⟩,
   ⟨areaIndex (2,5,9),true,(175599/1000000)⟩, ⟨areaIndex (5,7,9),true,(72487/200000)⟩, ⟨areaIndex (4,5,9),true,(202137/500000)⟩,
   ⟨areaIndex (2,3,4),true,(80761/250000)⟩, ⟨areaIndex (1,2,3),true,(8129/15625)⟩, ⟨areaIndex (0,5,7),true,(34289/100000)⟩,
   ⟨areaIndex (0,3,5),true,(396199/1000000)⟩, ⟨areaIndex (3,5,9),true,(141993/200000)⟩, ⟨areaIndex (4,5,8),true,(114811/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 54,[0, 10, 9, 3, 191],⟨areaIndex (0,5,9),true,(295317/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 242, 0, 244, 25],⟨areaIndex (0,5,8),true,(124661/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 12, 265, 5, 193],⟨areaIndex (1,5,9),true,(553619/1000000)⟩⟩, .regular ⟨.polynomial 56,[266, 244, 0, 15, 196],⟨areaIndex (1,5,8),true,(110939/500000)⟩⟩,
   .regular ⟨.polynomial 11,[261, 245, 7, 16, 197],⟨areaIndex (2,5,8),true,(26993/200000)⟩⟩, .regular ⟨.polynomial 13,[22, 246, 10, 248, 29],⟨areaIndex (4,5,8),true,(115101/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 4, 263, 40, 27, 278, 241],⟨areaIndex (0,2,8),true,(26367/100000)⟩⟩, .regular ⟨.polynomial 59,[264, 251, 10, 9, 262, 24, 200],⟨areaIndex (2,4,7),true,(137341/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 2, 265, 269, 29, 21, 243],⟨areaIndex (2,4,8),true,(40501/200000)⟩⟩, .regular ⟨.polynomial 60,[19, 270, 6, 22, 38, 3, 244],⟨areaIndex (4,8,9),true,(200311/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 251, 271, 9, 281, 7, 32],⟨areaIndex (0,1,8),true,(11879/62500)⟩⟩, .regular ⟨.polynomial 49,[287, 15, 20, 263, 11, 12, 202],⟨areaIndex (0,7,9),true,(317523/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(317523/1000000)⟩, ⟨areaIndex (0,1,8),true,(11879/62500)⟩, ⟨areaIndex (4,8,9),true,(200311/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(40501/200000)⟩, ⟨areaIndex (2,4,7),true,(137341/1000000)⟩, ⟨areaIndex (0,2,8),true,(26367/100000)⟩,
   ⟨areaIndex (4,5,8),true,(115101/1000000)⟩, ⟨areaIndex (2,5,8),true,(26993/200000)⟩, ⟨areaIndex (1,5,8),true,(110939/500000)⟩,
   ⟨areaIndex (1,5,9),true,(553619/1000000)⟩, ⟨areaIndex (0,5,8),true,(124661/1000000)⟩, ⟨areaIndex (0,5,9),true,(295317/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[19, 16, 275, 264, 33, 13, 203],⟨areaIndex (1,7,9),true,(171527/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 284, 274],⟨areaIndex (0,1,4),true,(5876/15625)⟩⟩,
   .regular ⟨.polynomial 50,[12, 33, 257],⟨areaIndex (0,5,7),true,(3449/10000)⟩⟩, .regular ⟨.polynomial 26,[277, 2, 16],⟨areaIndex (1,3,9),true,(530833/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[277, 12, 10],⟨areaIndex (1,4,5),true,(429979/1000000)⟩⟩, .regular ⟨.polynomial 28,[273, 9, 19],⟨areaIndex (2,3,4),true,(323543/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 13, 12],⟨areaIndex (2,4,5),true,(452571/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 20, 263],⟨areaIndex (3,4,9),true,(280981/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[242, 213, 21],⟨areaIndex (5,7,9),false,(476111/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 11, 262],⟨areaIndex (4,5,9),true,(102103/250000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(119459/200000)⟩⟩, .regular ⟨.polynomial 34,[30],⟨areaIndex (1,2,5),true,(8129/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(8129/15625)⟩, ⟨areaIndex (4,5,9),false,(119459/200000)⟩, ⟨areaIndex (4,5,9),true,(102103/250000)⟩,
   ⟨areaIndex (5,7,9),false,(476111/1000000)⟩, ⟨areaIndex (3,4,9),true,(280981/1000000)⟩, ⟨areaIndex (2,4,5),true,(452571/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(323543/1000000)⟩, ⟨areaIndex (1,4,5),true,(429979/1000000)⟩, ⟨areaIndex (1,3,9),true,(530833/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(3449/10000)⟩, ⟨areaIndex (0,1,4),true,(5876/15625)⟩, ⟨areaIndex (1,7,9),true,(171527/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[264, 285, 295, 13, 298, 39, 16],⟨areaIndex (2,7,8),true,(53537/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[265, 286, 296, 14, 13, 12, 269],⟨areaIndex (7,8,9),true,(89123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[262, 282, 288, 41, 15, 19, 298],⟨areaIndex (0,7,8),true,(128931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[263, 283, 289, 42, 291, 9],⟨areaIndex (3,4,7),true,(93269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[264, 284, 290, 43, 11, 9, 279],⟨areaIndex (4,5,7),true,(186481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[262, 23, 25, 290, 291, 1, 251],⟨areaIndex (3,7,8),true,(55071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[223, 34, 31, 252, 37, 6, 295],⟨areaIndex (1,2,7),true,(170881/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[10, 5, 272, 274, 16, 30],⟨areaIndex (0,5,8),true,(25011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 6, 273, 275, 283, 4, 12],⟨areaIndex (3,4,8),true,(129771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 7, 274, 276, 255, 43],⟨areaIndex (3,5,8),true,(36111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[13, 8, 275, 277, 5, 12],⟨areaIndex (4,5,8),true,(116201/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 278],⟨areaIndex (3,5,9),true,(88749/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(88749/125000)⟩, ⟨areaIndex (4,5,8),true,(116201/1000000)⟩, ⟨areaIndex (3,5,8),true,(36111/200000)⟩,
   ⟨areaIndex (3,4,8),true,(129771/1000000)⟩, ⟨areaIndex (0,5,8),true,(25011/200000)⟩, ⟨areaIndex (1,2,7),true,(170881/500000)⟩,
   ⟨areaIndex (3,7,8),true,(55071/500000)⟩, ⟨areaIndex (4,5,7),true,(186481/1000000)⟩, ⟨areaIndex (3,4,7),true,(93269/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128931/1000000)⟩, ⟨areaIndex (7,8,9),true,(89123/500000)⟩, ⟨areaIndex (2,7,8),true,(53537/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 53,[308, 4, 2],⟨areaIndex (0,3,5),true,(39861/100000)⟩⟩, .regular ⟨.polynomial 39,[5, 10, 280],⟨areaIndex (0,5,7),true,(173493/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 300, 294],⟨areaIndex (1,2,3),true,(263881/500000)⟩⟩, .regular ⟨.polynomial 61,[295, 31, 11],⟨areaIndex (2,3,4),true,(32361/100000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 30, 281],⟨areaIndex (4,5,9),true,(51189/125000)⟩⟩, .regular ⟨.polynomial 41,[284, 282, 15],⟨areaIndex (5,7,9),true,(182123/500000)⟩⟩,
   .regular ⟨.polynomial 3,[18, 297, 307, 299, 278],⟨areaIndex (2,5,9),true,(88507/500000)⟩⟩, .regular ⟨.polynomial 62,[307, 299, 305, 3, 279],⟨areaIndex (3,4,7),true,(46639/500000)⟩⟩,
   .regular ⟨.polynomial 42,[300, 8, 299, 266, 235],⟨areaIndex (3,7,9),true,(94781/1000000)⟩⟩, .regular ⟨.polynomial 43,[323, 302, 8, 21, 280],⟨areaIndex (0,2,5),true,(284773/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 10, 9, 3, 237],⟨areaIndex (0,5,9),true,(37589/125000)⟩⟩, .regular ⟨.polynomial 44,[9, 288, 0, 290, 26],⟨areaIndex (0,5,8),true,(31629/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(31629/250000)⟩, ⟨areaIndex (0,5,9),true,(37589/125000)⟩, ⟨areaIndex (0,2,5),true,(284773/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94781/1000000)⟩, ⟨areaIndex (3,4,7),true,(46639/500000)⟩, ⟨areaIndex (2,5,9),true,(88507/500000)⟩,
   ⟨areaIndex (5,7,9),true,(182123/500000)⟩, ⟨areaIndex (4,5,9),true,(51189/125000)⟩, ⟨areaIndex (2,3,4),true,(32361/100000)⟩,
   ⟨areaIndex (1,2,3),true,(263881/500000)⟩, ⟨areaIndex (0,5,7),true,(173493/500000)⟩, ⟨areaIndex (0,3,5),true,(39861/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 55,[24, 12, 311, 5, 239],⟨areaIndex (1,5,9),true,(563133/1000000)⟩⟩, .regular ⟨.polynomial 56,[312, 290, 0, 15, 242],⟨areaIndex (1,5,8),true,(22407/100000)⟩⟩,
   .regular ⟨.polynomial 11,[307, 291, 7, 16, 243],⟨areaIndex (2,5,8),true,(33823/250000)⟩⟩, .regular ⟨.polynomial 12,[273, 292, 15, 294, 30],⟨areaIndex (3,5,8),true,(180561/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 293, 11, 295, 31],⟨areaIndex (4,5,8),true,(1819/15625)⟩⟩, .regular ⟨.polynomial 57,[14, 5, 310, 42, 29, 325, 288],⟨areaIndex (0,2,8),true,(269913/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[311, 298, 11, 10, 309, 25, 247],⟨areaIndex (2,4,7),true,(137703/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 2, 312, 316, 31, 22, 290],⟨areaIndex (2,4,8),true,(205481/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 317, 7, 23, 40, 3, 291],⟨areaIndex (4,8,9),true,(13/64)⟩⟩, .regular ⟨.polynomial 20,[43, 298, 318, 10, 328, 8, 34],⟨areaIndex (0,1,8),true,(6033/31250)⟩⟩,
   .regular ⟨.polynomial 49,[334, 16, 21, 310, 12, 13, 249],⟨areaIndex (0,7,9),true,(319583/1000000)⟩⟩, .regular ⟨.polynomial 22,[20, 17, 322, 311, 35, 14, 250],⟨areaIndex (1,7,9),true,(34821/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(34821/100000)⟩, ⟨areaIndex (0,7,9),true,(319583/1000000)⟩, ⟨areaIndex (0,1,8),true,(6033/31250)⟩,
   ⟨areaIndex (4,8,9),true,(13/64)⟩, ⟨areaIndex (2,4,8),true,(205481/1000000)⟩, ⟨areaIndex (2,4,7),true,(137703/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(269913/1000000)⟩, ⟨areaIndex (4,5,8),true,(1819/15625)⟩, ⟨areaIndex (3,5,8),true,(180561/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33823/250000)⟩, ⟨areaIndex (1,5,8),true,(22407/100000)⟩, ⟨areaIndex (1,5,9),true,(563133/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[2, 331, 321],⟨areaIndex (0,1,4),true,(23691/62500)⟩⟩, .regular ⟨.polynomial 50,[13, 34, 304],⟨areaIndex (0,5,7),true,(348447/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[324, 2, 17],⟨areaIndex (1,3,9),true,(535991/1000000)⟩⟩, .regular ⟨.polynomial 27,[324, 13, 10],⟨areaIndex (1,4,5),true,(216743/500000)⟩⟩,
   .regular ⟨.polynomial 28,[320, 9, 20],⟨areaIndex (2,3,4),true,(323981/1000000)⟩⟩, .regular ⟨.polynomial 64,[9, 14, 12],⟨areaIndex (2,4,5),true,(457189/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 41, 309],⟨areaIndex (2,5,7),true,(11061/25000)⟩⟩, .regular ⟨.polynomial 51,[23, 22, 311],⟨areaIndex (3,4,9),true,(281059/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 11, 309],⟨areaIndex (4,5,9),true,(412541/1000000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (4,5,9),false,(597217/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[31],⟨areaIndex (1,2,5),true,(263881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[311, 332, 342, 13, 12, 11, 315],⟨areaIndex (7,8,9),true,(89771/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(89771/500000)⟩, ⟨areaIndex (1,2,5),true,(263881/500000)⟩, ⟨areaIndex (4,5,9),false,(597217/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(412541/1000000)⟩, ⟨areaIndex (3,4,9),true,(281059/1000000)⟩, ⟨areaIndex (2,5,7),true,(11061/25000)⟩,
   ⟨areaIndex (2,4,5),true,(457189/1000000)⟩, ⟨areaIndex (2,3,4),true,(323981/1000000)⟩, ⟨areaIndex (1,4,5),true,(216743/500000)⟩,
   ⟨areaIndex (1,3,9),true,(535991/1000000)⟩, ⟨areaIndex (0,5,7),true,(348447/1000000)⟩, ⟨areaIndex (0,1,4),true,(23691/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[308, 328, 334, 41, 14, 18, 344],⟨areaIndex (0,7,8),true,(13017/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[309, 329, 335, 42, 337, 8],⟨areaIndex (3,4,7),true,(5833/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[310, 330, 336, 43, 10, 8, 325],⟨areaIndex (4,5,7),true,(187571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[311, 331, 337, 44, 26, 32, 268],⟨areaIndex (5,7,9),false,(475167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[309, 23, 26, 337, 45, 21, 9],⟨areaIndex (2,7,8),true,(43279/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[310, 24, 27, 338, 339, 3, 299],⟨areaIndex (3,7,8),true,(110163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[311, 25, 28, 339, 15, 10, 42],⟨areaIndex (3,8,9),true,(386143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[272, 37, 34, 301, 40, 8, 344],⟨areaIndex (1,2,7),true,(5424/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[273, 321, 1, 28, 337, 37],⟨areaIndex (2,5,8),true,(135293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[5, 9, 322, 324, 19, 34],⟨areaIndex (0,5,8),true,(127053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[6, 10, 323, 325, 333, 8, 14],⟨areaIndex (3,4,8),true,(129871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 11, 324, 326, 305, 47],⟨areaIndex (3,5,8),true,(180919/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(180919/1000000)⟩, ⟨areaIndex (3,4,8),true,(129871/1000000)⟩, ⟨areaIndex (0,5,8),true,(127053/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(135293/1000000)⟩, ⟨areaIndex (1,2,7),true,(5424/15625)⟩, ⟨areaIndex (3,8,9),true,(386143/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(110163/1000000)⟩, ⟨areaIndex (2,7,8),true,(43279/200000)⟩, ⟨areaIndex (5,7,9),false,(475167/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(187571/1000000)⟩, ⟨areaIndex (3,4,7),true,(5833/62500)⟩, ⟨areaIndex (0,7,8),true,(13017/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[8, 12, 325, 327, 9, 15],⟨areaIndex (4,5,8),true,(58727/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 328],⟨areaIndex (3,5,9),true,(710013/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[358, 4, 2],⟨areaIndex (0,3,5),true,(100243/250000)⟩⟩, .regular ⟨.polynomial 39,[5, 14, 330],⟨areaIndex (0,5,7),true,(350223/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 350, 344],⟨areaIndex (1,2,3),true,(33321/62500)⟩⟩, .regular ⟨.polynomial 61,[345, 34, 15],⟨areaIndex (2,3,4),true,(324031/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 13, 333],⟨areaIndex (2,5,7),true,(27793/62500)⟩⟩, .regular ⟨.polynomial 40,[6, 34, 332],⟨areaIndex (4,5,9),true,(413579/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[335, 333, 20],⟨areaIndex (5,7,9),true,(182771/500000)⟩⟩, .regular ⟨.polynomial 66,[22, 345, 358, 2, 319],⟨areaIndex (2,5,9),true,(17839/100000)⟩⟩,
   .regular ⟨.polynomial 62,[358, 350, 356, 4, 330],⟨areaIndex (3,4,7),true,(46667/500000)⟩⟩, .regular ⟨.polynomial 42,[351, 9, 350, 317, 286],⟨areaIndex (3,7,9),true,(1481/15625)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1481/15625)⟩, ⟨areaIndex (3,4,7),true,(46667/500000)⟩, ⟨areaIndex (2,5,9),true,(17839/100000)⟩,
   ⟨areaIndex (5,7,9),true,(182771/500000)⟩, ⟨areaIndex (4,5,9),true,(413579/1000000)⟩, ⟨areaIndex (2,5,7),true,(27793/62500)⟩,
   ⟨areaIndex (2,3,4),true,(324031/1000000)⟩, ⟨areaIndex (1,2,3),true,(33321/62500)⟩, ⟨areaIndex (0,5,7),true,(350223/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(100243/250000)⟩, ⟨areaIndex (3,5,9),true,(710013/1000000)⟩, ⟨areaIndex (4,5,8),true,(58727/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[374, 353, 9, 25, 331],⟨areaIndex (0,2,5),true,(289059/1000000)⟩⟩, .regular ⟨.polynomial 54,[0, 11, 10, 3, 288],⟨areaIndex (0,5,9),true,(305143/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 339, 0, 341, 22],⟨areaIndex (0,5,8),true,(32067/250000)⟩⟩, .regular ⟨.polynomial 55,[28, 13, 362, 5, 290],⟨areaIndex (1,5,9),true,(570233/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[363, 341, 0, 16, 293],⟨areaIndex (1,5,8),true,(225967/1000000)⟩⟩, .regular ⟨.polynomial 11,[358, 342, 7, 17, 294],⟨areaIndex (2,5,8),true,(135691/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[324, 343, 16, 345, 26],⟨areaIndex (3,5,8),true,(180923/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 344, 11, 346, 27],⟨areaIndex (4,5,8),true,(117657/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 5, 361, 46, 33, 376, 339],⟨areaIndex (0,2,8),true,(137333/500000)⟩⟩, .regular ⟨.polynomial 59,[362, 349, 11, 10, 360, 30, 298],⟨areaIndex (2,4,7),true,(17251/125000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 2, 363, 367, 35, 23, 341],⟨areaIndex (2,4,8),true,(207821/1000000)⟩⟩, .regular ⟨.polynomial 60,[21, 368, 7, 24, 44, 3, 342],⟨areaIndex (4,8,9),true,(51349/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(51349/250000)⟩, ⟨areaIndex (2,4,8),true,(207821/1000000)⟩, ⟨areaIndex (2,4,7),true,(17251/125000)⟩,
   ⟨areaIndex (0,2,8),true,(137333/500000)⟩, ⟨areaIndex (4,5,8),true,(117657/1000000)⟩, ⟨areaIndex (3,5,8),true,(180923/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(135691/1000000)⟩, ⟨areaIndex (1,5,8),true,(225967/1000000)⟩, ⟨areaIndex (1,5,9),true,(570233/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(32067/250000)⟩, ⟨areaIndex (0,5,9),true,(305143/1000000)⟩, ⟨areaIndex (0,2,5),true,(289059/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[47, 349, 369, 10, 379, 8, 38],⟨areaIndex (0,1,8),true,(195343/1000000)⟩⟩, .regular ⟨.polynomial 49,[385, 16, 22, 361, 12, 13, 300],⟨areaIndex (0,7,9),true,(321159/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 17, 373, 362, 39, 14, 301],⟨areaIndex (1,7,9),true,(87979/250000)⟩⟩, .regular ⟨.polynomial 23,[2, 382, 372],⟨areaIndex (0,1,4),true,(381343/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 39, 355],⟨areaIndex (0,5,7),true,(175719/500000)⟩⟩, .regular ⟨.polynomial 26,[375, 2, 17],⟨areaIndex (1,3,9),true,(5397/10000)⟩⟩,
   .regular ⟨.polynomial 27,[375, 13, 10],⟨areaIndex (1,4,5),true,(27289/62500)⟩⟩, .regular ⟨.polynomial 28,[371, 9, 20],⟨areaIndex (2,3,4),true,(162171/500000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 14, 12],⟨areaIndex (2,4,5),true,(461169/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 40, 360],⟨areaIndex (2,5,7),true,(222543/500000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 22, 362],⟨areaIndex (3,4,9),true,(140559/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 11, 360],⟨areaIndex (4,5,9),true,(416053/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(416053/1000000)⟩, ⟨areaIndex (3,4,9),true,(140559/500000)⟩, ⟨areaIndex (2,5,7),true,(222543/500000)⟩,
   ⟨areaIndex (2,4,5),true,(461169/1000000)⟩, ⟨areaIndex (2,3,4),true,(162171/500000)⟩, ⟨areaIndex (1,4,5),true,(27289/62500)⟩,
   ⟨areaIndex (1,3,9),true,(5397/10000)⟩, ⟨areaIndex (0,5,7),true,(175719/500000)⟩, ⟨areaIndex (0,1,4),true,(381343/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(87979/250000)⟩, ⟨areaIndex (0,7,9),true,(321159/1000000)⟩, ⟨areaIndex (0,1,8),true,(195343/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 32,[1],⟨areaIndex (4,5,9),false,(298579/500000)⟩⟩, .regular ⟨.polynomial 34,[32],⟨areaIndex (1,2,5),true,(33321/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[362, 383, 393, 13, 12, 11, 366],⟨areaIndex (7,8,9),true,(180491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[359, 379, 385, 43, 14, 18, 395],⟨areaIndex (0,7,8),true,(26223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[360, 380, 386, 44, 388, 8],⟨areaIndex (3,4,7),true,(1459/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[361, 381, 387, 45, 10, 8, 376],⟨areaIndex (4,5,7),true,(94263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[362, 382, 388, 46, 26, 32, 319],⟨areaIndex (5,7,9),false,(474029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[360, 23, 26, 388, 47, 21, 9],⟨areaIndex (2,7,8),true,(27289/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[361, 24, 27, 389, 390, 3, 350],⟨areaIndex (3,7,8),true,(5509/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[362, 25, 28, 390, 15, 10, 43],⟨areaIndex (3,8,9),true,(387323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[323, 37, 34, 352, 41, 8, 395],⟨areaIndex (1,2,7),true,(175503/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[324, 372, 1, 28, 388, 37],⟨areaIndex (2,5,8),true,(33923/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33923/250000)⟩, ⟨areaIndex (1,2,7),true,(175503/500000)⟩, ⟨areaIndex (3,8,9),true,(387323/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(5509/50000)⟩, ⟨areaIndex (2,7,8),true,(27289/125000)⟩, ⟨areaIndex (5,7,9),false,(474029/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(94263/500000)⟩, ⟨areaIndex (3,4,7),true,(1459/15625)⟩, ⟨areaIndex (0,7,8),true,(26223/200000)⟩,
   ⟨areaIndex (7,8,9),true,(180491/1000000)⟩, ⟨areaIndex (1,2,5),true,(33321/62500)⟩, ⟨areaIndex (4,5,9),false,(298579/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[5, 9, 373, 375, 19, 34],⟨areaIndex (0,5,8),true,(64407/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[6, 10, 374, 376, 384, 8, 14],⟨areaIndex (3,4,8),true,(6499/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 11, 375, 377, 356, 48],⟨areaIndex (3,5,8),true,(90679/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[8, 12, 376, 378, 9, 15],⟨areaIndex (4,5,8),true,(29653/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 379],⟨areaIndex (3,5,9),true,(71003/100000)⟩⟩, .regular ⟨.polynomial 53,[409, 4, 2],⟨areaIndex (0,3,5),true,(100793/250000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 14, 381],⟨areaIndex (0,5,7),true,(352929/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 401, 395],⟨areaIndex (1,2,3),true,(268503/500000)⟩⟩,
   .regular ⟨.polynomial 61,[396, 34, 15],⟨areaIndex (2,3,4),true,(10137/31250)⟩⟩, .regular ⟨.polynomial 65,[9, 13, 384],⟨areaIndex (2,5,7),true,(111751/250000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 34, 383],⟨areaIndex (4,5,9),true,(26063/62500)⟩⟩, .regular ⟨.polynomial 41,[386, 384, 20],⟨areaIndex (5,7,9),true,(366491/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(366491/1000000)⟩, ⟨areaIndex (4,5,9),true,(26063/62500)⟩, ⟨areaIndex (2,5,7),true,(111751/250000)⟩,
   ⟨areaIndex (2,3,4),true,(10137/31250)⟩, ⟨areaIndex (1,2,3),true,(268503/500000)⟩, ⟨areaIndex (0,5,7),true,(352929/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(100793/250000)⟩, ⟨areaIndex (3,5,9),true,(71003/100000)⟩, ⟨areaIndex (4,5,8),true,(29653/250000)⟩,
   ⟨areaIndex (3,5,8),true,(90679/500000)⟩, ⟨areaIndex (3,4,8),true,(6499/50000)⟩, ⟨areaIndex (0,5,8),true,(64407/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 66,[22, 396, 409, 2, 370],⟨areaIndex (2,5,9),true,(179801/1000000)⟩⟩, .regular ⟨.polynomial 62,[409, 401, 407, 4, 381],⟨areaIndex (3,4,7),true,(46691/500000)⟩⟩,
   .regular ⟨.polynomial 42,[402, 9, 401, 368, 337],⟨areaIndex (3,7,9),true,(18957/200000)⟩⟩, .regular ⟨.polynomial 43,[425, 404, 9, 25, 382],⟨areaIndex (0,2,5),true,(292423/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 11, 10, 3, 339],⟨areaIndex (0,5,9),true,(154421/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 390, 0, 392, 22],⟨areaIndex (0,5,8),true,(129833/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 13, 413, 5, 341],⟨areaIndex (1,5,9),true,(143923/250000)⟩⟩, .regular ⟨.polynomial 56,[414, 392, 0, 16, 344],⟨areaIndex (1,5,8),true,(227547/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[409, 393, 7, 17, 345],⟨areaIndex (2,5,8),true,(34029/250000)⟩⟩, .regular ⟨.polynomial 12,[375, 394, 16, 396, 26],⟨areaIndex (3,5,8),true,(181361/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[28, 395, 11, 397, 27],⟨areaIndex (4,5,8),true,(297/2500)⟩⟩, .regular ⟨.polynomial 57,[15, 5, 412, 46, 33, 427, 390],⟨areaIndex (0,2,8),true,(27837/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(27837/100000)⟩, ⟨areaIndex (4,5,8),true,(297/2500)⟩, ⟨areaIndex (3,5,8),true,(181361/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(34029/250000)⟩, ⟨areaIndex (1,5,8),true,(227547/1000000)⟩, ⟨areaIndex (1,5,9),true,(143923/250000)⟩,
   ⟨areaIndex (0,5,8),true,(129833/1000000)⟩, ⟨areaIndex (0,5,9),true,(154421/500000)⟩, ⟨areaIndex (0,2,5),true,(292423/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(18957/200000)⟩, ⟨areaIndex (3,4,7),true,(46691/500000)⟩, ⟨areaIndex (2,5,9),true,(179801/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 59,[413, 400, 11, 10, 411, 30, 349],⟨areaIndex (2,4,7),true,(1383/10000)⟩⟩, .regular ⟨.polynomial 63,[17, 2, 414, 418, 35, 23, 392],⟨areaIndex (2,4,8),true,(104833/500000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 419, 7, 24, 44, 3, 393],⟨areaIndex (4,8,9),true,(207243/1000000)⟩⟩, .regular ⟨.polynomial 20,[47, 400, 420, 10, 430, 8, 38],⟨areaIndex (0,1,8),true,(24643/125000)⟩⟩,
   .regular ⟨.polynomial 49,[436, 16, 22, 412, 12, 13, 351],⟨areaIndex (0,7,9),true,(64477/200000)⟩⟩, .regular ⟨.polynomial 22,[21, 17, 424, 413, 39, 14, 352],⟨areaIndex (1,7,9),true,(354599/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 433, 423],⟨areaIndex (0,1,4),true,(47893/125000)⟩⟩, .regular ⟨.polynomial 50,[13, 39, 406],⟨areaIndex (0,5,7),true,(88487/250000)⟩⟩,
   .regular ⟨.polynomial 26,[426, 2, 17],⟨areaIndex (1,3,9),true,(33899/62500)⟩⟩, .regular ⟨.polynomial 27,[426, 13, 10],⟨areaIndex (1,4,5),true,(439347/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[422, 9, 20],⟨areaIndex (2,3,4),true,(162341/500000)⟩⟩, .regular ⟨.polynomial 64,[9, 14, 12],⟨areaIndex (2,4,5),true,(232291/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(232291/500000)⟩, ⟨areaIndex (2,3,4),true,(162341/500000)⟩, ⟨areaIndex (1,4,5),true,(439347/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(33899/62500)⟩, ⟨areaIndex (0,5,7),true,(88487/250000)⟩, ⟨areaIndex (0,1,4),true,(47893/125000)⟩,
   ⟨areaIndex (1,7,9),true,(354599/1000000)⟩, ⟨areaIndex (0,7,9),true,(64477/200000)⟩, ⟨areaIndex (0,1,8),true,(24643/125000)⟩,
   ⟨areaIndex (4,8,9),true,(207243/1000000)⟩, ⟨areaIndex (2,4,8),true,(104833/500000)⟩, ⟨areaIndex (2,4,7),true,(1383/10000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 29,[15, 40, 411],⟨areaIndex (2,5,7),true,(111857/250000)⟩⟩, .regular ⟨.polynomial 51,[23, 22, 413],⟨areaIndex (3,4,9),true,(281167/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 11, 411],⟨areaIndex (4,5,9),true,(419043/1000000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (4,5,9),false,(597109/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[32],⟨areaIndex (1,2,5),true,(268503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[413, 434, 444, 13, 12, 11, 417],⟨areaIndex (7,8,9),true,(181193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[410, 430, 436, 43, 14, 18, 446],⟨areaIndex (0,7,8),true,(65927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[411, 431, 437, 44, 439, 8],⟨areaIndex (3,4,7),true,(46711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[412, 432, 438, 45, 10, 8, 427],⟨areaIndex (4,5,7),true,(3787/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[413, 433, 439, 46, 26, 32, 370],⟨areaIndex (5,7,9),false,(473107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[411, 23, 26, 439, 47, 21, 9],⟨areaIndex (2,7,8),true,(43979/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[412, 24, 27, 440, 441, 3, 401],⟨areaIndex (3,7,8),true,(110197/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(110197/1000000)⟩, ⟨areaIndex (2,7,8),true,(43979/200000)⟩, ⟨areaIndex (5,7,9),false,(473107/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3787/20000)⟩, ⟨areaIndex (3,4,7),true,(46711/500000)⟩, ⟨areaIndex (0,7,8),true,(65927/500000)⟩,
   ⟨areaIndex (7,8,9),true,(181193/1000000)⟩, ⟨areaIndex (1,2,5),true,(268503/500000)⟩, ⟨areaIndex (4,5,9),false,(597109/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(419043/1000000)⟩, ⟨areaIndex (3,4,9),true,(281167/1000000)⟩, ⟨areaIndex (2,5,7),true,(111857/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[413, 25, 28, 441, 15, 10, 43],⟨areaIndex (3,8,9),true,(388287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[374, 37, 34, 403, 41, 8, 446],⟨areaIndex (1,2,7),true,(353811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[375, 423, 1, 28, 439, 37],⟨areaIndex (2,5,8),true,(136117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[5, 9, 424, 426, 19, 34],⟨areaIndex (0,5,8),true,(65143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[6, 10, 425, 427, 406, 47],⟨areaIndex (3,5,8),true,(36343/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[7, 11, 426, 428, 8, 14],⟨areaIndex (4,5,8),true,(119593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 429],⟨areaIndex (3,5,9),true,(710047/1000000)⟩⟩, .regular ⟨.polynomial 53,[459, 3, 2],⟨areaIndex (0,3,5),true,(405001/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 13, 431],⟨areaIndex (0,5,7),true,(17757/50000)⟩⟩, .regular ⟨.polynomial 0,[7, 451, 445],⟨areaIndex (1,2,3),true,(539811/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[446, 33, 14],⟨areaIndex (2,3,4),true,(162361/500000)⟩⟩, .regular ⟨.polynomial 65,[8, 12, 434],⟨areaIndex (2,5,7),true,(112253/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(112253/250000)⟩, ⟨areaIndex (2,3,4),true,(162361/500000)⟩, ⟨areaIndex (1,2,3),true,(539811/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(17757/50000)⟩, ⟨areaIndex (0,3,5),true,(405001/1000000)⟩, ⟨areaIndex (3,5,9),true,(710047/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(119593/1000000)⟩, ⟨areaIndex (3,5,8),true,(36343/200000)⟩, ⟨areaIndex (0,5,8),true,(65143/500000)⟩,
   ⟨areaIndex (2,5,8),true,(136117/1000000)⟩, ⟨areaIndex (1,2,7),true,(353811/1000000)⟩, ⟨areaIndex (3,8,9),true,(388287/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[6, 33, 433],⟨areaIndex (4,5,9),true,(104959/250000)⟩⟩, .regular ⟨.polynomial 41,[436, 434, 19],⟨areaIndex (5,7,9),true,(367193/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[21, 446, 459, 2, 420],⟨areaIndex (2,5,9),true,(180879/1000000)⟩⟩, .regular ⟨.polynomial 62,[459, 451, 457, 4, 431],⟨areaIndex (3,4,7),true,(93427/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[452, 9, 451, 418, 387],⟨areaIndex (3,7,9),true,(94787/1000000)⟩⟩, .regular ⟨.polynomial 43,[475, 454, 9, 24, 432],⟨areaIndex (0,2,5),true,(147497/500000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 11, 10, 3, 389],⟨areaIndex (0,5,9),true,(38963/125000)⟩⟩, .regular ⟨.polynomial 44,[10, 440, 0, 442, 21],⟨areaIndex (0,5,8),true,(131083/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 13, 463, 5, 391],⟨areaIndex (1,5,9),true,(579681/1000000)⟩⟩, .regular ⟨.polynomial 56,[464, 442, 0, 16, 394],⟨areaIndex (1,5,8),true,(228731/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[459, 443, 7, 17, 395],⟨areaIndex (2,5,8),true,(2132/15625)⟩⟩, .regular ⟨.polynomial 13,[26, 444, 10, 446, 25],⟨areaIndex (4,5,8),true,(119749/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(119749/1000000)⟩, ⟨areaIndex (2,5,8),true,(2132/15625)⟩, ⟨areaIndex (1,5,8),true,(228731/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(579681/1000000)⟩, ⟨areaIndex (0,5,8),true,(131083/1000000)⟩, ⟨areaIndex (0,5,9),true,(38963/125000)⟩,
   ⟨areaIndex (0,2,5),true,(147497/500000)⟩, ⟨areaIndex (3,7,9),true,(94787/1000000)⟩, ⟨areaIndex (3,4,7),true,(93427/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(180879/1000000)⟩, ⟨areaIndex (5,7,9),true,(367193/1000000)⟩, ⟨areaIndex (4,5,9),true,(104959/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[14, 4, 461, 44, 31, 476, 439],⟨areaIndex (0,2,8),true,(281239/1000000)⟩⟩, .regular ⟨.polynomial 59,[462, 449, 10, 9, 460, 28, 398],⟨areaIndex (2,4,7),true,(17317/125000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 447, 467, 7, 477, 5, 34],⟨areaIndex (0,1,8),true,(49627/250000)⟩⟩, .regular ⟨.polynomial 49,[483, 13, 19, 459, 9, 10, 398],⟨areaIndex (0,7,9),true,(161661/500000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 14, 471, 460, 35, 11, 399],⟨areaIndex (1,7,9),true,(89139/250000)⟩⟩, .regular ⟨.polynomial 23,[2, 480, 470],⟨areaIndex (0,1,4),true,(96127/250000)⟩⟩,
   .regular ⟨.polynomial 28,[466, 4, 14],⟨areaIndex (2,3,4),true,(324963/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 32, 454],⟨areaIndex (2,5,7),true,(449343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[452, 473, 483, 5, 4, 3, 456],⟨areaIndex (7,8,9),true,(181713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[449, 469, 475, 31, 6, 8, 485],⟨areaIndex (0,7,8),true,(66211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[450, 470, 476, 32, 478, 3],⟨areaIndex (3,4,7),true,(93459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[448, 11, 13, 476, 33, 9, 3],⟨areaIndex (2,7,8),true,(13821/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13821/62500)⟩, ⟨areaIndex (3,4,7),true,(93459/1000000)⟩, ⟨areaIndex (0,7,8),true,(66211/500000)⟩,
   ⟨areaIndex (7,8,9),true,(181713/1000000)⟩, ⟨areaIndex (2,5,7),true,(449343/1000000)⟩, ⟨areaIndex (2,3,4),true,(324963/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(96127/250000)⟩, ⟨areaIndex (1,7,9),true,(89139/250000)⟩, ⟨areaIndex (0,7,9),true,(161661/500000)⟩,
   ⟨areaIndex (0,1,8),true,(49627/250000)⟩, ⟨areaIndex (2,4,7),true,(17317/125000)⟩, ⟨areaIndex (0,2,8),true,(281239/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[449, 12, 14, 477, 478, 1, 438],⟨areaIndex (3,7,8),true,(11021/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(11021/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(96127/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(66211/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(13821/62500)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(11021/100000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(181713/1000000)⟩]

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
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmmStage2
