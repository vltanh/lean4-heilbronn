module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((123711/1000000),(397529/1000000)), ((849/8000),(201211/500000)), ((582843/1000000),(428921/500000)), ((606353/1000000),(907/1000)), ((1165687/2000000),(143121/200000)), ((363091/500000),(1)), ((34307/250000),(15219/25000)), ((28377/200000),(583243/1000000)), ((675843/1000000),(842773/1000000)), ((256031/1000000),(558057/1000000)), ((6141/25000),(750337/2000000)), ((670331/1000000),(870041/1000000)), ((54439/62500),(1)), ((123711/1000000),(53101/100000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,9) false, Bracket.fact (5,6,8) true, Bracket.fact (2,6,8) false,
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(567208823669/1000000000000)⟩, ⟨areaIndex (3,7,9),false,(253908612373/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(99410471/125000000)⟩,
   ⟨areaIndex (2,8,9),false,(542001858467/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(72665246143/100000000000)⟩, ⟨areaIndex (2,4,9),false,(834313876289/2000000000000)⟩,
   ⟨areaIndex (2,3,9),false,(326754489373/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(945795601/1000000000)⟩, ⟨areaIndex (2,3,4),false,(834313393647/2000000000000)⟩,
   ⟨areaIndex (1,8,9),false,(76044835871/100000000000)⟩, ⟨areaIndex (1,5,9),false,(760182749/800000000)⟩, ⟨areaIndex (1,4,9),false,(1669799355293/2000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(5601299639/8000000000)⟩, ⟨areaIndex (1,3,5),false,(7921043/8000000)⟩, ⟨areaIndex (1,2,3),false,(681807319/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(876289/1000000)⟩, ⟨areaIndex (0,5,8),false,(657512059393/2000000000000)⟩, ⟨areaIndex (0,4,9),false,(876289/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(125415357969/200000000000)⟩, ⟨areaIndex (0,3,5),false,(876289/1000000)⟩, ⟨areaIndex (0,3,4),false,(594984247473/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(375858754169/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(207733269091/2000000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(25692038403/200000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(415349670331/2000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(582843363091/1000000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(1165686123711/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(202507755603/500000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(330200644707/2000000000000)⟩, ⟨areaIndex (0,1,3),true,(699725529/4000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (567208823669/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (253908612373/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (99410471/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (542001858467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (72665246143/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (834313876289/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (326754489373/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945795601/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (834313393647/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (76044835871/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (760182749/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (1669799355293/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (5601299639/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (7921043/8000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (681807319/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (876289/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (657512059393/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (876289/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (125415357969/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (876289/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (594984247473/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (375858754169/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,7,8) false true
      [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10])] (207733269091/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (25692038403/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (415349670331/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (582843363091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1165686123711/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (202507755603/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (330200644707/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (699725529/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (4,5,7) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 1 2 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 2 4 5 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 0 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 3 7 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 3 4 6

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 0 3 6 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 8 9 0 1 3 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 2 3 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,6)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,6,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,6,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (4,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((1),[(3,4,9),(3,7,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[(3,4,9),(3,7,9)]), ((-20164/15625),[(3,4,9)]), ((20164/15625),[(3,4,7)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 7) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 7) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,5) 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,6) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,5,6) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (4,5,6) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨0,4,6,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,2,4,6,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 6 3 5 7 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 4 3 5 7 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 5 3 4 6 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 9 0 1 3 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 9 0 3 6 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 9 2 3 4 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,3,4,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,5,6,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,5,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,4,5,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (3,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (4,5,6,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,6,8)]), ((-1),[(5,6,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .fan (0,3,8) 6

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,7,8) 6

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (2,3,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 5 8 2 3 4 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 9 0 3 4 6

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,5,8,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (2,4,7,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (2,3,7,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (0,2,8) 6

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 0 6 1 2 3 5

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 6 2 3 5 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 3 5 0 2 4 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (0,3,6,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (0,4,8,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (0,6,7,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (0,3,5) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (0,3,8,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (3,7,8,9)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (4,5,7,9)

def clause94 : Clause := [(relation94.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 58, 35],⟨areaIndex (0,3,4),true,(15723/50000)⟩⟩, .regular ⟨.polynomial 1,[16, 54, 25],⟨areaIndex (0,5,7),false,(690289/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 44, 42],⟨areaIndex (3,4,7),false,(231157/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 40, 27],⟨areaIndex (2,5,7),false,(540653/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 31, 29],⟨areaIndex (4,5,7),true,(144933/500000)⟩⟩, .regular ⟨.polynomial 5,[69, 45, 68, 47, 13],⟨areaIndex (0,2,7),true,(220231/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 47, 56, 51, 13],⟨areaIndex (1,2,4),true,(127117/500000)⟩⟩, .regular ⟨.polynomial 7,[58, 47, 0, 49, 15],⟨areaIndex (1,2,7),true,(59439/500000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 46, 51, 49, 15],⟨areaIndex (2,4,6),true,(99683/500000)⟩⟩, .regular ⟨.polynomial 9,[53, 49, 51, 50, 17],⟨areaIndex (2,5,7),true,(17791/62500)⟩⟩,
   .regular ⟨.polynomial 10,[53, 50, 52, 1, 18],⟨areaIndex (2,6,7),true,(21329/200000)⟩⟩, .regular ⟨.polynomial 11,[73, 35, 66, 1, 15],⟨areaIndex (0,5,7),true,(76893/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(76893/250000)⟩, ⟨areaIndex (2,6,7),true,(21329/200000)⟩, ⟨areaIndex (2,5,7),true,(17791/62500)⟩,
   ⟨areaIndex (2,4,6),true,(99683/500000)⟩, ⟨areaIndex (1,2,7),true,(59439/500000)⟩, ⟨areaIndex (1,2,4),true,(127117/500000)⟩,
   ⟨areaIndex (0,2,7),true,(220231/1000000)⟩, ⟨areaIndex (4,5,7),true,(144933/500000)⟩, ⟨areaIndex (2,5,7),false,(540653/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(231157/1000000)⟩, ⟨areaIndex (0,5,7),false,(690289/1000000)⟩, ⟨areaIndex (0,3,4),true,(15723/50000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 37, 0, 45, 28],⟨areaIndex (3,5,7),true,(283329/1000000)⟩⟩, .regular ⟨.polynomial 13,[74, 36, 68, 46, 15],⟨areaIndex (0,5,8),true,(162311/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 39, 4, 43, 14],⟨areaIndex (2,5,8),true,(28447/200000)⟩⟩, .regular ⟨.polynomial 15,[57, 10, 55, 2, 11],⟨areaIndex (3,4,7),true,(98597/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 39, 68, 49, 32],⟨areaIndex (3,8,9),true,(137623/500000)⟩⟩, .regular ⟨.polynomial 17,[74, 40, 69, 46, 33],⟨areaIndex (4,8,9),true,(22263/100000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 87, 58, 86, 60, 85, 26],⟨areaIndex (0,1,7),true,(48893/500000)⟩⟩, .regular ⟨.polynomial 19,[60, 79, 49, 83, 57, 18, 38],⟨areaIndex (2,4,6),true,(112091/500000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 83, 73, 61, 75, 60, 25],⟨areaIndex (0,5,7),true,(207297/500000)⟩⟩, .regular ⟨.polynomial 21,[43, 84, 73, 61, 74, 60, 26],⟨areaIndex (0,7,8),true,(165477/500000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 67, 5, 62, 53, 61, 27],⟨areaIndex (3,7,8),true,(8493/50000)⟩⟩, .regular ⟨.polynomial 23,[22, 61, 81, 67, 83, 64, 44],⟨areaIndex (3,4,6),true,(19687/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(19687/100000)⟩, ⟨areaIndex (3,7,8),true,(8493/50000)⟩, ⟨areaIndex (0,7,8),true,(165477/500000)⟩,
   ⟨areaIndex (0,5,7),true,(207297/500000)⟩, ⟨areaIndex (2,4,6),true,(112091/500000)⟩, ⟨areaIndex (0,1,7),true,(48893/500000)⟩,
   ⟨areaIndex (4,8,9),true,(22263/100000)⟩, ⟨areaIndex (3,8,9),true,(137623/500000)⟩, ⟨areaIndex (3,4,7),true,(98597/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(28447/200000)⟩, ⟨areaIndex (0,5,8),true,(162311/1000000)⟩, ⟨areaIndex (3,5,7),true,(283329/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[84, 9, 78, 68, 83, 62, 45],⟨areaIndex (3,6,8),true,(137973/1000000)⟩⟩, .regular ⟨.polynomial 25,[93, 47, 73, 77, 6, 8, 34],⟨areaIndex (0,3,7),true,(7083/50000)⟩⟩,
   .regular ⟨.polynomial 26,[71, 48, 66, 9, 68, 8, 29],⟨areaIndex (3,4,7),true,(133301/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 1, 69],⟨areaIndex (0,2,3),true,(454891/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[88, 86, 4],⟨areaIndex (0,3,4),true,(38287/100000)⟩⟩, .regular ⟨.polynomial 29,[48, 15, 62],⟨areaIndex (0,3,8),false,(310489/500000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 82, 13],⟨areaIndex (0,3,9),true,(87067/250000)⟩⟩, .regular ⟨.polynomial 31,[88, 17, 60],⟨areaIndex (0,4,5),true,(348311/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 80, 74],⟨areaIndex (1,2,3),true,(152439/500000)⟩⟩, .regular ⟨.polynomial 33,[75, 73, 6],⟨areaIndex (2,3,4),true,(319301/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[76, 23, 66],⟨areaIndex (2,3,6),true,(58529/200000)⟩⟩, .regular ⟨.polynomial 35,[25, 72, 59],⟨areaIndex (2,5,9),true,(7354/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7354/15625)⟩, ⟨areaIndex (2,3,6),true,(58529/200000)⟩, ⟨areaIndex (2,3,4),true,(319301/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(152439/500000)⟩, ⟨areaIndex (0,4,5),true,(348311/1000000)⟩, ⟨areaIndex (0,3,9),true,(87067/250000)⟩,
   ⟨areaIndex (0,3,8),false,(310489/500000)⟩, ⟨areaIndex (0,3,4),true,(38287/100000)⟩, ⟨areaIndex (0,2,3),true,(454891/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(133301/1000000)⟩, ⟨areaIndex (0,3,7),true,(7083/50000)⟩, ⟨areaIndex (3,6,8),true,(137973/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[69, 11, 62],⟨areaIndex (3,5,6),true,(323973/1000000)⟩⟩, .regular ⟨.polynomial 37,[70, 14, 62],⟨areaIndex (3,5,7),true,(17793/50000)⟩⟩,
   .regular ⟨.polynomial 38,[71, 21, 61],⟨areaIndex (3,5,9),true,(230623/500000)⟩⟩, .regular ⟨.polynomial 39,[68, 21, 62],⟨areaIndex (4,5,9),true,(40863/100000)⟩⟩,
   .support 40 ⟨areaIndex (3,4,9), areaIndex (3,7,9), areaIndex (3,4,7), (1023/1000)⟩ [37, 41] ⟨areaIndex (3,4,9),false,(19217/62500)⟩, .regular ⟨.polynomial 41,[8],⟨areaIndex (1,2,5),true,(152439/500000)⟩⟩,
   .regular ⟨.polynomial 42,[78],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 43,[9],⟨areaIndex (2,4,5),false,(680699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[64, 20, 102, 104, 16, 107],⟨areaIndex (0,2,6),true,(40551/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[65, 21, 103, 105, 106, 13],⟨areaIndex (0,5,6),true,(4073/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[65, 9, 0, 106, 115, 13, 4],⟨areaIndex (1,2,6),true,(77439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[65, 76, 33, 104, 41, 87, 37],⟨areaIndex (2,7,8),true,(140293/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(140293/1000000)⟩, ⟨areaIndex (1,2,6),true,(77439/500000)⟩, ⟨areaIndex (0,5,6),true,(4073/25000)⟩,
   ⟨areaIndex (0,2,6),true,(40551/250000)⟩, ⟨areaIndex (2,4,5),false,(680699/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(152439/500000)⟩, ⟨areaIndex (3,4,9),false,(19217/62500)⟩, ⟨areaIndex (4,5,9),true,(40863/100000)⟩,
   ⟨areaIndex (3,5,9),true,(230623/500000)⟩, ⟨areaIndex (3,5,7),true,(17793/50000)⟩, ⟨areaIndex (3,5,6),true,(323973/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[63, 72, 101, 27, 104, 8],⟨areaIndex (4,7,9),true,(117021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[63, 91, 97, 41, 114, 4, 109],⟨areaIndex (0,6,7),true,(102439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[58, 23, 90, 92, 119, 118, 117],⟨areaIndex (0,1,7),true,(127339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[59, 24, 91, 93, 23, 114],⟨areaIndex (0,2,7),true,(4627/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[60, 25, 92, 94, 17, 32],⟨areaIndex (2,6,7),true,(5761/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[61, 26, 93, 95, 10, 89],⟨areaIndex (3,5,7),false,(240929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,9, false⟩,[62, 27, 94, 96, 60, 13],⟨areaIndex (3,7,9),false,(24961/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[63, 28, 95, 97, 93, 18, 85],⟨areaIndex (5,6,7),true,(185959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[13, 18, 46, 98, 23, 14],⟨areaIndex (1,2,7),true,(3967/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[14, 19, 47, 99, 23, 93],⟨areaIndex (3,4,7),true,(134813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[4, 83, 35, 91, 77, 32],⟨areaIndex (0,3,8),false,(63837/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[5, 84, 36, 92, 24, 97, 6],⟨areaIndex (2,6,8),true,(6791/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(6791/50000)⟩, ⟨areaIndex (0,3,8),false,(63837/125000)⟩, ⟨areaIndex (3,4,7),true,(134813/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3967/31250)⟩, ⟨areaIndex (5,6,7),true,(185959/1000000)⟩, ⟨areaIndex (3,7,9),false,(24961/100000)⟩,
   ⟨areaIndex (3,5,7),false,(240929/500000)⟩, ⟨areaIndex (2,6,7),true,(5761/50000)⟩, ⟨areaIndex (0,2,7),true,(4627/20000)⟩,
   ⟨areaIndex (0,1,7),true,(127339/1000000)⟩, ⟨areaIndex (0,6,7),true,(102439/1000000)⟩, ⟨areaIndex (4,7,9),true,(117021/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,7, false⟩,[6, 85, 37, 93, 6],⟨areaIndex (3,7,8),false,(147929/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[7, 86, 38, 94, 24, 5],⟨areaIndex (5,6,8),true,(49209/500000)⟩⟩,
   .support 44 ⟨areaIndex (3,4,9), areaIndex (3,7,9), areaIndex (3,4,7), (20164/15625)⟩ [59, 7] ⟨areaIndex (3,4,9),false,(28659/100000)⟩, .regular ⟨.polynomial 45,[15, 88],⟨areaIndex (2,3,5),true,(740143/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 38, 106],⟨areaIndex (0,2,3),true,(46601/100000)⟩⟩, .regular ⟨.polynomial 47,[8, 113, 107],⟨areaIndex (1,2,3),true,(19559/62500)⟩⟩,
   .regular ⟨.polynomial 48,[19, 113, 104],⟨areaIndex (1,2,5),true,(170439/500000)⟩⟩, .regular ⟨.polynomial 2,[109, 107, 9],⟨areaIndex (2,3,4),true,(320813/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[110, 15, 100],⟨areaIndex (2,3,6),true,(15061/50000)⟩⟩, .regular ⟨.polynomial 50,[109, 106, 20],⟨areaIndex (2,4,9),true,(303021/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[103, 45, 8],⟨areaIndex (3,5,6),true,(329391/1000000)⟩⟩, .regular ⟨.polynomial 52,[100, 99, 9],⟨areaIndex (4,5,6),true,(142209/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(142209/500000)⟩, ⟨areaIndex (3,5,6),true,(329391/1000000)⟩, ⟨areaIndex (2,4,9),true,(303021/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(15061/50000)⟩, ⟨areaIndex (2,3,4),true,(320813/1000000)⟩, ⟨areaIndex (1,2,5),true,(170439/500000)⟩,
   ⟨areaIndex (1,2,3),true,(19559/62500)⟩, ⟨areaIndex (0,2,3),true,(46601/100000)⟩, ⟨areaIndex (2,3,5),true,(740143/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(28659/100000)⟩, ⟨areaIndex (5,6,8),true,(49209/500000)⟩, ⟨areaIndex (3,7,8),false,(147929/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 53,[7, 130, 135, 132, 92],⟨areaIndex (0,2,6),true,(81971/500000)⟩⟩, .regular ⟨.polynomial 54,[44, 125, 42, 130, 90],⟨areaIndex (0,3,8),true,(68037/200000)⟩⟩,
   .regular ⟨.polynomial 55,[134, 126, 43, 128, 15],⟨areaIndex (0,6,9),true,(189801/1000000)⟩⟩, .regular ⟨.polynomial 56,[133, 127, 132, 0, 92],⟨areaIndex (0,6,8),true,(93797/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 116, 139, 118, 84],⟨areaIndex (0,2,7),true,(233829/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 118, 10, 9, 34],⟨areaIndex (1,2,4),true,(32167/100000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 118, 0, 120, 86],⟨areaIndex (1,2,7),true,(141479/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 117, 10, 120, 36],⟨areaIndex (2,4,6),true,(11323/50000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 120, 122, 121, 88],⟨areaIndex (2,5,7),true,(294943/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 121, 123, 1, 89],⟨areaIndex (2,6,7),true,(117639/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 107, 1, 115, 28],⟨areaIndex (2,5,8),true,(99887/500000)⟩⟩, .regular ⟨.polynomial 58,[121, 43, 47, 11, 39],⟨areaIndex (5,6,9),true,(63121/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(63121/250000)⟩, ⟨areaIndex (2,5,8),true,(99887/500000)⟩, ⟨areaIndex (2,6,7),true,(117639/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(294943/1000000)⟩, ⟨areaIndex (2,4,6),true,(11323/50000)⟩, ⟨areaIndex (1,2,7),true,(141479/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(32167/100000)⟩, ⟨areaIndex (0,2,7),true,(233829/1000000)⟩, ⟨areaIndex (0,6,8),true,(93797/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(189801/1000000)⟩, ⟨areaIndex (0,3,8),true,(68037/200000)⟩, ⟨areaIndex (0,2,6),true,(81971/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 59,[13, 109, 117, 28, 30],⟨areaIndex (5,6,8),true,(12433/125000)⟩⟩, .regular ⟨.polynomial 60,[11, 110, 63, 118, 101],⟨areaIndex (3,7,8),true,(94927/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 109, 138, 119, 102],⟨areaIndex (3,8,9),true,(146277/500000)⟩⟩, .regular ⟨.polynomial 19,[128, 147, 15, 22, 125, 58, 106],⟨areaIndex (2,4,6),true,(253743/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 12, 113, 148, 121, 38, 27],⟨areaIndex (0,5,6),true,(174253/1000000)⟩⟩, .regular ⟨.polynomial 62,[35, 94, 113, 21, 50, 129, 130],⟨areaIndex (3,7,9),false,(55023/250000)⟩⟩,
   .regular ⟨.polynomial 23,[61, 128, 148, 26, 150, 131, 111],⟨areaIndex (3,4,6),true,(105521/500000)⟩⟩, .regular ⟨.polynomial 63,[0, 8, 119, 27, 125, 129, 47],⟨areaIndex (3,6,8),true,(43941/250000)⟩⟩,
   .regular ⟨.polynomial 64,[160, 116, 140, 147, 41, 53, 102],⟨areaIndex (0,3,7),true,(73427/500000)⟩⟩, .regular ⟨.polynomial 65,[153, 117, 43, 54, 0, 9, 108],⟨areaIndex (3,6,7),true,(53051/500000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 118, 134, 55, 136, 54, 98],⟨areaIndex (3,4,7),true,(152389/1000000)⟩⟩, .regular ⟨.polynomial 25,[163, 117, 143, 147, 44, 8, 104],⟨areaIndex (0,3,7),true,(31051/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(31051/200000)⟩, ⟨areaIndex (3,4,7),true,(152389/1000000)⟩, ⟨areaIndex (3,6,7),true,(53051/500000)⟩,
   ⟨areaIndex (0,3,7),true,(73427/500000)⟩, ⟨areaIndex (3,6,8),true,(43941/250000)⟩, ⟨areaIndex (3,4,6),true,(105521/500000)⟩,
   ⟨areaIndex (3,7,9),false,(55023/250000)⟩, ⟨areaIndex (0,5,6),true,(174253/1000000)⟩, ⟨areaIndex (2,4,6),true,(253743/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(146277/500000)⟩, ⟨areaIndex (3,7,8),true,(94927/500000)⟩, ⟨areaIndex (5,6,8),true,(12433/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[19, 0, 138],⟨areaIndex (0,2,3),true,(120521/250000)⟩⟩, .regular ⟨.polynomial 28,[157, 155, 6],⟨areaIndex (0,3,4),true,(198521/500000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 115, 35],⟨areaIndex (0,3,9),false,(765837/1000000)⟩⟩, .regular ⟨.polynomial 30,[40, 151, 12],⟨areaIndex (0,3,9),true,(237929/500000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 50, 44],⟨areaIndex (0,5,7),true,(462651/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 149, 143],⟨areaIndex (1,2,3),true,(327479/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[144, 142, 7],⟨areaIndex (2,3,4),true,(338389/1000000)⟩⟩, .regular ⟨.polynomial 69,[145, 22, 65],⟨areaIndex (2,3,5),true,(743803/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[146, 22, 10],⟨areaIndex (2,3,6),true,(316741/1000000)⟩⟩, .regular ⟨.polynomial 70,[61, 110, 65],⟨areaIndex (2,5,9),false,(344613/500000)⟩⟩,
   .regular ⟨.polynomial 36,[139, 14, 21],⟨areaIndex (3,5,6),true,(92057/250000)⟩⟩, .regular ⟨.polynomial 37,[140, 21, 132],⟨areaIndex (3,5,7),true,(187927/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(187927/500000)⟩, ⟨areaIndex (3,5,6),true,(92057/250000)⟩, ⟨areaIndex (2,5,9),false,(344613/500000)⟩,
   ⟨areaIndex (2,3,6),true,(316741/1000000)⟩, ⟨areaIndex (2,3,5),true,(743803/1000000)⟩, ⟨areaIndex (2,3,4),true,(338389/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(327479/1000000)⟩, ⟨areaIndex (0,5,7),true,(462651/1000000)⟩, ⟨areaIndex (0,3,9),true,(237929/500000)⟩,
   ⟨areaIndex (0,3,9),false,(765837/1000000)⟩, ⟨areaIndex (0,3,4),true,(198521/500000)⟩, ⟨areaIndex (0,2,3),true,(120521/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 71,[54, 18, 132],⟨areaIndex (3,5,9),false,(12179/20000)⟩⟩, .regular ⟨.polynomial 38,[142, 22, 132],⟨areaIndex (3,5,9),true,(239277/500000)⟩⟩,
   .regular ⟨.polynomial 72,[139, 138, 25],⟨areaIndex (4,5,6),true,(35683/125000)⟩⟩, .regular ⟨.polynomial 43,[8],⟨areaIndex (2,4,5),false,(661611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[133, 150, 23, 39, 168, 42, 72],⟨areaIndex (4,6,9),true,(374423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[132, 6, 24, 173, 182, 11, 46],⟨areaIndex (1,2,6),true,(82967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[55, 22, 38, 174, 14, 166],⟨areaIndex (0,6,9),true,(106889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[132, 2, 0, 173, 172, 167],⟨areaIndex (0,6,8),true,(96341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[114, 60, 66, 27, 168, 139, 138],⟨areaIndex (6,8,9),true,(50981/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[132, 141, 170, 16, 17, 7],⟨areaIndex (3,7,9),true,(101291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[130, 0, 164, 166, 183, 178, 3],⟨areaIndex (0,6,7),true,(54521/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[127, 24, 159, 161, 22, 182],⟨areaIndex (0,2,7),true,(59353/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(59353/250000)⟩, ⟨areaIndex (0,6,7),true,(54521/500000)⟩, ⟨areaIndex (3,7,9),true,(101291/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(50981/200000)⟩, ⟨areaIndex (0,6,8),true,(96341/1000000)⟩, ⟨areaIndex (0,6,9),true,(106889/500000)⟩,
   ⟨areaIndex (1,2,6),true,(82967/500000)⟩, ⟨areaIndex (4,6,9),true,(374423/1000000)⟩, ⟨areaIndex (2,4,5),false,(661611/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(35683/125000)⟩, ⟨areaIndex (3,5,9),true,(239277/500000)⟩, ⟨areaIndex (3,5,9),false,(12179/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[128, 25, 160, 162, 18, 42],⟨areaIndex (1,2,7),true,(144719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[129, 26, 161, 163, 17, 162],⟨areaIndex (2,5,7),true,(295759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[130, 27, 162, 164, 17, 34],⟨areaIndex (2,6,7),true,(63591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[131, 28, 163, 165, 161, 16, 12],⟨areaIndex (5,6,7),true,(98633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[129, 75, 161, 164, 64, 152, 7],⟨areaIndex (6,7,8),true,(70553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[71, 150, 39, 158, 144, 29],⟨areaIndex (0,3,8),false,(63509/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[72, 151, 40, 159, 21, 164, 3],⟨areaIndex (2,6,8),true,(142779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[73, 152, 41, 160, 18, 37],⟨areaIndex (3,8,9),false,(416371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[74, 153, 42, 161, 21, 4],⟨areaIndex (5,6,8),true,(109141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[20, 152, 42, 162, 30, 144],⟨areaIndex (0,8,9),false,(725593/1000000)⟩⟩,
   .support 44 ⟨areaIndex (3,4,9), areaIndex (3,7,9), areaIndex (3,4,7), (20164/15625)⟩ [127, 40] ⟨areaIndex (3,4,9),false,(278687/1000000)⟩, .regular ⟨.polynomial 73,[15, 2],⟨areaIndex (0,3,5),true,(178083/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(178083/250000)⟩, ⟨areaIndex (3,4,9),false,(278687/1000000)⟩, ⟨areaIndex (0,8,9),false,(725593/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(109141/1000000)⟩, ⟨areaIndex (3,8,9),false,(416371/1000000)⟩, ⟨areaIndex (2,6,8),true,(142779/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(63509/125000)⟩, ⟨areaIndex (6,7,8),true,(70553/500000)⟩, ⟨areaIndex (5,6,7),true,(98633/500000)⟩,
   ⟨areaIndex (2,6,7),true,(63591/500000)⟩, ⟨areaIndex (2,5,7),true,(295759/1000000)⟩, ⟨areaIndex (1,2,7),true,(144719/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[12, 36, 174],⟨areaIndex (0,2,3),true,(485667/1000000)⟩⟩, .regular ⟨.polynomial 74,[193, 17, 41],⟨areaIndex (0,3,8),true,(73021/200000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 18, 9],⟨areaIndex (0,7,8),true,(346489/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 183, 177],⟨areaIndex (1,2,3),true,(330719/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 183, 174],⟨areaIndex (1,2,5),true,(175967/500000)⟩⟩, .regular ⟨.polynomial 76,[179, 15, 29],⟨areaIndex (2,3,5),true,(764613/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[180, 15, 44],⟨areaIndex (2,3,6),true,(81571/250000)⟩⟩, .regular ⟨.polynomial 3,[17, 176, 163],⟨areaIndex (2,5,9),true,(481759/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[173, 48, 11],⟨areaIndex (3,5,6),true,(75581/200000)⟩⟩, .regular ⟨.polynomial 52,[170, 169, 12],⟨areaIndex (4,5,6),true,(295141/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 200, 205, 202, 162],⟨areaIndex (0,2,6),true,(33403/200000)⟩⟩, .regular ⟨.polynomial 54,[17, 160, 43, 200, 195],⟨areaIndex (0,3,4),false,(577757/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(577757/1000000)⟩, ⟨areaIndex (0,2,6),true,(33403/200000)⟩, ⟨areaIndex (4,5,6),true,(295141/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(75581/200000)⟩, ⟨areaIndex (2,5,9),true,(481759/1000000)⟩, ⟨areaIndex (2,3,6),true,(81571/250000)⟩,
   ⟨areaIndex (2,3,5),true,(764613/1000000)⟩, ⟨areaIndex (1,2,5),true,(175967/500000)⟩, ⟨areaIndex (1,2,3),true,(330719/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(346489/1000000)⟩, ⟨areaIndex (0,3,8),true,(73021/200000)⟩, ⟨areaIndex (0,2,3),true,(485667/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[204, 196, 44, 28, 18],⟨areaIndex (0,6,9),true,(43453/200000)⟩⟩, .regular ⟨.polynomial 56,[203, 197, 202, 0, 162],⟨areaIndex (0,6,8),true,(96711/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 186, 209, 188, 154],⟨areaIndex (0,2,7),true,(238211/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 188, 10, 44, 104],⟨areaIndex (1,2,4),true,(343823/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 188, 0, 190, 156],⟨areaIndex (1,2,7),true,(7519/50000)⟩⟩, .regular ⟨.polynomial 9,[11, 189, 191, 190, 157],⟨areaIndex (2,5,7),true,(150199/500000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 190, 192, 62, 158],⟨areaIndex (2,6,7),true,(129309/1000000)⟩⟩, .regular ⟨.polynomial 13,[167, 42, 206, 184, 19],⟨areaIndex (5,8,9),false,(190437/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 177, 2, 185, 98],⟨areaIndex (2,5,8),true,(4111/20000)⟩⟩, .regular ⟨.polynomial 58,[191, 113, 13, 11, 41],⟨areaIndex (5,6,9),true,(272349/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 179, 187, 30, 100],⟨areaIndex (5,6,8),true,(111009/1000000)⟩⟩, .regular ⟨.polynomial 60,[21, 180, 20, 188, 171],⟨areaIndex (3,7,8),true,(100649/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(100649/500000)⟩, ⟨areaIndex (5,6,8),true,(111009/1000000)⟩, ⟨areaIndex (5,6,9),true,(272349/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4111/20000)⟩, ⟨areaIndex (5,8,9),false,(190437/1000000)⟩, ⟨areaIndex (2,6,7),true,(129309/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(150199/500000)⟩, ⟨areaIndex (1,2,7),true,(7519/50000)⟩, ⟨areaIndex (1,2,4),true,(343823/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(238211/1000000)⟩, ⟨areaIndex (0,6,8),true,(96711/1000000)⟩, ⟨areaIndex (0,6,9),true,(43453/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[22, 179, 208, 189, 28],⟨areaIndex (0,5,8),true,(2957/12500)⟩⟩, .regular ⟨.polynomial 16,[23, 180, 209, 190, 173],⟨areaIndex (3,8,9),true,(74901/250000)⟩⟩,
   .regular ⟨.polynomial 77,[214, 180, 211, 140, 28],⟨areaIndex (4,7,9),true,(23497/200000)⟩⟩, .regular ⟨.polynomial 19,[200, 219, 17, 26, 197, 61, 178],⟨areaIndex (2,4,6),true,(267571/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[52, 14, 185, 220, 193, 41, 99],⟨areaIndex (0,5,6),true,(18637/100000)⟩⟩, .regular ⟨.polynomial 62,[107, 166, 185, 58, 51, 201, 202],⟨areaIndex (3,7,9),false,(107263/500000)⟩⟩,
   .regular ⟨.polynomial 23,[64, 200, 220, 24, 222, 203, 183],⟨areaIndex (3,4,6),true,(215823/1000000)⟩⟩, .regular ⟨.polynomial 63,[0, 10, 191, 25, 197, 201, 51],⟨areaIndex (3,6,8),true,(187603/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[61, 189, 204, 197, 206, 193, 161],⟨areaIndex (2,5,8),true,(105487/500000)⟩⟩, .regular ⟨.polynomial 79,[67, 11, 223, 55, 225, 125, 180],⟨areaIndex (3,4,6),true,(54389/250000)⟩⟩,
   .regular ⟨.polynomial 65,[226, 190, 47, 56, 70, 12, 181],⟨areaIndex (3,6,7),true,(14709/125000)⟩⟩, .regular ⟨.polynomial 66,[64, 191, 207, 57, 209, 127, 61],⟨areaIndex (3,4,7),true,(165371/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(165371/1000000)⟩, ⟨areaIndex (3,6,7),true,(14709/125000)⟩, ⟨areaIndex (3,4,6),true,(54389/250000)⟩,
   ⟨areaIndex (2,5,8),true,(105487/500000)⟩, ⟨areaIndex (3,6,8),true,(187603/1000000)⟩, ⟨areaIndex (3,4,6),true,(215823/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(107263/500000)⟩, ⟨areaIndex (0,5,6),true,(18637/100000)⟩, ⟨areaIndex (2,4,6),true,(267571/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23497/200000)⟩, ⟨areaIndex (3,8,9),true,(74901/250000)⟩, ⟨areaIndex (0,5,8),true,(2957/12500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 66,[65, 192, 208, 58, 210, 128, 165],⟨areaIndex (2,5,9),true,(493077/1000000)⟩⟩, .regular ⟨.polynomial 25,[237, 191, 217, 221, 118, 11, 178],⟨areaIndex (0,3,7),true,(39109/250000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 0, 212],⟨areaIndex (0,2,3),true,(487647/1000000)⟩⟩, .regular ⟨.polynomial 28,[231, 229, 5],⟨areaIndex (0,3,4),true,(100889/250000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 189, 41],⟨areaIndex (0,3,9),false,(37571/50000)⟩⟩, .regular ⟨.polynomial 30,[47, 225, 15],⟨areaIndex (0,3,9),true,(121383/250000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 55, 50],⟨areaIndex (0,5,7),true,(246339/500000)⟩⟩, .regular ⟨.polynomial 80,[18, 227, 23],⟨areaIndex (0,5,9),true,(740123/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 224, 218],⟨areaIndex (1,2,3),true,(16819/50000)⟩⟩, .regular ⟨.polynomial 33,[219, 217, 9],⟨areaIndex (2,3,4),true,(351371/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[220, 28, 70],⟨areaIndex (2,3,5),true,(192313/250000)⟩⟩, .regular ⟨.polynomial 34,[221, 28, 12],⟨areaIndex (2,3,6),true,(339981/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(339981/1000000)⟩, ⟨areaIndex (2,3,5),true,(192313/250000)⟩, ⟨areaIndex (2,3,4),true,(351371/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16819/50000)⟩, ⟨areaIndex (0,5,9),true,(740123/1000000)⟩, ⟨areaIndex (0,5,7),true,(246339/500000)⟩,
   ⟨areaIndex (0,3,9),true,(121383/250000)⟩, ⟨areaIndex (0,3,9),false,(37571/50000)⟩, ⟨areaIndex (0,3,4),true,(100889/250000)⟩,
   ⟨areaIndex (0,2,3),true,(487647/1000000)⟩, ⟨areaIndex (0,3,7),true,(39109/250000)⟩, ⟨areaIndex (2,5,9),true,(493077/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 70,[68, 185, 140],⟨areaIndex (2,5,9),false,(335069/500000)⟩⟩, .regular ⟨.polynomial 81,[221, 186, 22],⟨areaIndex (2,7,9),false,(12917/62500)⟩⟩,
   .regular ⟨.polynomial 81,[222, 219, 23],⟨areaIndex (2,4,9),true,(60697/200000)⟩⟩, .regular ⟨.polynomial 36,[216, 19, 28],⟨areaIndex (3,5,6),true,(97903/250000)⟩⟩,
   .regular ⟨.polynomial 37,[217, 28, 209],⟨areaIndex (3,5,7),true,(193649/500000)⟩⟩, .regular ⟨.polynomial 71,[131, 23, 209],⟨areaIndex (3,5,9),false,(75423/125000)⟩⟩,
   .regular ⟨.polynomial 38,[219, 28, 209],⟨areaIndex (3,5,9),true,(121401/250000)⟩⟩, .regular ⟨.polynomial 72,[216, 215, 32],⟨areaIndex (4,5,6),true,(297009/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10],⟨areaIndex (2,4,5),false,(648629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[210, 227, 28, 46, 245, 6, 149],⟨areaIndex (4,6,9),true,(375159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[46, 24, 248, 250, 259, 13, 42],⟨areaIndex (1,2,6),true,(3451/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[65, 27, 45, 251, 17, 243],⟨areaIndex (0,6,9),true,(219453/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(219453/1000000)⟩, ⟨areaIndex (1,2,6),true,(3451/20000)⟩, ⟨areaIndex (4,6,9),true,(375159/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(648629/1000000)⟩, ⟨areaIndex (4,5,6),true,(297009/1000000)⟩, ⟨areaIndex (3,5,9),true,(121401/250000)⟩,
   ⟨areaIndex (3,5,9),false,(75423/125000)⟩, ⟨areaIndex (3,5,7),true,(193649/500000)⟩, ⟨areaIndex (3,5,6),true,(97903/250000)⟩,
   ⟨areaIndex (2,4,9),true,(60697/200000)⟩, ⟨areaIndex (2,7,9),false,(12917/62500)⟩, ⟨areaIndex (2,5,9),false,(335069/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[209, 2, 0, 250, 249, 244],⟨areaIndex (0,6,8),true,(6059/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[191, 69, 74, 32, 245, 216, 215],⟨areaIndex (6,8,9),true,(264749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[209, 218, 247, 19, 20, 7],⟨areaIndex (3,7,9),true,(51533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[207, 0, 241, 243, 260, 255, 3],⟨areaIndex (0,6,7),true,(27449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[204, 28, 236, 238, 25, 259],⟨areaIndex (0,2,7),true,(59663/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[205, 29, 237, 239, 20, 49],⟨areaIndex (1,2,7),true,(75821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[206, 30, 238, 240, 19, 239],⟨areaIndex (2,5,7),true,(301433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[207, 31, 239, 241, 19, 39],⟨areaIndex (2,6,7),true,(67723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[208, 32, 240, 242, 238, 16, 12],⟨areaIndex (5,6,7),true,(205053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[206, 42, 238, 241, 74, 229, 7],⟨areaIndex (6,7,8),true,(36327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[148, 227, 46, 235, 221, 32],⟨areaIndex (0,3,8),false,(126961/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[149, 228, 47, 236, 23, 241, 3],⟨areaIndex (2,6,8),true,(7443/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(7443/50000)⟩, ⟨areaIndex (0,3,8),false,(126961/250000)⟩, ⟨areaIndex (6,7,8),true,(36327/250000)⟩,
   ⟨areaIndex (5,6,7),true,(205053/1000000)⟩, ⟨areaIndex (2,6,7),true,(67723/500000)⟩, ⟨areaIndex (2,5,7),true,(301433/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(75821/500000)⟩, ⟨areaIndex (0,2,7),true,(59663/250000)⟩, ⟨areaIndex (0,6,7),true,(27449/250000)⟩,
   ⟨areaIndex (3,7,9),true,(51533/500000)⟩, ⟨areaIndex (6,8,9),true,(264749/1000000)⟩, ⟨areaIndex (0,6,8),true,(6059/62500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[150, 229, 48, 237, 18, 42],⟨areaIndex (3,8,9),false,(411879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[151, 230, 49, 238, 21, 4],⟨areaIndex (5,6,8),true,(57579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[20, 229, 48, 239, 33, 221],⟨areaIndex (0,8,9),false,(36099/50000)⟩⟩, .support 44 ⟨areaIndex (3,4,9), areaIndex (3,7,9), areaIndex (3,4,7), (20164/15625)⟩ [204, 45] ⟨areaIndex (3,4,9),false,(55449/200000)⟩,
   .regular ⟨.polynomial 73,[15, 2],⟨areaIndex (0,3,5),true,(89869/125000)⟩⟩, .regular ⟨.polynomial 46,[12, 39, 251],⟨areaIndex (0,2,3),true,(61011/125000)⟩⟩,
   .regular ⟨.polynomial 74,[270, 17, 46],⟨areaIndex (0,3,8),true,(377547/1000000)⟩⟩, .regular ⟨.polynomial 75,[15, 18, 9],⟨areaIndex (0,7,8),true,(22003/62500)⟩⟩,
   .regular ⟨.polynomial 47,[14, 260, 254],⟨areaIndex (1,2,3),true,(168821/500000)⟩⟩, .regular ⟨.polynomial 48,[22, 260, 251],⟨areaIndex (1,2,5),true,(7171/20000)⟩⟩,
   .regular ⟨.polynomial 76,[256, 15, 29],⟨areaIndex (2,3,5),true,(781731/1000000)⟩⟩, .regular ⟨.polynomial 49,[257, 15, 48],⟨areaIndex (2,3,6),true,(173059/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(173059/500000)⟩, ⟨areaIndex (2,3,5),true,(781731/1000000)⟩, ⟨areaIndex (1,2,5),true,(7171/20000)⟩,
   ⟨areaIndex (1,2,3),true,(168821/500000)⟩, ⟨areaIndex (0,7,8),true,(22003/62500)⟩, ⟨areaIndex (0,3,8),true,(377547/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(61011/125000)⟩, ⟨areaIndex (0,3,5),true,(89869/125000)⟩, ⟨areaIndex (3,4,9),false,(55449/200000)⟩,
   ⟨areaIndex (0,8,9),false,(36099/50000)⟩, ⟨areaIndex (5,6,8),true,(57579/500000)⟩, ⟨areaIndex (3,8,9),false,(411879/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 51,[249, 52, 10],⟨areaIndex (3,5,6),true,(395761/1000000)⟩⟩, .regular ⟨.polynomial 52,[246, 245, 11],⟨areaIndex (4,5,6),true,(150579/500000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 276, 281, 278, 74],⟨areaIndex (0,2,6),true,(5387/31250)⟩⟩, .regular ⟨.polynomial 54,[16, 236, 45, 276, 271],⟨areaIndex (0,3,4),false,(576173/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[280, 272, 46, 27, 17],⟨areaIndex (0,6,9),true,(109887/500000)⟩⟩, .regular ⟨.polynomial 56,[279, 273, 278, 0, 238],⟨areaIndex (0,6,8),true,(48489/500000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 262, 285, 264, 230],⟨areaIndex (0,2,7),true,(238751/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 264, 9, 45, 180],⟨areaIndex (1,2,4),true,(11121/31250)⟩⟩,
   .regular ⟨.polynomial 7,[11, 264, 0, 266, 232],⟨areaIndex (1,2,7),true,(15461/100000)⟩⟩, .regular ⟨.polynomial 9,[10, 265, 267, 266, 233],⟨areaIndex (2,5,7),true,(60843/200000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 266, 268, 66, 234],⟨areaIndex (2,6,7),true,(68407/500000)⟩⟩, .regular ⟨.polynomial 13,[243, 41, 51, 260, 18],⟨areaIndex (5,8,9),false,(45043/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(45043/250000)⟩, ⟨areaIndex (2,6,7),true,(68407/500000)⟩, ⟨areaIndex (2,5,7),true,(60843/200000)⟩,
   ⟨areaIndex (1,2,7),true,(15461/100000)⟩, ⟨areaIndex (1,2,4),true,(11121/31250)⟩, ⟨areaIndex (0,2,7),true,(238751/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(48489/500000)⟩, ⟨areaIndex (0,6,9),true,(109887/500000)⟩, ⟨areaIndex (0,3,4),false,(576173/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(5387/31250)⟩, ⟨areaIndex (4,5,6),true,(150579/500000)⟩, ⟨areaIndex (3,5,6),true,(395761/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[266, 188, 59, 10, 39],⟨areaIndex (5,6,9),true,(71881/250000)⟩⟩, .regular ⟨.polynomial 59,[12, 254, 262, 28, 175],⟨areaIndex (5,6,8),true,(57979/500000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 255, 18, 263, 246],⟨areaIndex (3,7,8),true,(206391/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 254, 283, 264, 26],⟨areaIndex (0,5,8),true,(241949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 255, 284, 265, 248],⟨areaIndex (3,8,9),true,(75781/250000)⟩⟩, .regular ⟨.polynomial 77,[289, 255, 286, 215, 26],⟨areaIndex (4,7,9),true,(118073/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[275, 294, 16, 24, 272, 62, 253],⟨areaIndex (2,4,6),true,(272429/1000000)⟩⟩, .regular ⟨.polynomial 61,[50, 13, 260, 295, 268, 39, 174],⟨areaIndex (0,5,6),true,(190697/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[182, 241, 260, 58, 49, 276, 277],⟨areaIndex (3,7,9),false,(21133/100000)⟩⟩, .regular ⟨.polynomial 23,[65, 275, 295, 22, 297, 278, 258],⟨areaIndex (3,4,6),true,(218747/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 73, 266, 23, 272, 276, 49],⟨areaIndex (3,6,8),true,(24571/125000)⟩⟩, .regular ⟨.polynomial 78,[61, 264, 279, 272, 281, 268, 236],⟨areaIndex (2,5,8),true,(216197/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(216197/1000000)⟩, ⟨areaIndex (3,6,8),true,(24571/125000)⟩, ⟨areaIndex (3,4,6),true,(218747/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(21133/100000)⟩, ⟨areaIndex (0,5,6),true,(190697/1000000)⟩, ⟨areaIndex (2,4,6),true,(272429/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(118073/1000000)⟩, ⟨areaIndex (3,8,9),true,(75781/250000)⟩, ⟨areaIndex (0,5,8),true,(241949/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(206391/1000000)⟩, ⟨areaIndex (5,6,8),true,(57979/500000)⟩, ⟨areaIndex (5,6,9),true,(71881/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 79,[68, 11, 298, 53, 300, 200, 255],⟨areaIndex (3,4,6),true,(227317/1000000)⟩⟩, .regular ⟨.polynomial 65,[301, 265, 45, 54, 71, 12, 256],⟨areaIndex (3,6,7),true,(122043/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[64, 266, 282, 55, 284, 202, 61],⟨areaIndex (3,4,7),true,(172861/1000000)⟩⟩, .regular ⟨.polynomial 66,[65, 267, 283, 56, 285, 203, 240],⟨areaIndex (2,5,9),true,(31321/62500)⟩⟩,
   .regular ⟨.polynomial 25,[312, 266, 292, 296, 193, 11, 253],⟨areaIndex (0,3,7),true,(6281/40000)⟩⟩, .regular ⟨.polynomial 27,[22, 0, 287],⟨areaIndex (0,2,3),true,(61097/125000)⟩⟩,
   .regular ⟨.polynomial 28,[306, 304, 5],⟨areaIndex (0,3,4),true,(413317/1000000)⟩⟩, .regular ⟨.polynomial 67,[0, 264, 39],⟨areaIndex (0,3,9),false,(740217/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[45, 300, 15],⟨areaIndex (0,3,9),true,(1529/3125)⟩⟩, .regular ⟨.polynomial 68,[13, 53, 48],⟨areaIndex (0,5,7),true,(252773/500000)⟩⟩,
   .regular ⟨.polynomial 80,[18, 302, 22],⟨areaIndex (0,5,9),true,(755777/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 299, 293],⟨areaIndex (1,2,3),true,(34061/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(34061/100000)⟩, ⟨areaIndex (0,5,9),true,(755777/1000000)⟩, ⟨areaIndex (0,5,7),true,(252773/500000)⟩,
   ⟨areaIndex (0,3,9),true,(1529/3125)⟩, ⟨areaIndex (0,3,9),false,(740217/1000000)⟩, ⟨areaIndex (0,3,4),true,(413317/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(61097/125000)⟩, ⟨areaIndex (0,3,7),true,(6281/40000)⟩, ⟨areaIndex (2,5,9),true,(31321/62500)⟩,
   ⟨areaIndex (3,4,7),true,(172861/1000000)⟩, ⟨areaIndex (3,6,7),true,(122043/1000000)⟩, ⟨areaIndex (3,4,6),true,(227317/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[294, 292, 9],⟨areaIndex (2,3,4),true,(358861/1000000)⟩⟩, .regular ⟨.polynomial 33,[261, 293, 10],⟨areaIndex (2,3,7),false,(2364/15625)⟩⟩,
   .regular ⟨.polynomial 69,[296, 28, 69],⟨areaIndex (2,3,5),true,(784513/1000000)⟩⟩, .regular ⟨.polynomial 34,[297, 28, 13],⟨areaIndex (2,3,6),true,(351857/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[298, 74, 19],⟨areaIndex (2,3,9),false,(162501/500000)⟩⟩, .regular ⟨.polynomial 70,[68, 262, 217],⟨areaIndex (2,5,9),false,(164289/250000)⟩⟩,
   .regular ⟨.polynomial 81,[298, 263, 24],⟨areaIndex (2,7,9),false,(51521/250000)⟩⟩, .regular ⟨.polynomial 81,[299, 296, 25],⟨areaIndex (2,4,9),true,(304073/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[293, 21, 30],⟨areaIndex (3,5,6),true,(202763/500000)⟩⟩, .regular ⟨.polynomial 37,[294, 30, 286],⟨areaIndex (3,5,7),true,(392391/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[208, 25, 286],⟨areaIndex (3,5,9),false,(150047/250000)⟩⟩, .regular ⟨.polynomial 38,[296, 30, 286],⟨areaIndex (3,5,9),true,(122281/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(122281/250000)⟩, ⟨areaIndex (3,5,9),false,(150047/250000)⟩, ⟨areaIndex (3,5,7),true,(392391/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(202763/500000)⟩, ⟨areaIndex (2,4,9),true,(304073/1000000)⟩, ⟨areaIndex (2,7,9),false,(51521/250000)⟩,
   ⟨areaIndex (2,5,9),false,(164289/250000)⟩, ⟨areaIndex (2,3,9),false,(162501/500000)⟩, ⟨areaIndex (2,3,6),true,(351857/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(784513/1000000)⟩, ⟨areaIndex (2,3,7),false,(2364/15625)⟩, ⟨areaIndex (2,3,4),true,(358861/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 72,[293, 292, 34],⟨areaIndex (4,5,6),true,(150979/500000)⟩⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (3,4,5),false,(215487/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13],⟨areaIndex (2,4,5),false,(641139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[288, 305, 31, 48, 323, 7, 227],⟨areaIndex (4,6,9),true,(37629/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[48, 27, 326, 328, 22, 331],⟨areaIndex (0,2,6),true,(172969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[49, 28, 327, 329, 338, 17, 45],⟨areaIndex (1,2,6),true,(43849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[67, 31, 48, 330, 21, 322],⟨areaIndex (0,6,9),true,(220523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[288, 3, 0, 329, 328, 323],⟨areaIndex (0,6,8),true,(97057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[270, 71, 76, 36, 324, 295, 294],⟨areaIndex (6,8,9),true,(271529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[288, 297, 326, 23, 24, 9],⟨areaIndex (3,7,9),true,(103837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[286, 0, 320, 322, 339, 334, 3],⟨areaIndex (0,6,7),true,(54969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[283, 32, 315, 317, 29, 338],⟨areaIndex (0,2,7),true,(29863/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(29863/125000)⟩, ⟨areaIndex (0,6,7),true,(54969/500000)⟩, ⟨areaIndex (3,7,9),true,(103837/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(271529/1000000)⟩, ⟨areaIndex (0,6,8),true,(97057/1000000)⟩, ⟨areaIndex (0,6,9),true,(220523/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(43849/250000)⟩, ⟨areaIndex (0,2,6),true,(172969/1000000)⟩, ⟨areaIndex (4,6,9),true,(37629/100000)⟩,
   ⟨areaIndex (2,4,5),false,(641139/1000000)⟩, ⟨areaIndex (3,4,5),false,(215487/1000000)⟩, ⟨areaIndex (4,5,6),true,(150979/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[284, 33, 316, 318, 24, 52],⟨areaIndex (1,2,7),true,(19409/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[285, 34, 317, 319, 22, 318],⟨areaIndex (2,5,7),true,(60967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[286, 35, 318, 320, 22, 43],⟨areaIndex (2,6,7),true,(17397/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[287, 36, 319, 321, 317, 18, 14],⟨areaIndex (5,6,7),true,(104629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[13, 309, 40, 319, 329, 291, 290],⟨areaIndex (1,8,9),false,(380007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[286, 47, 318, 321, 77, 309, 8],⟨areaIndex (6,7,8),true,(148611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[228, 307, 51, 315, 301, 37],⟨areaIndex (0,3,8),false,(507731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[229, 308, 52, 316, 240, 29],⟨areaIndex (2,3,8),false,(293047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[230, 309, 53, 317, 31, 17, 324],⟨areaIndex (2,4,8),false,(153223/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[231, 310, 54, 318, 29, 323, 6],⟨areaIndex (2,6,8),true,(2373/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[232, 311, 55, 319, 23, 49],⟨areaIndex (3,8,9),false,(4093/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[233, 312, 56, 320, 26, 7],⟨areaIndex (5,6,8),true,(23731/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(23731/200000)⟩, ⟨areaIndex (3,8,9),false,(4093/10000)⟩, ⟨areaIndex (2,6,8),true,(2373/15625)⟩,
   ⟨areaIndex (2,4,8),false,(153223/500000)⟩, ⟨areaIndex (2,3,8),false,(293047/500000)⟩, ⟨areaIndex (0,3,8),false,(507731/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(148611/1000000)⟩, ⟨areaIndex (1,8,9),false,(380007/500000)⟩, ⟨areaIndex (5,6,7),true,(104629/500000)⟩,
   ⟨areaIndex (2,6,7),true,(17397/125000)⟩, ⟨areaIndex (2,5,7),true,(60967/200000)⟩, ⟨areaIndex (1,2,7),true,(19409/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[25, 311, 55, 321, 40, 303],⟨areaIndex (0,8,9),false,(719423/1000000)⟩⟩, .support 44 ⟨areaIndex (3,4,9), areaIndex (3,7,9), areaIndex (3,4,7), (20164/15625)⟩ [286, 52] ⟨areaIndex (3,4,9),false,(34553/125000)⟩,
   .regular ⟨.polynomial 73,[18, 2],⟨areaIndex (0,3,5),true,(361281/500000)⟩⟩, .regular ⟨.polynomial 46,[15, 46, 333],⟨areaIndex (0,2,3),true,(488929/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[23, 20, 6],⟨areaIndex (0,2,8),true,(210949/500000)⟩⟩, .regular ⟨.polynomial 74,[353, 21, 54],⟨areaIndex (0,3,8),true,(3093/8000)⟩⟩,
   .regular ⟨.polynomial 75,[19, 22, 12],⟨areaIndex (0,7,8),true,(177803/500000)⟩⟩, .regular ⟨.polynomial 47,[18, 343, 337],⟨areaIndex (1,2,3),true,(42659/125000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 343, 334],⟨areaIndex (1,2,5),true,(90349/250000)⟩⟩, .regular ⟨.polynomial 76,[339, 19, 35],⟨areaIndex (2,3,5),true,(395113/500000)⟩⟩,
   .regular ⟨.polynomial 49,[340, 19, 56],⟨areaIndex (2,3,6),true,(354219/1000000)⟩⟩, .regular ⟨.polynomial 51,[332, 60, 11],⟨areaIndex (3,5,6),true,(408223/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(408223/1000000)⟩, ⟨areaIndex (2,3,6),true,(354219/1000000)⟩, ⟨areaIndex (2,3,5),true,(395113/500000)⟩,
   ⟨areaIndex (1,2,5),true,(90349/250000)⟩, ⟨areaIndex (1,2,3),true,(42659/125000)⟩, ⟨areaIndex (0,7,8),true,(177803/500000)⟩,
   ⟨areaIndex (0,3,8),true,(3093/8000)⟩, ⟨areaIndex (0,2,8),true,(210949/500000)⟩, ⟨areaIndex (0,2,3),true,(488929/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(361281/500000)⟩, ⟨areaIndex (3,4,9),false,(34553/125000)⟩, ⟨areaIndex (0,8,9),false,(719423/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 52,[329, 328, 12],⟨areaIndex (4,5,6),true,(60931/200000)⟩⟩, .regular ⟨.polynomial 54,[18, 318, 52, 358, 353],⟨areaIndex (0,3,4),false,(71941/125000)⟩⟩,
   .regular ⟨.polynomial 55,[362, 354, 53, 30, 19],⟨areaIndex (0,6,9),true,(27581/125000)⟩⟩, .regular ⟨.polynomial 56,[361, 355, 360, 0, 320],⟨areaIndex (0,6,8),true,(97071/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 344, 367, 346, 312],⟨areaIndex (0,2,7),true,(119469/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 346, 8, 52, 262],⟨areaIndex (1,2,4),true,(90573/250000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 346, 0, 348, 314],⟨areaIndex (1,2,7),true,(156851/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 347, 349, 348, 315],⟨areaIndex (2,5,7),true,(306109/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 348, 350, 73, 316],⟨areaIndex (2,6,7),true,(139703/1000000)⟩⟩, .regular ⟨.polynomial 84,[56, 45, 52, 43, 266],⟨areaIndex (3,4,9),true,(11631/100000)⟩⟩,
   .regular ⟨.polynomial 13,[326, 47, 59, 343, 19],⟨areaIndex (5,8,9),false,(175803/1000000)⟩⟩, .regular ⟨.polynomial 58,[349, 271, 67, 10, 44],⟨areaIndex (5,6,9),true,(148701/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(148701/500000)⟩, ⟨areaIndex (5,8,9),false,(175803/1000000)⟩, ⟨areaIndex (3,4,9),true,(11631/100000)⟩,
   ⟨areaIndex (2,6,7),true,(139703/1000000)⟩, ⟨areaIndex (2,5,7),true,(306109/1000000)⟩, ⟨areaIndex (1,2,7),true,(156851/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(90573/250000)⟩, ⟨areaIndex (0,2,7),true,(119469/500000)⟩, ⟨areaIndex (0,6,8),true,(97071/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(27581/125000)⟩, ⟨areaIndex (0,3,4),false,(71941/125000)⟩, ⟨areaIndex (4,5,6),true,(60931/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 59,[12, 337, 345, 32, 258],⟨areaIndex (5,6,8),true,(4767/40000)⟩⟩, .regular ⟨.polynomial 60,[19, 338, 18, 346, 329],⟨areaIndex (3,7,8),true,(41993/200000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 337, 366, 347, 27],⟨areaIndex (0,5,8),true,(7673/31250)⟩⟩, .regular ⟨.polynomial 16,[21, 338, 367, 348, 331],⟨areaIndex (3,8,9),true,(76423/250000)⟩⟩,
   .regular ⟨.polynomial 77,[372, 338, 369, 298, 27],⟨areaIndex (4,7,9),true,(118493/1000000)⟩⟩, .regular ⟨.polynomial 19,[358, 377, 16, 25, 355, 70, 336],⟨areaIndex (2,4,6),true,(55141/200000)⟩⟩,
   .regular ⟨.polynomial 85,[22, 82, 20, 383, 21, 378, 331],⟨areaIndex (0,2,6),true,(21737/125000)⟩⟩, .regular ⟨.polynomial 86,[21, 15, 352, 0, 79, 379, 35],⟨areaIndex (0,5,6),true,(192779/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[266, 325, 344, 67, 56, 360, 361],⟨areaIndex (3,7,9),false,(209573/1000000)⟩⟩, .regular ⟨.polynomial 63,[80, 81, 349, 23, 355, 359, 54],⟨areaIndex (3,6,8),true,(6399/31250)⟩⟩,
   .regular ⟨.polynomial 87,[37, 341, 385, 355, 29, 358, 24],⟨areaIndex (0,4,8),false,(27697/125000)⟩⟩, .regular ⟨.polynomial 78,[70, 348, 363, 356, 365, 352, 320],⟨areaIndex (2,5,8),true,(21921/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(21921/100000)⟩, ⟨areaIndex (0,4,8),false,(27697/125000)⟩, ⟨areaIndex (3,6,8),true,(6399/31250)⟩,
   ⟨areaIndex (3,7,9),false,(209573/1000000)⟩, ⟨areaIndex (0,5,6),true,(192779/1000000)⟩, ⟨areaIndex (0,2,6),true,(21737/125000)⟩,
   ⟨areaIndex (2,4,6),true,(55141/200000)⟩, ⟨areaIndex (4,7,9),true,(118493/1000000)⟩, ⟨areaIndex (3,8,9),true,(76423/250000)⟩,
   ⟨areaIndex (0,5,8),true,(7673/31250)⟩, ⟨areaIndex (3,7,8),true,(41993/200000)⟩, ⟨areaIndex (5,6,8),true,(4767/40000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 79,[77, 12, 382, 60, 384, 284, 339],⟨areaIndex (3,4,6),true,(7361/31250)⟩⟩, .regular ⟨.polynomial 65,[385, 349, 50, 61, 80, 13, 340],⟨areaIndex (3,6,7),true,(124527/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[73, 350, 366, 62, 368, 286, 68],⟨areaIndex (3,4,7),true,(88917/500000)⟩⟩, .regular ⟨.polynomial 66,[74, 351, 367, 63, 369, 287, 324],⟨areaIndex (2,5,9),true,(252783/500000)⟩⟩,
   .regular ⟨.polynomial 25,[396, 350, 376, 380, 277, 12, 47],⟨areaIndex (0,3,7),true,(31509/200000)⟩⟩, .regular ⟨.polynomial 27,[24, 0, 371],⟨areaIndex (0,2,3),true,(489483/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[390, 388, 5],⟨areaIndex (0,3,4),true,(26347/62500)⟩⟩, .regular ⟨.polynomial 67,[0, 348, 41],⟨areaIndex (0,3,9),false,(731161/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[392, 28, 10],⟨areaIndex (0,3,8),true,(394839/1000000)⟩⟩, .regular ⟨.polynomial 30,[50, 385, 17],⟨areaIndex (0,3,9),true,(491961/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[11, 386, 316],⟨areaIndex (0,4,9),true,(347527/500000)⟩⟩, .regular ⟨.polynomial 68,[15, 60, 55],⟨areaIndex (0,5,7),true,(20479/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(20479/40000)⟩, ⟨areaIndex (0,4,9),true,(347527/500000)⟩, ⟨areaIndex (0,3,9),true,(491961/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(394839/1000000)⟩, ⟨areaIndex (0,3,9),false,(731161/1000000)⟩, ⟨areaIndex (0,3,4),true,(26347/62500)⟩,
   ⟨areaIndex (0,2,3),true,(489483/1000000)⟩, ⟨areaIndex (0,3,7),true,(31509/200000)⟩, ⟨areaIndex (2,5,9),true,(252783/500000)⟩,
   ⟨areaIndex (3,4,7),true,(88917/500000)⟩, ⟨areaIndex (3,6,7),true,(124527/1000000)⟩, ⟨areaIndex (3,4,6),true,(7361/31250)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 80,[21, 388, 25],⟨areaIndex (0,5,9),true,(763733/1000000)⟩⟩, .regular ⟨.polynomial 90,[62, 33, 55],⟨areaIndex (0,7,8),true,(17781/50000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 386, 380],⟨areaIndex (1,2,3),true,(342851/1000000)⟩⟩, .regular ⟨.polynomial 33,[381, 379, 12],⟨areaIndex (2,3,4),true,(181917/500000)⟩⟩,
   .regular ⟨.polynomial 33,[348, 380, 13],⟨areaIndex (2,3,7),false,(146323/1000000)⟩⟩, .regular ⟨.polynomial 69,[383, 33, 79],⟨areaIndex (2,3,5),true,(1583/2000)⟩⟩,
   .regular ⟨.polynomial 34,[384, 33, 16],⟨areaIndex (2,3,6),true,(35723/100000)⟩⟩, .regular ⟨.polynomial 82,[385, 84, 22],⟨areaIndex (2,3,9),false,(322657/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[77, 349, 304],⟨areaIndex (2,5,9),false,(324833/500000)⟩⟩, .regular ⟨.polynomial 81,[385, 382, 28],⟨areaIndex (2,4,9),true,(304493/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[379, 24, 33],⟨areaIndex (3,5,6),true,(416943/1000000)⟩⟩, .regular ⟨.polynomial 37,[380, 33, 372],⟨areaIndex (3,5,7),true,(79193/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(79193/200000)⟩, ⟨areaIndex (3,5,6),true,(416943/1000000)⟩, ⟨areaIndex (2,4,9),true,(304493/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(324833/500000)⟩, ⟨areaIndex (2,3,9),false,(322657/1000000)⟩, ⟨areaIndex (2,3,6),true,(35723/100000)⟩,
   ⟨areaIndex (2,3,5),true,(1583/2000)⟩, ⟨areaIndex (2,3,7),false,(146323/1000000)⟩, ⟨areaIndex (2,3,4),true,(181917/500000)⟩,
   ⟨areaIndex (1,2,3),true,(342851/1000000)⟩, ⟨areaIndex (0,7,8),true,(17781/50000)⟩, ⟨areaIndex (0,5,9),true,(763733/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 71,[294, 27, 372],⟨areaIndex (3,5,9),false,(598431/1000000)⟩⟩, .regular ⟨.polynomial 38,[382, 33, 372],⟨areaIndex (3,5,9),true,(122923/250000)⟩⟩,
   .regular ⟨.polynomial 72,[379, 378, 37],⟨areaIndex (4,5,6),true,(12207/40000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (3,4,5),false,(417/2000)⟩⟩,
   .regular ⟨.polynomial 43,[12],⟨areaIndex (2,4,5),false,(318083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[374, 391, 33, 34, 18, 7, 313],⟨areaIndex (4,6,9),true,(188451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[52, 29, 412, 414, 423, 15, 48],⟨areaIndex (1,2,6),true,(22111/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[72, 33, 51, 415, 21, 407],⟨areaIndex (0,6,9),true,(110587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[373, 2, 0, 414, 413, 408],⟨areaIndex (0,6,8),true,(48563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[355, 77, 82, 37, 409, 380, 379],⟨areaIndex (6,8,9),true,(27519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[373, 382, 411, 22, 24, 8],⟨areaIndex (3,7,9),true,(52197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[70, 381, 412, 21, 24, 341],⟨areaIndex (4,7,9),true,(118629/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(118629/1000000)⟩, ⟨areaIndex (3,7,9),true,(52197/500000)⟩, ⟨areaIndex (6,8,9),true,(27519/100000)⟩,
   ⟨areaIndex (0,6,8),true,(48563/500000)⟩, ⟨areaIndex (0,6,9),true,(110587/500000)⟩, ⟨areaIndex (1,2,6),true,(22111/125000)⟩,
   ⟨areaIndex (4,6,9),true,(188451/500000)⟩, ⟨areaIndex (2,4,5),false,(318083/500000)⟩, ⟨areaIndex (3,4,5),false,(417/2000)⟩,
   ⟨areaIndex (4,5,6),true,(12207/40000)⟩, ⟨areaIndex (3,5,9),true,(122923/250000)⟩, ⟨areaIndex (3,5,9),false,(598431/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[372, 1, 406, 408, 425, 420, 4],⟨areaIndex (0,6,7),true,(13753/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[369, 34, 401, 403, 31, 424],⟨areaIndex (0,2,7),true,(119531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[370, 35, 402, 404, 23, 56],⟨areaIndex (1,2,7),true,(157203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[371, 36, 403, 405, 21, 404],⟨areaIndex (2,5,7),true,(306393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[372, 37, 404, 406, 21, 46],⟨areaIndex (2,6,7),true,(28221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[373, 38, 405, 407, 12, 13],⟨areaIndex (4,5,7),false,(199499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[374, 39, 406, 408, 371, 56],⟨areaIndex (4,7,9),false,(205227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[375, 40, 407, 409, 405, 20, 16],⟨areaIndex (5,6,7),true,(5313/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[15, 397, 44, 407, 417, 379, 378],⟨areaIndex (1,8,9),false,(757981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[374, 9, 406, 409, 83, 397, 11],⟨areaIndex (6,7,8),true,(75179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[316, 395, 56, 403, 389, 41],⟨areaIndex (0,3,8),false,(50763/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[317, 396, 57, 404, 328, 30],⟨areaIndex (2,3,8),false,(292567/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(292567/500000)⟩, ⟨areaIndex (0,3,8),false,(50763/100000)⟩, ⟨areaIndex (6,7,8),true,(75179/500000)⟩,
   ⟨areaIndex (1,8,9),false,(757981/1000000)⟩, ⟨areaIndex (5,6,7),true,(5313/25000)⟩, ⟨areaIndex (4,7,9),false,(205227/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(199499/500000)⟩, ⟨areaIndex (2,6,7),true,(28221/200000)⟩, ⟨areaIndex (2,5,7),true,(306393/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(157203/1000000)⟩, ⟨areaIndex (0,2,7),true,(119531/500000)⟩, ⟨areaIndex (0,6,7),true,(13753/125000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[318, 397, 58, 405, 32, 19, 412],⟨areaIndex (2,4,8),false,(9451/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[319, 398, 59, 406, 30, 411, 8],⟨areaIndex (2,6,8),true,(153281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[320, 399, 60, 407, 25, 53],⟨areaIndex (3,8,9),false,(203941/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[321, 400, 61, 408, 28, 7],⟨areaIndex (5,6,8),true,(7593/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[27, 399, 60, 409, 44, 391],⟨areaIndex (0,8,9),false,(143511/200000)⟩⟩, .regular ⟨.polynomial 46,[15, 48, 419],⟨areaIndex (0,2,3),true,(489607/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[59, 21, 4],⟨areaIndex (0,2,8),true,(424303/1000000)⟩⟩, .regular ⟨.polynomial 91,[46, 64, 412],⟨areaIndex (0,3,5),true,(5867/8000)⟩⟩,
   .regular ⟨.polynomial 74,[440, 23, 58],⟨areaIndex (0,3,8),true,(197447/500000)⟩⟩, .regular ⟨.polynomial 75,[20, 24, 11],⟨areaIndex (0,7,8),true,(89377/250000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 430, 424],⟨areaIndex (1,2,3),true,(343203/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 430, 421],⟨areaIndex (1,2,5),true,(45361/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(45361/125000)⟩, ⟨areaIndex (1,2,3),true,(343203/1000000)⟩, ⟨areaIndex (0,7,8),true,(89377/250000)⟩,
   ⟨areaIndex (0,3,8),true,(197447/500000)⟩, ⟨areaIndex (0,3,5),true,(5867/8000)⟩, ⟨areaIndex (0,2,8),true,(424303/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(489607/1000000)⟩, ⟨areaIndex (0,8,9),false,(143511/200000)⟩, ⟨areaIndex (5,6,8),true,(7593/62500)⟩,
   ⟨areaIndex (3,8,9),false,(203941/500000)⟩, ⟨areaIndex (2,6,8),true,(153281/1000000)⟩, ⟨areaIndex (2,4,8),false,(9451/31250)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 76,[426, 20, 36],⟨areaIndex (2,3,5),true,(397679/500000)⟩⟩, .regular ⟨.polynomial 49,[427, 20, 59],⟨areaIndex (2,3,6),true,(44829/125000)⟩⟩,
   .regular ⟨.polynomial 51,[419, 64, 10],⟨areaIndex (3,5,6),true,(52407/125000)⟩⟩, .regular ⟨.polynomial 52,[416, 415, 11],⟨areaIndex (4,5,6),true,(9609/31250)⟩⟩,
   .regular ⟨.polynomial 54,[17, 405, 54, 445, 440],⟨areaIndex (0,3,4),false,(575041/1000000)⟩⟩, .regular ⟨.polynomial 55,[449, 441, 55, 32, 18],⟨areaIndex (0,6,9),true,(221271/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[448, 442, 447, 0, 407],⟨areaIndex (0,6,8),true,(97137/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 431, 454, 433, 399],⟨areaIndex (0,2,7),true,(239089/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 433, 8, 52, 349],⟨areaIndex (1,2,4),true,(366113/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 433, 0, 435, 401],⟨areaIndex (1,2,7),true,(158133/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 434, 436, 435, 402],⟨areaIndex (2,5,7),true,(307253/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 435, 437, 77, 403],⟨areaIndex (2,6,7),true,(141417/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(141417/1000000)⟩, ⟨areaIndex (2,5,7),true,(307253/1000000)⟩, ⟨areaIndex (1,2,7),true,(158133/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(366113/1000000)⟩, ⟨areaIndex (0,2,7),true,(239089/1000000)⟩, ⟨areaIndex (0,6,8),true,(97137/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(221271/1000000)⟩, ⟨areaIndex (0,3,4),false,(575041/1000000)⟩, ⟨areaIndex (4,5,6),true,(9609/31250)⟩,
   ⟨areaIndex (3,5,6),true,(52407/125000)⟩, ⟨areaIndex (2,3,6),true,(44829/125000)⟩, ⟨areaIndex (2,3,5),true,(397679/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 84,[56, 46, 52, 44, 353],⟨areaIndex (3,4,9),true,(24613/200000)⟩⟩, .regular ⟨.polynomial 13,[413, 48, 60, 430, 17],⟨areaIndex (5,8,9),false,(85707/500000)⟩⟩,
   .regular ⟨.polynomial 58,[436, 358, 70, 10, 45],⟨areaIndex (5,6,9),true,(304099/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 424, 432, 31, 345],⟨areaIndex (5,6,8),true,(60967/500000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 425, 18, 433, 416],⟨areaIndex (3,7,8),true,(106421/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 424, 453, 434, 26],⟨areaIndex (0,5,8),true,(9931/40000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 425, 454, 435, 418],⟨areaIndex (3,8,9),true,(308031/1000000)⟩⟩, .regular ⟨.polynomial 77,[68, 425, 456, 385, 26],⟨areaIndex (4,7,9),true,(59469/500000)⟩⟩,
   .regular ⟨.polynomial 19,[445, 464, 16, 26, 442, 73, 423],⟨areaIndex (2,4,6),true,(278397/1000000)⟩⟩, .regular ⟨.polynomial 85,[22, 85, 20, 470, 21, 465, 418],⟨areaIndex (0,2,6),true,(43903/250000)⟩⟩,
   .regular ⟨.polynomial 86,[21, 15, 439, 0, 82, 466, 34],⟨areaIndex (0,5,6),true,(48697/250000)⟩⟩, .regular ⟨.polynomial 62,[353, 412, 431, 67, 57, 447, 448],⟨areaIndex (3,7,9),false,(20837/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(20837/100000)⟩, ⟨areaIndex (0,5,6),true,(48697/250000)⟩, ⟨areaIndex (0,2,6),true,(43903/250000)⟩,
   ⟨areaIndex (2,4,6),true,(278397/1000000)⟩, ⟨areaIndex (4,7,9),true,(59469/500000)⟩, ⟨areaIndex (3,8,9),true,(308031/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9931/40000)⟩, ⟨areaIndex (3,7,8),true,(106421/500000)⟩, ⟨areaIndex (5,6,8),true,(60967/500000)⟩,
   ⟨areaIndex (5,6,9),true,(304099/1000000)⟩, ⟨areaIndex (5,8,9),false,(85707/500000)⟩, ⟨areaIndex (3,4,9),true,(24613/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 63,[83, 84, 436, 23, 442, 446, 55],⟨areaIndex (3,6,8),true,(211033/1000000)⟩⟩, .regular ⟨.polynomial 87,[36, 428, 472, 442, 30, 445, 24],⟨areaIndex (0,4,8),false,(107721/500000)⟩⟩,
   .regular ⟨.polynomial 78,[70, 435, 450, 443, 452, 439, 407],⟨areaIndex (2,5,8),true,(221211/1000000)⟩⟩, .regular ⟨.polynomial 64,[479, 435, 459, 74, 360, 61, 421],⟨areaIndex (0,3,7),true,(157759/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[81, 13, 470, 62, 472, 372, 427],⟨areaIndex (3,4,6),true,(120921/500000)⟩⟩, .regular ⟨.polynomial 65,[473, 437, 52, 63, 1, 14, 428],⟨areaIndex (3,6,7),true,(7897/62500)⟩⟩,
   .regular ⟨.polynomial 66,[74, 438, 454, 64, 456, 374, 69],⟨areaIndex (3,4,7),true,(45241/250000)⟩⟩, .regular ⟨.polynomial 66,[75, 439, 455, 65, 457, 375, 412],⟨areaIndex (2,5,9),true,(2543/5000)⟩⟩,
   .regular ⟨.polynomial 25,[484, 438, 464, 468, 365, 13, 47],⟨areaIndex (0,3,7),true,(158361/1000000)⟩⟩, .regular ⟨.polynomial 27,[25, 0, 459],⟨areaIndex (0,2,3),true,(9809/20000)⟩⟩,
   .regular ⟨.polynomial 28,[478, 476, 5],⟨areaIndex (0,3,4),true,(213921/500000)⟩⟩, .regular ⟨.polynomial 88,[479, 28, 10],⟨areaIndex (0,3,8),true,(40117/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(40117/100000)⟩, ⟨areaIndex (0,3,4),true,(213921/500000)⟩, ⟨areaIndex (0,2,3),true,(9809/20000)⟩,
   ⟨areaIndex (0,3,7),true,(158361/1000000)⟩, ⟨areaIndex (2,5,9),true,(2543/5000)⟩, ⟨areaIndex (3,4,7),true,(45241/250000)⟩,
   ⟨areaIndex (3,6,7),true,(7897/62500)⟩, ⟨areaIndex (3,4,6),true,(120921/500000)⟩, ⟨areaIndex (0,3,7),true,(157759/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(221211/1000000)⟩, ⟨areaIndex (0,4,8),false,(107721/500000)⟩, ⟨areaIndex (3,6,8),true,(211033/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[49, 472, 17],⟨areaIndex (0,3,9),true,(494401/1000000)⟩⟩, .regular ⟨.polynomial 92,[1, 44, 46],⟨areaIndex (0,3,9),false,(724267/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[12, 474, 404],⟨areaIndex (0,4,9),true,(175297/250000)⟩⟩, .regular ⟨.polynomial 80,[21, 475, 25],⟨areaIndex (0,5,9),true,(770861/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[63, 33, 54],⟨areaIndex (0,7,8),true,(357519/1000000)⟩⟩, .regular ⟨.polynomial 32,[31, 473, 467],⟨areaIndex (1,2,3),true,(344133/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[468, 466, 11],⟨areaIndex (2,3,4),true,(91741/250000)⟩⟩, .regular ⟨.polynomial 33,[435, 467, 12],⟨areaIndex (2,3,7),false,(143193/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[470, 33, 80],⟨areaIndex (2,3,5),true,(398109/500000)⟩⟩, .regular ⟨.polynomial 34,[471, 33, 15],⟨areaIndex (2,3,6),true,(360769/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[77, 435, 390],⟨areaIndex (2,5,9),false,(644693/1000000)⟩⟩, .regular ⟨.polynomial 81,[471, 468, 27],⟨areaIndex (2,4,9),true,(152469/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(152469/500000)⟩, ⟨areaIndex (2,5,9),false,(644693/1000000)⟩, ⟨areaIndex (2,3,6),true,(360769/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(398109/500000)⟩, ⟨areaIndex (2,3,7),false,(143193/1000000)⟩, ⟨areaIndex (2,3,4),true,(91741/250000)⟩,
   ⟨areaIndex (1,2,3),true,(344133/1000000)⟩, ⟨areaIndex (0,7,8),true,(357519/1000000)⟩, ⟨areaIndex (0,5,9),true,(770861/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(175297/250000)⟩, ⟨areaIndex (0,3,9),false,(724267/1000000)⟩, ⟨areaIndex (0,3,9),true,(494401/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 36,[465, 23, 32],⟨areaIndex (3,5,6),true,(425967/1000000)⟩⟩, .regular ⟨.polynomial 37,[466, 32, 458],⟨areaIndex (3,5,7),true,(199421/500000)⟩⟩,
   .regular ⟨.polynomial 71,[380, 26, 458],⟨areaIndex (3,5,9),false,(149307/250000)⟩⟩, .regular ⟨.polynomial 38,[468, 32, 458],⟨areaIndex (3,5,9),true,(494031/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[375, 33, 458],⟨areaIndex (3,7,9),true,(105173/1000000)⟩⟩, .regular ⟨.polynomial 72,[466, 465, 37],⟨areaIndex (4,5,6),true,(153967/500000)⟩⟩,
   .regular ⟨.polynomial 94,[72, 71, 462],⟨areaIndex (4,5,9),false,(20449/40000)⟩⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (3,4,5),false,(101891/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13],⟨areaIndex (2,4,5),false,(158259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[462, 479, 34, 35, 18, 9, 401],⟨areaIndex (4,6,9),true,(47273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[53, 29, 500, 502, 511, 16, 49],⟨areaIndex (1,2,6),true,(35557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[72, 34, 52, 503, 22, 495],⟨areaIndex (0,6,9),true,(221749/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(221749/1000000)⟩, ⟨areaIndex (1,2,6),true,(35557/200000)⟩, ⟨areaIndex (4,6,9),true,(47273/125000)⟩,
   ⟨areaIndex (2,4,5),false,(158259/250000)⟩, ⟨areaIndex (3,4,5),false,(101891/500000)⟩, ⟨areaIndex (4,5,9),false,(20449/40000)⟩,
   ⟨areaIndex (4,5,6),true,(153967/500000)⟩, ⟨areaIndex (3,7,9),true,(105173/1000000)⟩, ⟨areaIndex (3,5,9),true,(494031/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(149307/250000)⟩, ⟨areaIndex (3,5,7),true,(199421/500000)⟩, ⟨areaIndex (3,5,6),true,(425967/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[461, 2, 0, 502, 501, 496],⟨areaIndex (0,6,8),true,(97187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[443, 77, 84, 38, 497, 468, 467],⟨areaIndex (6,8,9),true,(27803/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[69, 468, 499, 21, 23, 428],⟨areaIndex (4,7,9),true,(119733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[459, 10, 493, 495, 512, 507, 3],⟨areaIndex (0,6,7),true,(110101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[456, 33, 488, 490, 30, 511],⟨areaIndex (0,2,7),true,(239277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[457, 34, 489, 491, 23, 56],⟨areaIndex (1,2,7),true,(7917/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[458, 35, 490, 492, 21, 491],⟨areaIndex (2,5,7),true,(76861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[459, 36, 491, 493, 21, 46],⟨areaIndex (2,6,7),true,(71247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[460, 37, 492, 494, 11, 12],⟨areaIndex (4,5,7),false,(99053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[461, 38, 493, 495, 458, 56],⟨areaIndex (4,7,9),false,(203721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[462, 39, 494, 496, 492, 21, 16],⟨areaIndex (5,6,7),true,(215147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[460, 8, 492, 495, 460],⟨areaIndex (2,7,9),false,(25553/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(25553/125000)⟩, ⟨areaIndex (5,6,7),true,(215147/1000000)⟩, ⟨areaIndex (4,7,9),false,(203721/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(99053/250000)⟩, ⟨areaIndex (2,6,7),true,(71247/500000)⟩, ⟨areaIndex (2,5,7),true,(76861/250000)⟩,
   ⟨areaIndex (1,2,7),true,(7917/50000)⟩, ⟨areaIndex (0,2,7),true,(239277/1000000)⟩, ⟨areaIndex (0,6,7),true,(110101/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(119733/1000000)⟩, ⟨areaIndex (6,8,9),true,(27803/100000)⟩, ⟨areaIndex (0,6,8),true,(97187/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[461, 9, 493, 496, 82, 484, 10],⟨areaIndex (6,7,8),true,(2368/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[403, 482, 56, 490, 476, 40],⟨areaIndex (0,3,8),false,(507473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[404, 483, 57, 491, 415, 30],⟨areaIndex (2,3,8),false,(58453/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[405, 484, 58, 492, 32, 18, 499],⟨areaIndex (2,4,8),false,(299907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[406, 485, 59, 493, 30, 498, 8],⟨areaIndex (2,6,8),true,(19279/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[407, 486, 60, 494, 26, 53],⟨areaIndex (3,8,9),false,(406911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[408, 487, 61, 495, 29, 7],⟨areaIndex (5,6,8),true,(15467/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[28, 486, 60, 496, 41, 478],⟨areaIndex (0,8,9),false,(358081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[25, 487, 446, 493, 475, 474],⟨areaIndex (1,8,9),false,(756387/1000000)⟩⟩, .regular ⟨.polynomial 46,[16, 48, 507],⟨areaIndex (0,2,3),true,(245319/500000)⟩⟩,
   .regular ⟨.polynomial 83,[60, 21, 5],⟨areaIndex (0,2,8),true,(427031/1000000)⟩⟩, .regular ⟨.polynomial 91,[47, 65, 500],⟨areaIndex (0,3,5),true,(148489/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(148489/200000)⟩, ⟨areaIndex (0,2,8),true,(427031/1000000)⟩, ⟨areaIndex (0,2,3),true,(245319/500000)⟩,
   ⟨areaIndex (1,8,9),false,(756387/1000000)⟩, ⟨areaIndex (0,8,9),false,(358081/500000)⟩, ⟨areaIndex (5,6,8),true,(15467/125000)⟩,
   ⟨areaIndex (3,8,9),false,(406911/1000000)⟩, ⟨areaIndex (2,6,8),true,(19279/125000)⟩, ⟨areaIndex (2,4,8),false,(299907/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(58453/100000)⟩, ⟨areaIndex (0,3,8),false,(507473/1000000)⟩, ⟨areaIndex (6,7,8),true,(2368/15625)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 74,[528, 23, 59],⟨areaIndex (0,3,8),true,(20061/50000)⟩⟩, .regular ⟨.polynomial 75,[21, 24, 12],⟨areaIndex (0,7,8),true,(8971/25000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 518, 512],⟨areaIndex (1,2,3),true,(17217/50000)⟩⟩, .regular ⟨.polynomial 48,[28, 518, 509],⟨areaIndex (1,2,5),true,(72757/200000)⟩⟩,
   .regular ⟨.polynomial 76,[514, 21, 38],⟨areaIndex (2,3,5),true,(399643/500000)⟩⟩, .regular ⟨.polynomial 49,[515, 21, 59],⟨areaIndex (2,3,6),true,(180923/500000)⟩⟩,
   .regular ⟨.polynomial 51,[507, 65, 11],⟨areaIndex (3,5,6),true,(427769/1000000)⟩⟩, .regular ⟨.polynomial 52,[504, 503, 12],⟨areaIndex (4,5,6),true,(38717/125000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 493, 55, 533, 528],⟨areaIndex (0,3,4),false,(143629/250000)⟩⟩, .regular ⟨.polynomial 55,[537, 529, 56, 32, 19],⟨areaIndex (0,6,9),true,(110933/500000)⟩⟩,
   .regular ⟨.polynomial 56,[536, 530, 535, 0, 495],⟨areaIndex (0,6,8),true,(243/2500)⟩⟩, .regular ⟨.polynomial 5,[13, 519, 542, 521, 487],⟨areaIndex (0,2,7),true,(239319/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(239319/1000000)⟩, ⟨areaIndex (0,6,8),true,(243/2500)⟩, ⟨areaIndex (0,6,9),true,(110933/500000)⟩,
   ⟨areaIndex (0,3,4),false,(143629/250000)⟩, ⟨areaIndex (4,5,6),true,(38717/125000)⟩, ⟨areaIndex (3,5,6),true,(427769/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(180923/500000)⟩, ⟨areaIndex (2,3,5),true,(399643/500000)⟩, ⟨areaIndex (1,2,5),true,(72757/200000)⟩,
   ⟨areaIndex (1,2,3),true,(17217/50000)⟩, ⟨areaIndex (0,7,8),true,(8971/25000)⟩, ⟨areaIndex (0,3,8),true,(20061/50000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 6,[9, 521, 8, 53, 437],⟨areaIndex (1,2,4),true,(184229/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 521, 0, 523, 489],⟨areaIndex (1,2,7),true,(158909/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 522, 524, 523, 490],⟨areaIndex (2,5,7),true,(9629/31250)⟩⟩, .regular ⟨.polynomial 10,[9, 523, 525, 78, 491],⟨areaIndex (2,6,7),true,(71367/500000)⟩⟩,
   .regular ⟨.polynomial 13,[500, 49, 60, 517, 16],⟨areaIndex (5,8,9),false,(33579/200000)⟩⟩, .regular ⟨.polynomial 58,[523, 445, 69, 9, 44],⟨areaIndex (5,6,9),true,(308883/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 511, 519, 31, 432],⟨areaIndex (5,6,8),true,(31021/250000)⟩⟩, .regular ⟨.polynomial 60,[18, 512, 17, 520, 503],⟨areaIndex (3,7,8),true,(215009/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 511, 540, 521, 26],⟨areaIndex (0,5,8),true,(250313/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 512, 541, 522, 505],⟨areaIndex (3,8,9),true,(15491/50000)⟩⟩,
   .regular ⟨.polynomial 77,[67, 512, 543, 472, 26],⟨areaIndex (4,7,9),true,(23993/200000)⟩⟩, .regular ⟨.polynomial 19,[532, 551, 15, 25, 529, 72, 510],⟨areaIndex (2,4,6),true,(56137/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(56137/200000)⟩, ⟨areaIndex (4,7,9),true,(23993/200000)⟩, ⟨areaIndex (3,8,9),true,(15491/50000)⟩,
   ⟨areaIndex (0,5,8),true,(250313/1000000)⟩, ⟨areaIndex (3,7,8),true,(215009/1000000)⟩, ⟨areaIndex (5,6,8),true,(31021/250000)⟩,
   ⟨areaIndex (5,6,9),true,(308883/1000000)⟩, ⟨areaIndex (5,8,9),false,(33579/200000)⟩, ⟨areaIndex (2,6,7),true,(71367/500000)⟩,
   ⟨areaIndex (2,5,7),true,(9629/31250)⟩, ⟨areaIndex (1,2,7),true,(158909/1000000)⟩, ⟨areaIndex (1,2,4),true,(184229/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 85,[21, 85, 19, 557, 20, 552, 505],⟨areaIndex (0,2,6),true,(35397/200000)⟩⟩, .regular ⟨.polynomial 86,[20, 14, 526, 0, 82, 553, 34],⟨areaIndex (0,5,6),true,(39253/200000)⟩⟩,
   .regular ⟨.polynomial 62,[440, 499, 518, 67, 58, 534, 535],⟨areaIndex (3,7,9),false,(207497/1000000)⟩⟩, .regular ⟨.polynomial 63,[82, 84, 523, 22, 529, 533, 54],⟨areaIndex (3,6,8),true,(215597/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[36, 515, 559, 529, 29, 532, 23],⟨areaIndex (0,4,8),false,(105649/500000)⟩⟩, .regular ⟨.polynomial 78,[70, 522, 537, 530, 539, 526, 494],⟨areaIndex (2,5,8),true,(22247/100000)⟩⟩,
   .regular ⟨.polynomial 64,[566, 522, 546, 74, 447, 62, 508],⟨areaIndex (0,3,7),true,(15877/100000)⟩⟩, .regular ⟨.polynomial 79,[80, 13, 557, 63, 559, 459, 514],⟨areaIndex (3,4,6),true,(15413/62500)⟩⟩,
   .regular ⟨.polynomial 65,[560, 524, 52, 64, 1, 14, 515],⟨areaIndex (3,6,7),true,(127907/1000000)⟩⟩, .regular ⟨.polynomial 66,[74, 525, 541, 65, 543, 461, 70],⟨areaIndex (3,4,7),true,(183149/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[75, 526, 542, 66, 544, 462, 499],⟨areaIndex (2,5,9),true,(1277/2500)⟩⟩, .regular ⟨.polynomial 25,[571, 525, 551, 555, 452, 13, 38],⟨areaIndex (0,3,7),true,(39749/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(39749/250000)⟩, ⟨areaIndex (2,5,9),true,(1277/2500)⟩, ⟨areaIndex (3,4,7),true,(183149/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(127907/1000000)⟩, ⟨areaIndex (3,4,6),true,(15413/62500)⟩, ⟨areaIndex (0,3,7),true,(15877/100000)⟩,
   ⟨areaIndex (2,5,8),true,(22247/100000)⟩, ⟨areaIndex (0,4,8),false,(105649/500000)⟩, ⟨areaIndex (3,6,8),true,(215597/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(207497/1000000)⟩, ⟨areaIndex (0,5,6),true,(39253/200000)⟩, ⟨areaIndex (0,2,6),true,(35397/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 27,[24, 0, 546],⟨areaIndex (0,2,3),true,(98263/200000)⟩⟩, .regular ⟨.polynomial 28,[565, 563, 5],⟨areaIndex (0,3,4),true,(13519/31250)⟩⟩,
   .regular ⟨.polynomial 88,[566, 27, 10],⟨areaIndex (0,3,8),true,(405797/1000000)⟩⟩, .regular ⟨.polynomial 30,[49, 559, 17],⟨areaIndex (0,3,9),true,(496347/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[1, 44, 46],⟨areaIndex (0,3,9),false,(179319/250000)⟩⟩, .regular ⟨.polynomial 89,[12, 561, 491],⟨areaIndex (0,4,9),true,(176333/250000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 562, 25],⟨areaIndex (0,5,9),true,(388209/500000)⟩⟩, .regular ⟨.polynomial 90,[63, 32, 54],⟨areaIndex (0,7,8),true,(358853/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 560, 554],⟨areaIndex (1,2,3),true,(344909/1000000)⟩⟩, .regular ⟨.polynomial 33,[555, 553, 11],⟨areaIndex (2,3,4),true,(369149/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[522, 554, 12],⟨areaIndex (2,3,7),false,(8813/62500)⟩⟩, .regular ⟨.polynomial 69,[557, 32, 81],⟨areaIndex (2,3,5),true,(79997/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(79997/100000)⟩, ⟨areaIndex (2,3,7),false,(8813/62500)⟩, ⟨areaIndex (2,3,4),true,(369149/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(344909/1000000)⟩, ⟨areaIndex (0,7,8),true,(358853/1000000)⟩, ⟨areaIndex (0,5,9),true,(388209/500000)⟩,
   ⟨areaIndex (0,4,9),true,(176333/250000)⟩, ⟨areaIndex (0,3,9),false,(179319/250000)⟩, ⟨areaIndex (0,3,9),true,(496347/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(405797/1000000)⟩, ⟨areaIndex (0,3,4),true,(13519/31250)⟩, ⟨areaIndex (0,2,3),true,(98263/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 34,[558, 32, 15],⟨areaIndex (2,3,6),true,(363641/1000000)⟩⟩, .regular ⟨.polynomial 82,[559, 61, 22],⟨areaIndex (2,3,9),false,(318921/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[77, 523, 478],⟨areaIndex (2,5,9),false,(641563/1000000)⟩⟩, .regular ⟨.polynomial 81,[559, 556, 28],⟨areaIndex (2,4,9),true,(61193/200000)⟩⟩,
   .regular ⟨.polynomial 36,[553, 24, 33],⟨areaIndex (3,5,6),true,(432681/1000000)⟩⟩, .regular ⟨.polynomial 37,[554, 33, 546],⟨areaIndex (3,5,7),true,(401009/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[468, 27, 546],⟨areaIndex (3,5,9),false,(119271/200000)⟩⟩, .regular ⟨.polynomial 38,[556, 33, 546],⟨areaIndex (3,5,9),true,(24791/50000)⟩⟩,
   .regular ⟨.polynomial 93,[463, 34, 546],⟨areaIndex (3,7,9),true,(53481/500000)⟩⟩, .regular ⟨.polynomial 72,[554, 553, 38],⟨areaIndex (4,5,6),true,(77521/250000)⟩⟩,
   .regular ⟨.polynomial 94,[73, 72, 550],⟨areaIndex (4,5,9),false,(506933/1000000)⟩⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (3,4,5),false,(20003/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(20003/100000)⟩, ⟨areaIndex (4,5,9),false,(506933/1000000)⟩, ⟨areaIndex (4,5,6),true,(77521/250000)⟩,
   ⟨areaIndex (3,7,9),true,(53481/500000)⟩, ⟨areaIndex (3,5,9),true,(24791/50000)⟩, ⟨areaIndex (3,5,9),false,(119271/200000)⟩,
   ⟨areaIndex (3,5,7),true,(401009/1000000)⟩, ⟨areaIndex (3,5,6),true,(432681/1000000)⟩, ⟨areaIndex (2,4,9),true,(61193/200000)⟩,
   ⟨areaIndex (2,5,9),false,(641563/1000000)⟩, ⟨areaIndex (2,3,9),false,(318921/1000000)⟩, ⟨areaIndex (2,3,6),true,(363641/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 43,[14],⟨areaIndex (2,4,5),false,(630851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[550, 567, 35, 36, 19, 9, 489],⟨areaIndex (4,6,9),true,(47443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[53, 30, 588, 590, 599, 17, 49],⟨areaIndex (1,2,6),true,(178367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[73, 35, 52, 591, 23, 583],⟨areaIndex (0,6,9),true,(55563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[549, 2, 0, 590, 589, 584],⟨areaIndex (0,6,8),true,(97241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[531, 78, 85, 39, 585, 556, 555],⟨areaIndex (6,8,9),true,(280317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[70, 556, 587, 22, 24, 516],⟨areaIndex (4,7,9),true,(15063/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[547, 10, 581, 583, 600, 595, 3],⟨areaIndex (0,6,7),true,(13771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[544, 34, 576, 578, 31, 599],⟨areaIndex (0,2,7),true,(23947/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[545, 35, 577, 579, 24, 56],⟨areaIndex (1,2,7),true,(39759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[546, 36, 578, 580, 22, 579],⟨areaIndex (2,5,7),true,(308281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[547, 37, 579, 581, 22, 47],⟨areaIndex (2,6,7),true,(35911/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(35911/250000)⟩, ⟨areaIndex (2,5,7),true,(308281/1000000)⟩, ⟨areaIndex (1,2,7),true,(39759/250000)⟩,
   ⟨areaIndex (0,2,7),true,(23947/100000)⟩, ⟨areaIndex (0,6,7),true,(13771/125000)⟩, ⟨areaIndex (4,7,9),true,(15063/125000)⟩,
   ⟨areaIndex (6,8,9),true,(280317/1000000)⟩, ⟨areaIndex (0,6,8),true,(97241/1000000)⟩, ⟨areaIndex (0,6,9),true,(55563/250000)⟩,
   ⟨areaIndex (1,2,6),true,(178367/1000000)⟩, ⟨areaIndex (4,6,9),true,(47443/125000)⟩, ⟨areaIndex (2,4,5),false,(630851/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[548, 38, 580, 582, 578, 19, 14],⟨areaIndex (5,6,7),true,(217123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[546, 6, 578, 581, 80, 569, 7],⟨areaIndex (6,7,8),true,(2382/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[488, 567, 54, 575, 561, 38],⟨areaIndex (0,3,8),false,(10147/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[489, 568, 55, 576, 500, 28],⟨areaIndex (2,3,8),false,(146027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[490, 569, 56, 577, 30, 15, 584],⟨areaIndex (2,4,8),false,(298143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[491, 570, 57, 578, 28, 583, 5],⟨areaIndex (2,6,8),true,(2422/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[492, 571, 58, 579, 23, 51],⟨areaIndex (3,8,9),false,(406207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[493, 572, 59, 580, 26, 6],⟨areaIndex (5,6,8),true,(62707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[25, 571, 58, 581, 39, 563],⟨areaIndex (0,8,9),false,(714837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[22, 572, 531, 578, 560, 559],⟨areaIndex (1,8,9),false,(377373/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 46, 592],⟨areaIndex (0,2,3),true,(245733/500000)⟩⟩, .regular ⟨.polynomial 83,[58, 18, 5],⟨areaIndex (0,2,8),true,(214617/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(214617/500000)⟩, ⟨areaIndex (0,2,3),true,(245733/500000)⟩, ⟨areaIndex (1,8,9),false,(377373/500000)⟩,
   ⟨areaIndex (0,8,9),false,(714837/1000000)⟩, ⟨areaIndex (5,6,8),true,(62707/500000)⟩, ⟨areaIndex (3,8,9),false,(406207/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(2422/15625)⟩, ⟨areaIndex (2,4,8),false,(298143/1000000)⟩, ⟨areaIndex (2,3,8),false,(146027/250000)⟩,
   ⟨areaIndex (0,3,8),false,(10147/20000)⟩, ⟨areaIndex (6,7,8),true,(2382/15625)⟩, ⟨areaIndex (5,6,7),true,(217123/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 91,[45, 63, 585],⟨areaIndex (0,3,5),true,(74911/100000)⟩⟩, .regular ⟨.polynomial 74,[613, 20, 57],⟨areaIndex (0,3,8),true,(202919/500000)⟩⟩,
   .regular ⟨.polynomial 75,[18, 21, 12],⟨areaIndex (0,7,8),true,(359857/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 603, 597],⟨areaIndex (1,2,3),true,(86259/250000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 603, 594],⟨areaIndex (1,2,5),true,(364367/1000000)⟩⟩, .regular ⟨.polynomial 76,[599, 18, 35],⟨areaIndex (2,3,5),true,(80229/100000)⟩⟩,
   .regular ⟨.polynomial 49,[600, 18, 57],⟨areaIndex (2,3,6),true,(364551/1000000)⟩⟩, .regular ⟨.polynomial 51,[592, 63, 11],⟨areaIndex (3,5,6),true,(434011/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[589, 588, 12],⟨areaIndex (4,5,6),true,(155707/500000)⟩⟩, .regular ⟨.polynomial 54,[18, 578, 53, 618, 613],⟨areaIndex (0,3,4),false,(5741/10000)⟩⟩,
   .regular ⟨.polynomial 55,[622, 614, 54, 29, 19],⟨areaIndex (0,6,9),true,(111173/500000)⟩⟩, .regular ⟨.polynomial 56,[621, 615, 620, 0, 580],⟨areaIndex (0,6,8),true,(97251/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(97251/1000000)⟩, ⟨areaIndex (0,6,9),true,(111173/500000)⟩, ⟨areaIndex (0,3,4),false,(5741/10000)⟩,
   ⟨areaIndex (4,5,6),true,(155707/500000)⟩, ⟨areaIndex (3,5,6),true,(434011/1000000)⟩, ⟨areaIndex (2,3,6),true,(364551/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(80229/100000)⟩, ⟨areaIndex (1,2,5),true,(364367/1000000)⟩, ⟨areaIndex (1,2,3),true,(86259/250000)⟩,
   ⟨areaIndex (0,7,8),true,(359857/1000000)⟩, ⟨areaIndex (0,3,8),true,(202919/500000)⟩, ⟨areaIndex (0,3,5),true,(74911/100000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 5,[13, 604, 627, 606, 572],⟨areaIndex (0,2,7),true,(14969/62500)⟩⟩, .regular ⟨.polynomial 6,[9, 606, 8, 51, 522],⟨areaIndex (1,2,4),true,(370019/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 606, 0, 608, 574],⟨areaIndex (1,2,7),true,(39853/250000)⟩⟩, .regular ⟨.polynomial 9,[9, 607, 609, 608, 575],⟨areaIndex (2,5,7),true,(154399/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 608, 610, 76, 576],⟨areaIndex (2,6,7),true,(143847/1000000)⟩⟩, .regular ⟨.polynomial 84,[55, 45, 51, 41, 526],⟨areaIndex (3,4,9),true,(131463/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[586, 47, 59, 603, 17],⟨areaIndex (5,8,9),false,(10333/62500)⟩⟩, .regular ⟨.polynomial 58,[609, 531, 68, 10, 42],⟨areaIndex (5,6,9),true,(39049/125000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 597, 605, 31, 518],⟨areaIndex (5,6,8),true,(12567/100000)⟩⟩, .regular ⟨.polynomial 60,[19, 598, 18, 606, 589],⟨areaIndex (3,7,8),true,(216603/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 597, 626, 607, 27],⟨areaIndex (0,5,8),true,(62951/250000)⟩⟩, .regular ⟨.polynomial 16,[21, 598, 627, 608, 591],⟨areaIndex (3,8,9),true,(311127/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(311127/1000000)⟩, ⟨areaIndex (0,5,8),true,(62951/250000)⟩, ⟨areaIndex (3,7,8),true,(216603/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(12567/100000)⟩, ⟨areaIndex (5,6,9),true,(39049/125000)⟩, ⟨areaIndex (5,8,9),false,(10333/62500)⟩,
   ⟨areaIndex (3,4,9),true,(131463/1000000)⟩, ⟨areaIndex (2,6,7),true,(143847/1000000)⟩, ⟨areaIndex (2,5,7),true,(154399/500000)⟩,
   ⟨areaIndex (1,2,7),true,(39853/250000)⟩, ⟨areaIndex (1,2,4),true,(370019/1000000)⟩, ⟨areaIndex (0,2,7),true,(14969/62500)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 77,[66, 598, 629, 558, 27],⟨areaIndex (4,7,9),true,(120727/1000000)⟩⟩, .regular ⟨.polynomial 19,[618, 637, 16, 26, 615, 71, 596],⟨areaIndex (2,4,6),true,(11297/40000)⟩⟩,
   .regular ⟨.polynomial 85,[22, 84, 20, 643, 21, 638, 591],⟨areaIndex (0,2,6),true,(88987/500000)⟩⟩, .regular ⟨.polynomial 86,[21, 15, 612, 0, 81, 639, 35],⟨areaIndex (0,5,6),true,(98667/500000)⟩⟩,
   .regular ⟨.polynomial 62,[526, 585, 604, 66, 56, 620, 621],⟨areaIndex (3,7,9),false,(206863/1000000)⟩⟩, .regular ⟨.polynomial 63,[81, 83, 609, 23, 615, 619, 52],⟨areaIndex (3,6,8),true,(4379/20000)⟩⟩,
   .regular ⟨.polynomial 87,[37, 601, 645, 615, 30, 618, 24],⟨areaIndex (0,4,8),false,(8333/40000)⟩⟩, .regular ⟨.polynomial 78,[69, 608, 623, 616, 625, 612, 580],⟨areaIndex (2,5,8),true,(223349/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[652, 608, 632, 73, 533, 60, 594],⟨areaIndex (0,3,7),true,(159553/1000000)⟩⟩, .regular ⟨.polynomial 79,[79, 13, 643, 61, 645, 545, 600],⟨areaIndex (3,4,6),true,(25021/100000)⟩⟩,
   .regular ⟨.polynomial 65,[646, 610, 50, 62, 1, 14, 601],⟨areaIndex (3,6,7),true,(32271/250000)⟩⟩, .regular ⟨.polynomial 66,[73, 611, 627, 63, 629, 547, 68],⟨areaIndex (3,4,7),true,(92309/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(92309/500000)⟩, ⟨areaIndex (3,6,7),true,(32271/250000)⟩, ⟨areaIndex (3,4,6),true,(25021/100000)⟩,
   ⟨areaIndex (0,3,7),true,(159553/1000000)⟩, ⟨areaIndex (2,5,8),true,(223349/1000000)⟩, ⟨areaIndex (0,4,8),false,(8333/40000)⟩,
   ⟨areaIndex (3,6,8),true,(4379/20000)⟩, ⟨areaIndex (3,7,9),false,(206863/1000000)⟩, ⟨areaIndex (0,5,6),true,(98667/500000)⟩,
   ⟨areaIndex (0,2,6),true,(88987/500000)⟩, ⟨areaIndex (2,4,6),true,(11297/40000)⟩, ⟨areaIndex (4,7,9),true,(120727/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 66,[74, 612, 628, 64, 630, 548, 585],⟨areaIndex (2,5,9),true,(512399/1000000)⟩⟩, .regular ⟨.polynomial 25,[657, 611, 637, 641, 538, 13, 39],⟨areaIndex (0,3,7),true,(79781/500000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 0, 632],⟨areaIndex (0,2,3),true,(246033/500000)⟩⟩, .regular ⟨.polynomial 28,[651, 649, 5],⟨areaIndex (0,3,4),true,(43621/100000)⟩⟩,
   .regular ⟨.polynomial 88,[652, 28, 10],⟨areaIndex (0,3,8),true,(409201/1000000)⟩⟩, .regular ⟨.polynomial 30,[50, 645, 17],⟨areaIndex (0,3,9),true,(497777/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[1, 45, 47],⟨areaIndex (0,3,9),false,(711843/1000000)⟩⟩, .regular ⟨.polynomial 89,[12, 647, 577],⟨areaIndex (0,4,9),true,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 648, 25],⟨areaIndex (0,5,9),true,(195119/250000)⟩⟩, .regular ⟨.polynomial 90,[61, 33, 55],⟨areaIndex (0,7,8),true,(359867/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 646, 640],⟨areaIndex (1,2,3),true,(86353/250000)⟩⟩, .regular ⟨.polynomial 33,[641, 639, 11],⟨areaIndex (2,3,4),true,(185309/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(185309/500000)⟩, ⟨areaIndex (1,2,3),true,(86353/250000)⟩, ⟨areaIndex (0,7,8),true,(359867/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(195119/250000)⟩, ⟨areaIndex (0,4,9),true,(141661/200000)⟩, ⟨areaIndex (0,3,9),false,(711843/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(497777/1000000)⟩, ⟨areaIndex (0,3,8),true,(409201/1000000)⟩, ⟨areaIndex (0,3,4),true,(43621/100000)⟩,
   ⟨areaIndex (0,2,3),true,(246033/500000)⟩, ⟨areaIndex (0,3,7),true,(79781/500000)⟩, ⟨areaIndex (2,5,9),true,(512399/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 33,[608, 640, 12],⟨areaIndex (2,3,7),false,(139539/1000000)⟩⟩, .regular ⟨.polynomial 69,[643, 33, 79],⟨areaIndex (2,3,5),true,(802807/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[644, 33, 15],⟨areaIndex (2,3,6),true,(365931/1000000)⟩⟩, .regular ⟨.polynomial 70,[74, 608, 563],⟨areaIndex (2,5,9),false,(319689/500000)⟩⟩,
   .regular ⟨.polynomial 81,[644, 641, 27],⟨areaIndex (2,4,9),true,(306727/1000000)⟩⟩, .regular ⟨.polynomial 36,[638, 23, 32],⟨areaIndex (3,5,6),true,(21881/50000)⟩⟩,
   .regular ⟨.polynomial 37,[639, 32, 631],⟨areaIndex (3,5,7),true,(402603/1000000)⟩⟩, .regular ⟨.polynomial 71,[553, 26, 631],⟨areaIndex (3,5,9),false,(595721/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[641, 32, 631],⟨areaIndex (3,5,9),true,(497127/1000000)⟩⟩, .regular ⟨.polynomial 93,[548, 33, 631],⟨areaIndex (3,7,9),true,(108269/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[639, 638, 37],⟨areaIndex (4,5,6),true,(31167/100000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (3,4,5),false,(197193/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(197193/1000000)⟩, ⟨areaIndex (4,5,6),true,(31167/100000)⟩, ⟨areaIndex (3,7,9),true,(108269/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(497127/1000000)⟩, ⟨areaIndex (3,5,9),false,(595721/1000000)⟩, ⟨areaIndex (3,5,7),true,(402603/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(21881/50000)⟩, ⟨areaIndex (2,4,9),true,(306727/1000000)⟩, ⟨areaIndex (2,5,9),false,(319689/500000)⟩,
   ⟨areaIndex (2,3,6),true,(365931/1000000)⟩, ⟨areaIndex (2,3,5),true,(802807/1000000)⟩, ⟨areaIndex (2,3,7),false,(139539/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 43,[12],⟨areaIndex (2,4,5),false,(314691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[634, 651, 33, 34, 17, 8, 573],⟨areaIndex (4,6,9),true,(76107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[52, 28, 672, 674, 683, 15, 48],⟨areaIndex (1,2,6),true,(178763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[72, 33, 51, 675, 21, 667],⟨areaIndex (0,6,9),true,(222629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[633, 2, 0, 674, 673, 668],⟨areaIndex (0,6,8),true,(97281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[615, 76, 81, 37, 669, 640, 639],⟨areaIndex (6,8,9),true,(141019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[69, 640, 671, 20, 22, 600],⟨areaIndex (4,7,9),true,(60557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[631, 9, 665, 667, 684, 679, 3],⟨areaIndex (0,6,7),true,(55109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[628, 32, 660, 662, 29, 683],⟨areaIndex (0,2,7),true,(239637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[629, 33, 661, 663, 22, 55],⟨areaIndex (1,2,7),true,(19937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[630, 34, 662, 664, 20, 663],⟨areaIndex (2,5,7),true,(308913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[631, 35, 663, 665, 20, 45],⟨areaIndex (2,6,7),true,(144543/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(144543/1000000)⟩, ⟨areaIndex (2,5,7),true,(308913/1000000)⟩, ⟨areaIndex (1,2,7),true,(19937/125000)⟩,
   ⟨areaIndex (0,2,7),true,(239637/1000000)⟩, ⟨areaIndex (0,6,7),true,(55109/500000)⟩, ⟨areaIndex (4,7,9),true,(60557/500000)⟩,
   ⟨areaIndex (6,8,9),true,(141019/500000)⟩, ⟨areaIndex (0,6,8),true,(97281/1000000)⟩, ⟨areaIndex (0,6,9),true,(222629/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(178763/1000000)⟩, ⟨areaIndex (4,6,9),true,(76107/200000)⟩, ⟨areaIndex (2,4,5),false,(314691/500000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[632, 36, 664, 666, 11, 12],⟨areaIndex (4,5,7),false,(196359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[633, 37, 665, 667, 630, 55],⟨areaIndex (4,7,9),false,(201849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[634, 38, 666, 668, 664, 20, 15],⟨areaIndex (5,6,7),true,(109289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[632, 8, 664, 667, 81, 655, 9],⟨areaIndex (6,7,8),true,(76573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[574, 653, 54, 661, 647, 38],⟨areaIndex (0,3,8),false,(507241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[575, 654, 55, 662, 586, 28],⟨areaIndex (2,3,8),false,(23353/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[576, 655, 56, 663, 30, 17, 670],⟨areaIndex (2,4,8),false,(148479/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[577, 656, 57, 664, 28, 669, 7],⟨areaIndex (2,6,8),true,(19453/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[578, 657, 58, 665, 24, 51],⟨areaIndex (3,8,9),false,(81139/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[579, 658, 59, 666, 27, 6],⟨areaIndex (5,6,8),true,(15831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[26, 657, 58, 667, 39, 649],⟨areaIndex (0,8,9),false,(713817/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 45, 677],⟨areaIndex (0,2,3),true,(492199/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(492199/1000000)⟩, ⟨areaIndex (0,8,9),false,(713817/1000000)⟩, ⟨areaIndex (5,6,8),true,(15831/125000)⟩,
   ⟨areaIndex (3,8,9),false,(81139/200000)⟩, ⟨areaIndex (2,6,8),true,(19453/125000)⟩, ⟨areaIndex (2,4,8),false,(148479/500000)⟩,
   ⟨areaIndex (2,3,8),false,(23353/40000)⟩, ⟨areaIndex (0,3,8),false,(507241/1000000)⟩, ⟨areaIndex (6,7,8),true,(76573/500000)⟩,
   ⟨areaIndex (5,6,7),true,(109289/500000)⟩, ⟨areaIndex (4,7,9),false,(201849/1000000)⟩, ⟨areaIndex (4,5,7),false,(196359/500000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 83,[57, 19, 4],⟨areaIndex (0,2,8),true,(430879/1000000)⟩⟩, .regular ⟨.polynomial 91,[44, 62, 670],⟨areaIndex (0,3,5),true,(150801/200000)⟩⟩,
   .regular ⟨.polynomial 74,[698, 21, 56],⟨areaIndex (0,3,8),true,(409231/1000000)⟩⟩, .regular ⟨.polynomial 75,[19, 22, 11],⟨areaIndex (0,7,8),true,(72129/200000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 688, 682],⟨areaIndex (1,2,3),true,(43187/125000)⟩⟩, .regular ⟨.polynomial 48,[26, 688, 679],⟨areaIndex (1,2,5),true,(364763/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[684, 19, 35],⟨areaIndex (2,3,5),true,(201129/250000)⟩⟩, .regular ⟨.polynomial 49,[685, 19, 56],⟨areaIndex (2,3,6),true,(366627/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[677, 62, 10],⟨areaIndex (3,5,6),true,(219299/500000)⟩⟩, .regular ⟨.polynomial 52,[674, 673, 11],⟨areaIndex (4,5,6),true,(39081/125000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 663, 52, 703, 698],⟨areaIndex (0,3,4),false,(573771/1000000)⟩⟩, .regular ⟨.polynomial 55,[707, 699, 53, 30, 18],⟨areaIndex (0,6,9),true,(222707/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(222707/1000000)⟩, ⟨areaIndex (0,3,4),false,(573771/1000000)⟩, ⟨areaIndex (4,5,6),true,(39081/125000)⟩,
   ⟨areaIndex (3,5,6),true,(219299/500000)⟩, ⟨areaIndex (2,3,6),true,(366627/1000000)⟩, ⟨areaIndex (2,3,5),true,(201129/250000)⟩,
   ⟨areaIndex (1,2,5),true,(364763/1000000)⟩, ⟨areaIndex (1,2,3),true,(43187/125000)⟩, ⟨areaIndex (0,7,8),true,(72129/200000)⟩,
   ⟨areaIndex (0,3,8),true,(409231/1000000)⟩, ⟨areaIndex (0,3,5),true,(150801/200000)⟩, ⟨areaIndex (0,2,8),true,(430879/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 56,[706, 700, 705, 0, 665],⟨areaIndex (0,6,8),true,(97289/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 689, 712, 691, 657],⟨areaIndex (0,2,7),true,(239667/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 691, 8, 50, 607],⟨areaIndex (1,2,4),true,(371067/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 691, 0, 693, 659],⟨areaIndex (1,2,7),true,(39937/250000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 692, 694, 693, 660],⟨areaIndex (2,5,7),true,(154647/500000)⟩⟩, .regular ⟨.polynomial 10,[9, 693, 695, 75, 661],⟨areaIndex (2,6,7),true,(72349/500000)⟩⟩,
   .regular ⟨.polynomial 13,[670, 46, 57, 687, 16],⟨areaIndex (5,8,9),false,(81739/500000)⟩⟩, .regular ⟨.polynomial 58,[693, 615, 66, 9, 42],⟨areaIndex (5,6,9),true,(314917/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 681, 689, 29, 602],⟨areaIndex (5,6,8),true,(31709/250000)⟩⟩, .regular ⟨.polynomial 60,[18, 682, 17, 690, 673],⟨areaIndex (3,7,8),true,(108893/500000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 681, 710, 691, 25],⟨areaIndex (0,5,8),true,(2529/10000)⟩⟩, .regular ⟨.polynomial 16,[20, 682, 711, 692, 675],⟨areaIndex (3,8,9),true,(156043/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(156043/500000)⟩, ⟨areaIndex (0,5,8),true,(2529/10000)⟩, ⟨areaIndex (3,7,8),true,(108893/500000)⟩,
   ⟨areaIndex (5,6,8),true,(31709/250000)⟩, ⟨areaIndex (5,6,9),true,(314917/1000000)⟩, ⟨areaIndex (5,8,9),false,(81739/500000)⟩,
   ⟨areaIndex (2,6,7),true,(72349/500000)⟩, ⟨areaIndex (2,5,7),true,(154647/500000)⟩, ⟨areaIndex (1,2,7),true,(39937/250000)⟩,
   ⟨areaIndex (1,2,4),true,(371067/1000000)⟩, ⟨areaIndex (0,2,7),true,(239667/1000000)⟩, ⟨areaIndex (0,6,8),true,(97289/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 77,[64, 682, 713, 642, 25],⟨areaIndex (4,7,9),true,(121287/1000000)⟩⟩, .regular ⟨.polynomial 19,[702, 721, 15, 25, 699, 69, 680],⟨areaIndex (2,4,6),true,(283761/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[21, 82, 19, 727, 20, 722, 675],⟨areaIndex (0,2,6),true,(44671/250000)⟩⟩, .regular ⟨.polynomial 86,[20, 14, 696, 0, 79, 723, 33],⟨areaIndex (0,5,6),true,(99053/500000)⟩⟩,
   .regular ⟨.polynomial 62,[610, 669, 688, 64, 55, 704, 705],⟨areaIndex (3,7,9),false,(10321/50000)⟩⟩, .regular ⟨.polynomial 63,[79, 81, 693, 22, 699, 703, 52],⟨areaIndex (3,6,8),true,(55353/250000)⟩⟩,
   .regular ⟨.polynomial 87,[35, 685, 729, 699, 29, 702, 23],⟨areaIndex (0,4,8),false,(206267/1000000)⟩⟩, .regular ⟨.polynomial 78,[67, 692, 707, 700, 709, 696, 664],⟨areaIndex (2,5,8),true,(11197/50000)⟩⟩,
   .regular ⟨.polynomial 64,[736, 692, 716, 71, 617, 59, 678],⟨areaIndex (0,3,7),true,(80063/500000)⟩⟩, .regular ⟨.polynomial 79,[77, 13, 727, 60, 729, 629, 684],⟨areaIndex (3,4,6),true,(25289/100000)⟩⟩,
   .regular ⟨.polynomial 65,[730, 694, 50, 61, 1, 14, 685],⟨areaIndex (3,6,7),true,(129943/1000000)⟩⟩, .regular ⟨.polynomial 66,[71, 695, 711, 62, 713, 631, 67],⟨areaIndex (3,4,7),true,(185653/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(185653/1000000)⟩, ⟨areaIndex (3,6,7),true,(129943/1000000)⟩, ⟨areaIndex (3,4,6),true,(25289/100000)⟩,
   ⟨areaIndex (0,3,7),true,(80063/500000)⟩, ⟨areaIndex (2,5,8),true,(11197/50000)⟩, ⟨areaIndex (0,4,8),false,(206267/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(55353/250000)⟩, ⟨areaIndex (3,7,9),false,(10321/50000)⟩, ⟨areaIndex (0,5,6),true,(99053/500000)⟩,
   ⟨areaIndex (0,2,6),true,(44671/250000)⟩, ⟨areaIndex (2,4,6),true,(283761/1000000)⟩, ⟨areaIndex (4,7,9),true,(121287/1000000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 66,[72, 696, 712, 63, 714, 632, 669],⟨areaIndex (2,5,9),true,(128379/250000)⟩⟩, .regular ⟨.polynomial 27,[23, 4, 715],⟨areaIndex (0,2,3),true,(492793/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[734, 732, 4],⟨areaIndex (0,3,4),true,(43889/100000)⟩⟩, .regular ⟨.polynomial 88,[735, 26, 9],⟨areaIndex (0,3,8),true,(411701/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[47, 728, 16],⟨areaIndex (0,3,9),true,(99769/200000)⟩⟩, .regular ⟨.polynomial 92,[1, 42, 44],⟨areaIndex (0,3,9),false,(707811/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[11, 730, 660],⟨areaIndex (0,4,9),true,(710363/1000000)⟩⟩, .regular ⟨.polynomial 80,[20, 731, 24],⟨areaIndex (0,5,9),true,(391711/500000)⟩⟩,
   .regular ⟨.polynomial 90,[60, 31, 52],⟨areaIndex (0,7,8),true,(360653/1000000)⟩⟩, .regular ⟨.polynomial 32,[29, 729, 723],⟨areaIndex (1,2,3),true,(86437/250000)⟩⟩,
   .regular ⟨.polynomial 33,[724, 722, 10],⟨areaIndex (2,3,4),true,(371653/1000000)⟩⟩, .regular ⟨.polynomial 33,[691, 723, 11],⟨areaIndex (2,3,7),false,(17313/125000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(17313/125000)⟩, ⟨areaIndex (2,3,4),true,(371653/1000000)⟩, ⟨areaIndex (1,2,3),true,(86437/250000)⟩,
   ⟨areaIndex (0,7,8),true,(360653/1000000)⟩, ⟨areaIndex (0,5,9),true,(391711/500000)⟩, ⟨areaIndex (0,4,9),true,(710363/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(707811/1000000)⟩, ⟨areaIndex (0,3,9),true,(99769/200000)⟩, ⟨areaIndex (0,3,8),true,(411701/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(43889/100000)⟩, ⟨areaIndex (0,2,3),true,(492793/1000000)⟩, ⟨areaIndex (2,5,9),true,(128379/250000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 69,[726, 31, 77],⟨areaIndex (2,3,5),true,(804897/1000000)⟩⟩, .regular ⟨.polynomial 34,[727, 31, 14],⟨areaIndex (2,3,6),true,(367641/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[73, 691, 646],⟨areaIndex (2,5,9),false,(637909/1000000)⟩⟩, .regular ⟨.polynomial 81,[727, 724, 26],⟨areaIndex (2,4,9),true,(307287/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[721, 22, 31],⟨areaIndex (3,5,6),true,(13789/31250)⟩⟩, .regular ⟨.polynomial 37,[722, 31, 714],⟨areaIndex (3,5,7),true,(201893/500000)⟩⟩,
   .regular ⟨.polynomial 71,[636, 25, 714],⟨areaIndex (3,5,9),false,(297639/500000)⟩⟩, .regular ⟨.polynomial 38,[724, 31, 714],⟨areaIndex (3,5,9),true,(249043/500000)⟩⟩,
   .regular ⟨.polynomial 93,[631, 32, 714],⟨areaIndex (3,7,9),true,(27307/250000)⟩⟩, .regular ⟨.polynomial 72,[722, 721, 36],⟨areaIndex (4,5,6),true,(78209/250000)⟩⟩,
   .regular ⟨.polynomial 94,[69, 68, 718],⟨areaIndex (4,5,9),false,(501567/1000000)⟩⟩, .regular ⟨.polynomial 43,[12],⟨areaIndex (2,4,5),false,(628347/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(628347/1000000)⟩, ⟨areaIndex (4,5,9),false,(501567/1000000)⟩, ⟨areaIndex (4,5,6),true,(78209/250000)⟩,
   ⟨areaIndex (3,7,9),true,(27307/250000)⟩, ⟨areaIndex (3,5,9),true,(249043/500000)⟩, ⟨areaIndex (3,5,9),false,(297639/500000)⟩,
   ⟨areaIndex (3,5,7),true,(201893/500000)⟩, ⟨areaIndex (3,5,6),true,(13789/31250)⟩, ⟨areaIndex (2,4,9),true,(307287/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(637909/1000000)⟩, ⟨areaIndex (2,3,6),true,(367641/1000000)⟩, ⟨areaIndex (2,3,5),true,(804897/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[717, 734, 32, 33, 17, 8, 656],⟨areaIndex (4,6,9),true,(381243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[50, 27, 755, 757, 766, 15, 46],⟨areaIndex (1,2,6),true,(179037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[69, 32, 49, 758, 21, 750],⟨areaIndex (0,6,9),true,(222919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[716, 2, 0, 757, 756, 751],⟨areaIndex (0,6,8),true,(3041/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[698, 73, 80, 36, 752, 723, 722],⟨areaIndex (6,8,9),true,(35413/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[66, 723, 754, 20, 22, 683],⟨areaIndex (4,7,9),true,(24311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[714, 9, 748, 750, 767, 762, 3],⟨areaIndex (0,6,7),true,(6891/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[711, 31, 743, 745, 29, 766],⟨areaIndex (0,2,7),true,(239799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[712, 32, 744, 746, 22, 53],⟨areaIndex (1,2,7),true,(31961/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[713, 33, 745, 747, 20, 746],⟨areaIndex (2,5,7),true,(309379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[714, 34, 746, 748, 20, 44],⟨areaIndex (2,6,7),true,(72611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[715, 35, 747, 749, 745, 18, 13],⟨areaIndex (5,6,7),true,(219647/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(219647/1000000)⟩, ⟨areaIndex (2,6,7),true,(72611/500000)⟩, ⟨areaIndex (2,5,7),true,(309379/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31961/200000)⟩, ⟨areaIndex (0,2,7),true,(239799/1000000)⟩, ⟨areaIndex (0,6,7),true,(6891/62500)⟩,
   ⟨areaIndex (4,7,9),true,(24311/200000)⟩, ⟨areaIndex (6,8,9),true,(35413/125000)⟩, ⟨areaIndex (0,6,8),true,(3041/31250)⟩,
   ⟨areaIndex (0,6,9),true,(222919/1000000)⟩, ⟨areaIndex (1,2,6),true,(179037/1000000)⟩, ⟨areaIndex (4,6,9),true,(381243/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[12, 737, 40, 747, 713, 13],⟨areaIndex (4,8,9),false,(155159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[714, 7, 746, 749, 77, 737, 8],⟨areaIndex (6,7,8),true,(153673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[656, 735, 52, 743, 729, 41],⟨areaIndex (0,3,8),false,(126783/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[657, 736, 53, 744, 668, 27],⟨areaIndex (2,3,8),false,(4669/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[658, 737, 54, 745, 29, 16, 752],⟨areaIndex (2,4,8),false,(296123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[659, 738, 55, 746, 27, 751, 6],⟨areaIndex (2,6,8),true,(31217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[660, 739, 56, 747, 23, 49],⟨areaIndex (3,8,9),false,(405337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[661, 740, 57, 748, 26, 7],⟨areaIndex (5,6,8),true,(63777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[25, 739, 56, 749, 38, 731],⟨areaIndex (0,8,9),false,(356533/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 48, 759],⟨areaIndex (0,2,3),true,(19717/40000)⟩⟩,
   .regular ⟨.polynomial 83,[55, 18, 4],⟨areaIndex (0,2,8),true,(432081/1000000)⟩⟩, .regular ⟨.polynomial 91,[43, 60, 752],⟨areaIndex (0,3,5),true,(757601/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(757601/1000000)⟩, ⟨areaIndex (0,2,8),true,(432081/1000000)⟩, ⟨areaIndex (0,2,3),true,(19717/40000)⟩,
   ⟨areaIndex (0,8,9),false,(356533/500000)⟩, ⟨areaIndex (5,6,8),true,(63777/500000)⟩, ⟨areaIndex (3,8,9),false,(405337/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(31217/200000)⟩, ⟨areaIndex (2,4,8),false,(296123/1000000)⟩, ⟨areaIndex (2,3,8),false,(4669/8000)⟩,
   ⟨areaIndex (0,3,8),false,(126783/250000)⟩, ⟨areaIndex (6,7,8),true,(153673/1000000)⟩, ⟨areaIndex (4,8,9),false,(155159/500000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 74,[780, 20, 54],⟨areaIndex (0,3,8),true,(102931/250000)⟩⟩, .regular ⟨.polynomial 75,[18, 21, 11],⟨areaIndex (0,7,8),true,(361241/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 770, 764],⟨areaIndex (1,2,3),true,(69161/200000)⟩⟩, .regular ⟨.polynomial 48,[25, 770, 761],⟨areaIndex (1,2,5),true,(365037/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[766, 18, 34],⟨areaIndex (2,3,5),true,(161233/200000)⟩⟩, .regular ⟨.polynomial 49,[767, 18, 54],⟨areaIndex (2,3,6),true,(73633/200000)⟩⟩,
   .regular ⟨.polynomial 51,[759, 60, 10],⟨areaIndex (3,5,6),true,(220983/500000)⟩⟩, .regular ⟨.polynomial 52,[756, 755, 11],⟨areaIndex (4,5,6),true,(156777/500000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 745, 51, 785, 780],⟨areaIndex (0,3,4),false,(57349/100000)⟩⟩, .regular ⟨.polynomial 55,[789, 781, 52, 29, 18],⟨areaIndex (0,6,9),true,(22299/100000)⟩⟩,
   .regular ⟨.polynomial 56,[788, 782, 787, 0, 747],⟨areaIndex (0,6,8),true,(97319/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 772, 7, 48, 688],⟨areaIndex (1,2,4),true,(185897/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(185897/500000)⟩, ⟨areaIndex (0,6,8),true,(97319/1000000)⟩, ⟨areaIndex (0,6,9),true,(22299/100000)⟩,
   ⟨areaIndex (0,3,4),false,(57349/100000)⟩, ⟨areaIndex (4,5,6),true,(156777/500000)⟩, ⟨areaIndex (3,5,6),true,(220983/500000)⟩,
   ⟨areaIndex (2,3,6),true,(73633/200000)⟩, ⟨areaIndex (2,3,5),true,(161233/200000)⟩, ⟨areaIndex (1,2,5),true,(365037/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(69161/200000)⟩, ⟨areaIndex (0,7,8),true,(361241/1000000)⟩, ⟨areaIndex (0,3,8),true,(102931/250000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 7,[9, 772, 0, 774, 740],⟨areaIndex (1,2,7),true,(159979/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 773, 775, 774, 741],⟨areaIndex (2,5,7),true,(154831/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 774, 776, 72, 742],⟨areaIndex (2,6,7),true,(72669/500000)⟩⟩, .regular ⟨.polynomial 13,[751, 44, 55, 768, 15],⟨areaIndex (5,8,9),false,(40537/250000)⟩⟩,
   .regular ⟨.polynomial 58,[774, 696, 63, 8, 40],⟨areaIndex (5,6,9),true,(316731/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 762, 770, 29, 683],⟨areaIndex (5,6,8),true,(127693/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 763, 16, 771, 754],⟨areaIndex (3,7,8),true,(218659/1000000)⟩⟩, .regular ⟨.polynomial 16,[18, 762, 791, 772, 24],⟨areaIndex (0,5,8),true,(50739/200000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 763, 792, 773, 756],⟨areaIndex (3,8,9),true,(39099/125000)⟩⟩, .regular ⟨.polynomial 17,[757, 32, 798, 764, 793],⟨areaIndex (4,5,8),false,(134539/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[63, 764, 795, 724, 25],⟨areaIndex (4,7,9),true,(121683/1000000)⟩⟩, .regular ⟨.polynomial 19,[784, 803, 15, 25, 781, 68, 762],⟨areaIndex (2,4,6),true,(142407/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(142407/500000)⟩, ⟨areaIndex (4,7,9),true,(121683/1000000)⟩, ⟨areaIndex (4,5,8),false,(134539/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(39099/125000)⟩, ⟨areaIndex (0,5,8),true,(50739/200000)⟩, ⟨areaIndex (3,7,8),true,(218659/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(127693/1000000)⟩, ⟨areaIndex (5,6,9),true,(316731/1000000)⟩, ⟨areaIndex (5,8,9),false,(40537/250000)⟩,
   ⟨areaIndex (2,6,7),true,(72669/500000)⟩, ⟨areaIndex (2,5,7),true,(154831/500000)⟩, ⟨areaIndex (1,2,7),true,(159979/1000000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 85,[21, 80, 19, 809, 20, 804, 757],⟨areaIndex (0,2,6),true,(44799/250000)⟩⟩, .regular ⟨.polynomial 86,[20, 14, 778, 0, 77, 805, 33],⟨areaIndex (0,5,6),true,(99333/500000)⟩⟩,
   .regular ⟨.polynomial 63,[76, 78, 774, 21, 780, 784, 50],⟨areaIndex (3,6,8),true,(223211/1000000)⟩⟩, .regular ⟨.polynomial 87,[34, 766, 810, 780, 28, 783, 22],⟨areaIndex (0,4,8),false,(204799/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[816, 772, 796, 68, 697, 56, 758],⟨areaIndex (0,3,7),true,(160543/1000000)⟩⟩, .regular ⟨.polynomial 79,[74, 12, 807, 57, 809, 709, 764],⟨areaIndex (3,4,6),true,(15929/62500)⟩⟩,
   .regular ⟨.polynomial 65,[810, 774, 47, 58, 1, 13, 765],⟨areaIndex (3,6,7),true,(130567/1000000)⟩⟩, .regular ⟨.polynomial 66,[68, 775, 791, 59, 793, 711, 64],⟨areaIndex (3,4,7),true,(186371/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[69, 776, 792, 60, 794, 712, 749],⟨areaIndex (2,5,9),true,(257159/500000)⟩⟩, .regular ⟨.polynomial 28,[813, 811, 3],⟨areaIndex (0,3,4),true,(13777/31250)⟩⟩,
   .regular ⟨.polynomial 30,[43, 806, 13],⟨areaIndex (0,3,9),true,(24983/50000)⟩⟩, .regular ⟨.polynomial 89,[7, 807, 737],⟨areaIndex (0,4,9),true,(711831/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(711831/1000000)⟩, ⟨areaIndex (0,3,9),true,(24983/50000)⟩, ⟨areaIndex (0,3,4),true,(13777/31250)⟩,
   ⟨areaIndex (2,5,9),true,(257159/500000)⟩, ⟨areaIndex (3,4,7),true,(186371/1000000)⟩, ⟨areaIndex (3,6,7),true,(130567/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(15929/62500)⟩, ⟨areaIndex (0,3,7),true,(160543/1000000)⟩, ⟨areaIndex (0,4,8),false,(204799/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(223211/1000000)⟩, ⟨areaIndex (0,5,6),true,(99333/500000)⟩, ⟨areaIndex (0,2,6),true,(44799/250000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 80,[16, 808, 20],⟨areaIndex (0,5,9),true,(785547/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 805, 799],⟨areaIndex (1,2,3),true,(345979/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[800, 798, 6],⟨areaIndex (2,3,4),true,(372371/1000000)⟩⟩, .regular ⟨.polynomial 69,[801, 25, 69],⟨areaIndex (2,3,5),true,(50403/62500)⟩⟩,
   .regular ⟨.polynomial 34,[802, 25, 9],⟨areaIndex (2,3,6),true,(73781/200000)⟩⟩, .regular ⟨.polynomial 81,[801, 798, 18],⟨areaIndex (2,4,9),true,(307683/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[795, 21, 785],⟨areaIndex (3,5,9),true,(62349/125000)⟩⟩, .regular ⟨.polynomial 72,[792, 791, 25],⟨areaIndex (4,5,6),true,(313693/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4],⟨areaIndex (3,4,5),false,(12097/62500)⟩⟩, .regular ⟨.polynomial 43,[6],⟨areaIndex (2,4,5),false,(627629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[37, 16, 824, 826, 835, 8, 34],⟨areaIndex (1,2,6),true,(89617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[56, 20, 36, 827, 12, 819],⟨areaIndex (0,6,9),true,(223153/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(223153/1000000)⟩, ⟨areaIndex (1,2,6),true,(89617/500000)⟩, ⟨areaIndex (2,4,5),false,(627629/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(12097/62500)⟩, ⟨areaIndex (4,5,6),true,(313693/1000000)⟩, ⟨areaIndex (3,5,9),true,(62349/125000)⟩,
   ⟨areaIndex (2,4,9),true,(307683/1000000)⟩, ⟨areaIndex (2,3,6),true,(73781/200000)⟩, ⟨areaIndex (2,3,5),true,(50403/62500)⟩,
   ⟨areaIndex (2,3,4),true,(372371/1000000)⟩, ⟨areaIndex (1,2,3),true,(345979/1000000)⟩, ⟨areaIndex (0,5,9),true,(785547/1000000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[766, 60, 65, 22, 820, 791, 790],⟨areaIndex (6,8,9),true,(56847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,5, false⟩,[784, 32, 1, 23, 784],⟨areaIndex (0,5,6),false,(67281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,9, true⟩,[785, 33, 2, 24, 15, 7],⟨areaIndex (3,6,9),true,(15381/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[779, 19, 811, 813, 10, 27],⟨areaIndex (2,6,7),true,(72869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[780, 20, 812, 814, 6, 7],⟨areaIndex (4,5,7),false,(78187/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[719, 798, 34, 806, 12, 811, 1],⟨areaIndex (2,6,8),true,(156429/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(156429/1000000)⟩, ⟨areaIndex (4,5,7),false,(78187/200000)⟩, ⟨areaIndex (2,6,7),true,(72869/500000)⟩,
   ⟨areaIndex (3,6,9),true,(15381/50000)⟩, ⟨areaIndex (0,5,6),false,(67281/200000)⟩, ⟨areaIndex (6,8,9),true,(56847/200000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(44799/250000)⟩,
   ⟨areaIndex (0,3,4),true,(13777/31250)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(24983/50000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(711831/1000000)⟩, ⟨areaIndex (0,5,6),true,(99333/500000)⟩,
   ⟨areaIndex (0,5,6),false,(67281/200000)⟩, ⟨areaIndex (0,5,8),true,(50739/200000)⟩, ⟨areaIndex (0,5,9),true,(785547/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(223153/1000000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (1,2,6),true,(89617/500000)⟩,
   ⟨areaIndex (2,3,4),true,(372371/1000000)⟩, ⟨areaIndex (2,3,5),true,(50403/62500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(627629/1000000)⟩, ⟨areaIndex (2,4,6),true,(142407/500000)⟩, ⟨areaIndex (2,4,9),true,(307683/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(257159/500000)⟩, ⟨areaIndex (2,6,8),true,(156429/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(186371/1000000)⟩, ⟨areaIndex (3,5,9),true,(62349/125000)⟩, ⟨areaIndex (3,6,9),true,(15381/50000)⟩,
   ⟨areaIndex (4,5,6),true,(313693/1000000)⟩, ⟨areaIndex (4,5,7),false,(78187/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),false,(134539/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(56847/200000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hsub : exported.all (state64.contains) = true := by decide +kernel
  intro e he
  exact hb65 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmpStage0
