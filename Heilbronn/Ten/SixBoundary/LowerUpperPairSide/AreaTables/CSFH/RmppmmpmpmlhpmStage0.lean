module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((123711/1000000),(397587/1000000)), ((849/8000),(201211/500000)), ((582843/1000000),(857873/1000000)), ((606353/1000000),(907/1000)), ((1165687/2000000),(89459/125000)), ((181531/250000),(1)), ((849/8000),(304403/500000)), ((141843/1000000),(583303/1000000)), ((675843/1000000),(842789/1000000)), ((255983/1000000),(558081/1000000)), ((245611/1000000),(750337/2000000)), ((670307/1000000),(870053/1000000)), ((54439/62500),(1)), ((123711/1000000),(531047/1000000))]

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(21681389649/40000000000)⟩, ⟨areaIndex (2,5,9),false,(726674026621/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(834313876289/2000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(188654360269/250000000000)⟩, ⟨areaIndex (2,3,5),false,(945795601/1000000000)⟩, ⟨areaIndex (2,3,4),false,(834313393647/2000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(7601858903/8000000000)⟩, ⟨areaIndex (1,5,8),false,(2891022997/8000000000)⟩, ⟨areaIndex (1,2,4),false,(187937/250000)⟩,
   ⟨areaIndex (1,2,3),false,(170458859/250000000)⟩, ⟨areaIndex (0,5,8),false,(657512059393/2000000000000)⟩, ⟨areaIndex (0,4,5),false,(78391937651/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(876289/1000000)⟩, ⟨areaIndex (0,2,3),false,(834598658549/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(269676011417/2000000000000)⟩, ⟨areaIndex (4,7,8),true,(207721068703/2000000000000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(415349670307/2000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(291421681531/500000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(3044039087/16000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(226140872047/500000000000)⟩, ⟨areaIndex (1,3,8),true,(2841185721/8000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(124103609721/1000000000000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(222039431691/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(29730047433/125000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(1165686123711/2000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(202507755603/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(330200644707/2000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(699725529/4000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (21681389649/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (726674026621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (188654360269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (7601858903/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (2891022997/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (187937/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (170458859/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (78391937651/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (834598658549/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (269676011417/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) false true
      [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10])] (207721068703/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (415349670307/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (291421681531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (3044039087/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (226140872047/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (2841185721/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (124103609721/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (222039431691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (29730047433/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,8,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,5,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (4,5,7) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (4,5,9) 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 3 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 7 0 1 2 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 2 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 6 8 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 0 3 4 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,6,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,6,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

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

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,6) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,6) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 8 2 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 5 0 1 4 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 8 2 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 0 1 3 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (4,5,6,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .affine (3,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 4 3 5 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 4 3 5 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 51, 16],⟨areaIndex (0,5,9),true,(408039/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 52, 15],⟨areaIndex (0,8,9),true,(310103/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 43, 16],⟨areaIndex (1,8,9),true,(94063/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 40, 38],⟨areaIndex (3,4,7),false,(231157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 39, 35],⟨areaIndex (4,7,9),false,(231157/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 36, 21],⟨areaIndex (2,5,7),false,(21627/40000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 26, 23],⟨areaIndex (4,5,7),true,(14493/50000)⟩⟩, .regular ⟨.polynomial 7,[29, 26, 22],⟨areaIndex (4,5,9),true,(160419/500000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 43, 67, 45, 13],⟨areaIndex (0,2,7),true,(220231/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 45, 58, 49, 13],⟨areaIndex (1,2,4),true,(127117/500000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 45, 0, 47, 15],⟨areaIndex (1,2,7),true,(59439/500000)⟩⟩, .regular ⟨.polynomial 11,[51, 44, 49, 47, 15],⟨areaIndex (2,4,6),true,(99683/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(99683/500000)⟩, ⟨areaIndex (1,2,7),true,(59439/500000)⟩, ⟨areaIndex (1,2,4),true,(127117/500000)⟩,
   ⟨areaIndex (0,2,7),true,(220231/1000000)⟩, ⟨areaIndex (4,5,9),true,(160419/500000)⟩, ⟨areaIndex (4,5,7),true,(14493/50000)⟩,
   ⟨areaIndex (2,5,7),false,(21627/40000)⟩, ⟨areaIndex (4,7,9),false,(231157/1000000)⟩, ⟨areaIndex (3,4,7),false,(231157/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(94063/250000)⟩, ⟨areaIndex (0,8,9),true,(310103/1000000)⟩, ⟨areaIndex (0,5,9),true,(408039/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 47, 49, 48, 17],⟨areaIndex (2,5,7),true,(17791/62500)⟩⟩, .regular ⟨.polynomial 13,[51, 48, 50, 1, 18],⟨areaIndex (2,6,7),true,(21329/200000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 29, 57, 40, 21],⟨areaIndex (3,5,9),true,(357199/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 8, 50, 42, 9],⟨areaIndex (3,4,7),true,(12231/125000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 31, 13, 42, 23],⟨areaIndex (3,8,9),true,(2941/15625)⟩⟩, .regular ⟨.polynomial 17,[33, 76, 68, 53, 16, 52, 19],⟨areaIndex (0,5,7),true,(175421/500000)⟩⟩,
   .regular ⟨.polynomial 18,[32, 77, 16, 53, 69, 52, 20],⟨areaIndex (0,7,8),true,(245369/1000000)⟩⟩, .regular ⟨.polynomial 19,[33, 59, 2, 54, 43, 53, 21],⟨areaIndex (3,7,8),true,(7523/50000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 4, 79, 67, 82, 57, 28],⟨areaIndex (0,3,7),true,(52317/500000)⟩⟩, .regular ⟨.polynomial 21,[61, 37, 56, 6, 58, 13, 22],⟨areaIndex (3,4,7),true,(122481/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 40, 52, 54, 61, 43, 25],⟨areaIndex (3,6,8),true,(1051/8000)⟩⟩, .regular ⟨.polynomial 23,[80, 37, 52, 74, 79, 47, 18],⟨areaIndex (0,3,8),true,(170521/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(170521/1000000)⟩, ⟨areaIndex (3,6,8),true,(1051/8000)⟩, ⟨areaIndex (3,4,7),true,(122481/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(52317/500000)⟩, ⟨areaIndex (3,7,8),true,(7523/50000)⟩, ⟨areaIndex (0,7,8),true,(245369/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(175421/500000)⟩, ⟨areaIndex (3,8,9),true,(2941/15625)⟩, ⟨areaIndex (3,4,7),true,(12231/125000)⟩,
   ⟨areaIndex (3,5,9),true,(357199/1000000)⟩, ⟨areaIndex (2,6,7),true,(21329/200000)⟩, ⟨areaIndex (2,5,7),true,(17791/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 3, 61],⟨areaIndex (0,2,3),true,(83573/200000)⟩⟩, .regular ⟨.polynomial 25,[1, 79, 51],⟨areaIndex (0,3,5),true,(356521/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 77, 42],⟨areaIndex (0,5,9),true,(268421/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 78, 41],⟨areaIndex (0,8,9),true,(431369/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 75, 65],⟨areaIndex (1,2,3),true,(152439/500000)⟩⟩, .regular ⟨.polynomial 29,[36, 72, 44],⟨areaIndex (1,8,9),true,(212811/500000)⟩⟩,
   .regular ⟨.polynomial 30,[67, 65, 8],⟨areaIndex (2,3,4),true,(308481/1000000)⟩⟩, .regular ⟨.polynomial 31,[68, 17, 56],⟨areaIndex (2,3,6),true,(58529/200000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 9, 50],⟨areaIndex (3,5,6),true,(2539/8000)⟩⟩, .regular ⟨.polynomial 33,[59, 16, 48],⟨areaIndex (3,5,9),true,(23389/62500)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(152439/500000)⟩⟩, .regular ⟨.polynomial 35,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152439/500000)⟩, ⟨areaIndex (3,5,9),true,(23389/62500)⟩,
   ⟨areaIndex (3,5,6),true,(2539/8000)⟩, ⟨areaIndex (2,3,6),true,(58529/200000)⟩, ⟨areaIndex (2,3,4),true,(308481/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(212811/500000)⟩, ⟨areaIndex (1,2,3),true,(152439/500000)⟩, ⟨areaIndex (0,8,9),true,(431369/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(268421/500000)⟩, ⟨areaIndex (0,3,5),true,(356521/1000000)⟩, ⟨areaIndex (0,2,3),true,(83573/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(691519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[48, 59, 91, 93, 28, 72, 24],⟨areaIndex (2,7,8),true,(2192/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 16, 73, 75, 102, 101, 100],⟨areaIndex (0,1,7),true,(127339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[44, 17, 74, 76, 14, 98],⟨areaIndex (0,2,7),true,(44619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[45, 18, 75, 77, 5, 88, 85],⟨areaIndex (1,5,7),true,(424489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[46, 19, 76, 78, 9, 29],⟨areaIndex (2,6,7),true,(109687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[47, 20, 77, 79, 6, 72],⟨areaIndex (3,5,7),false,(240929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[48, 21, 78, 80, 76, 10, 66],⟨areaIndex (5,6,7),true,(23061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[44, 58, 75, 6, 13, 73, 72],⟨areaIndex (3,4,7),true,(129971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 62, 25, 71, 108, 106, 6],⟨areaIndex (0,1,8),true,(1443/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[3, 63, 26, 72, 20, 28],⟨areaIndex (0,5,8),true,(136523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[4, 64, 27, 73, 15, 80, 5],⟨areaIndex (2,6,8),true,(4211/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(4211/31250)⟩, ⟨areaIndex (0,5,8),true,(136523/1000000)⟩, ⟨areaIndex (0,1,8),true,(1443/12500)⟩,
   ⟨areaIndex (3,4,7),true,(129971/1000000)⟩, ⟨areaIndex (5,6,7),true,(23061/125000)⟩, ⟨areaIndex (3,5,7),false,(240929/500000)⟩,
   ⟨areaIndex (2,6,7),true,(109687/1000000)⟩, ⟨areaIndex (1,5,7),true,(424489/1000000)⟩, ⟨areaIndex (0,2,7),true,(44619/200000)⟩,
   ⟨areaIndex (0,1,7),true,(127339/1000000)⟩, ⟨areaIndex (2,7,8),true,(2192/15625)⟩, ⟨areaIndex (2,4,5),false,(691519/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[5, 65, 28, 74, 15, 4],⟨areaIndex (5,6,8),true,(96861/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 66],⟨areaIndex (2,3,5),true,(370069/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 29, 87],⟨areaIndex (0,2,3),true,(420729/1000000)⟩⟩, .regular ⟨.polynomial 39,[109, 104, 3],⟨areaIndex (0,2,8),true,(20047/62500)⟩⟩,
   .regular ⟨.polynomial 40,[28, 5, 78],⟨areaIndex (0,3,5),true,(100011/250000)⟩⟩, .regular ⟨.polynomial 3,[90, 88, 8],⟨areaIndex (2,3,4),true,(315971/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[91, 12, 79],⟨areaIndex (2,3,6),true,(295687/1000000)⟩⟩, .regular ⟨.polynomial 42,[81, 32, 6],⟨areaIndex (3,5,6),true,(80309/250000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 91, 115, 93, 61],⟨areaIndex (0,2,7),true,(111867/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 90, 2, 93, 21],⟨areaIndex (2,4,6),true,(27801/125000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 93, 95, 94, 63],⟨areaIndex (2,5,7),true,(147471/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 94, 96, 1, 64],⟨areaIndex (2,6,7),true,(57751/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(57751/500000)⟩, ⟨areaIndex (2,5,7),true,(147471/500000)⟩, ⟨areaIndex (2,4,6),true,(27801/125000)⟩,
   ⟨areaIndex (0,2,7),true,(111867/500000)⟩, ⟨areaIndex (3,5,6),true,(80309/250000)⟩, ⟨areaIndex (2,3,6),true,(295687/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(315971/1000000)⟩, ⟨areaIndex (0,3,5),true,(100011/250000)⟩, ⟨areaIndex (0,2,8),true,(20047/62500)⟩,
   ⟨areaIndex (0,2,3),true,(420729/1000000)⟩, ⟨areaIndex (2,3,5),true,(370069/500000)⟩, ⟨areaIndex (5,6,8),true,(96861/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[7, 77, 42, 86, 17],⟨areaIndex (0,5,8),true,(144923/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 78, 87, 17, 18],⟨areaIndex (5,6,8),true,(48803/500000)⟩⟩,
   .regular ⟨.polynomial 45,[109, 3, 21, 99, 19],⟨areaIndex (1,2,7),true,(34713/250000)⟩⟩, .regular ⟨.polynomial 46,[119, 78, 35, 85, 73],⟨areaIndex (4,8,9),true,(29667/200000)⟩⟩,
   .regular ⟨.polynomial 16,[110, 79, 34, 90, 71],⟨areaIndex (3,8,9),true,(200929/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 4, 95, 13, 15, 121, 28],⟨areaIndex (0,3,8),true,(104447/500000)⟩⟩,
   .regular ⟨.polynomial 17,[82, 125, 117, 102, 39, 101, 68],⟨areaIndex (0,5,7),true,(379557/1000000)⟩⟩, .regular ⟨.polynomial 18,[81, 126, 39, 102, 118, 101, 69],⟨areaIndex (0,7,8),true,(68101/250000)⟩⟩,
   .regular ⟨.polynomial 19,[82, 14, 3, 103, 92, 102, 70],⟨areaIndex (3,7,8),true,(32307/200000)⟩⟩, .regular ⟨.polynomial 48,[131, 95, 125, 117, 23, 99, 81],⟨areaIndex (1,4,8),true,(103427/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 87, 105, 96, 107, 92, 66],⟨areaIndex (2,5,8),true,(100977/500000)⟩⟩, .regular ⟨.polynomial 50,[134, 87, 118, 44, 32, 37, 77],⟨areaIndex (0,3,7),true,(11981/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(11981/100000)⟩, ⟨areaIndex (2,5,8),true,(100977/500000)⟩, ⟨areaIndex (1,4,8),true,(103427/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(32307/200000)⟩, ⟨areaIndex (0,7,8),true,(68101/250000)⟩, ⟨areaIndex (0,5,7),true,(379557/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(104447/500000)⟩, ⟨areaIndex (3,8,9),true,(200929/1000000)⟩, ⟨areaIndex (4,8,9),true,(29667/200000)⟩,
   ⟨areaIndex (1,2,7),true,(34713/250000)⟩, ⟨areaIndex (5,6,8),true,(48803/500000)⟩, ⟨areaIndex (0,5,8),true,(144923/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[18, 10, 102, 24, 22, 93, 35],⟨areaIndex (3,6,8),true,(162259/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 89, 103, 104, 109, 97, 37],⟨areaIndex (4,7,9),true,(1589/15625)⟩⟩,
   .regular ⟨.polynomial 24,[17, 2, 111],⟨areaIndex (0,2,3),true,(6821/15625)⟩⟩, .regular ⟨.polynomial 25,[9, 14, 101],⟨areaIndex (0,3,5),true,(446817/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[132, 15, 98],⟨areaIndex (0,4,5),true,(330923/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 128, 93],⟨areaIndex (0,5,9),true,(565557/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 129, 92],⟨areaIndex (0,8,9),true,(114601/250000)⟩⟩, .regular ⟨.polynomial 31,[116, 19, 104],⟨areaIndex (2,3,6),true,(150751/500000)⟩⟩,
   .regular ⟨.polynomial 32,[106, 7, 18],⟨areaIndex (3,5,6),true,(70573/200000)⟩⟩, .regular ⟨.polynomial 33,[107, 16, 96],⟨areaIndex (3,5,9),true,(386929/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[104, 103, 20],⟨areaIndex (4,5,6),true,(141803/500000)⟩⟩, .regular ⟨.polynomial 54,[105, 19, 98],⟨areaIndex (4,5,9),true,(66867/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(66867/200000)⟩, ⟨areaIndex (4,5,6),true,(141803/500000)⟩, ⟨areaIndex (3,5,9),true,(386929/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(70573/200000)⟩, ⟨areaIndex (2,3,6),true,(150751/500000)⟩, ⟨areaIndex (0,8,9),true,(114601/250000)⟩,
   ⟨areaIndex (0,5,9),true,(565557/1000000)⟩, ⟨areaIndex (0,4,5),true,(330923/1000000)⟩, ⟨areaIndex (0,3,5),true,(446817/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(6821/15625)⟩, ⟨areaIndex (4,7,9),true,(1589/15625)⟩, ⟨areaIndex (3,6,8),true,(162259/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[7],⟨areaIndex (0,2,5),true,(330923/1000000)⟩⟩, .regular ⟨.polynomial 35,[35],⟨areaIndex (3,4,5),false,(129931/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32],⟨areaIndex (2,4,5),false,(684029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[98, 109, 26, 143, 30, 122, 28],⟨areaIndex (2,7,8),true,(142333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[97, 125, 135, 25, 18, 122, 117],⟨areaIndex (4,7,8),true,(110063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[94, 44, 124, 126, 14, 148],⟨areaIndex (0,2,7),true,(227259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[95, 45, 125, 127, 10, 32],⟨areaIndex (2,6,7),true,(116799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[96, 46, 126, 128, 4, 5],⟨areaIndex (4,5,7),false,(436971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[97, 47, 127, 129, 125, 11, 9],⟨areaIndex (5,6,7),true,(193427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 115, 22, 127, 95, 94],⟨areaIndex (2,8,9),false,(268247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[96, 20, 125, 129, 9, 17, 16],⟨areaIndex (0,5,7),true,(383231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 109, 126, 7, 41, 124, 123],⟨areaIndex (3,4,7),true,(131651/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(131651/1000000)⟩, ⟨areaIndex (0,5,7),true,(383231/1000000)⟩, ⟨areaIndex (2,8,9),false,(268247/500000)⟩,
   ⟨areaIndex (5,6,7),true,(193427/1000000)⟩, ⟨areaIndex (4,5,7),false,(436971/1000000)⟩, ⟨areaIndex (2,6,7),true,(116799/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(227259/1000000)⟩, ⟨areaIndex (4,7,8),true,(110063/1000000)⟩, ⟨areaIndex (2,7,8),true,(142333/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(684029/1000000)⟩, ⟨areaIndex (3,4,5),false,(129931/500000)⟩, ⟨areaIndex (0,2,5),true,(330923/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[53, 113, 27, 122, 20, 1],⟨areaIndex (0,5,8),true,(160201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[54, 114, 28, 123, 17, 130, 6],⟨areaIndex (2,6,8),true,(68917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[55, 115, 29, 124, 17, 5],⟨areaIndex (5,6,8),true,(21087/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 116, 10, 121, 158, 14, 9],⟨areaIndex (0,2,8),true,(41131/125000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 117],⟨areaIndex (2,3,5),true,(742183/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 29, 138],⟨areaIndex (0,2,3),true,(440069/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 5, 128],⟨areaIndex (0,3,5),true,(92419/200000)⟩⟩, .regular ⟨.polynomial 0,[8, 154, 119],⟨areaIndex (0,5,9),true,(569231/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[141, 139, 8],⟨areaIndex (2,3,4),true,(317651/1000000)⟩⟩, .regular ⟨.polynomial 41,[142, 14, 130],⟨areaIndex (2,3,6),true,(302799/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[132, 33, 7],⟨areaIndex (3,5,6),true,(180347/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 142, 166, 144, 112],⟨areaIndex (0,2,7),true,(45609/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(45609/200000)⟩, ⟨areaIndex (3,5,6),true,(180347/500000)⟩, ⟨areaIndex (2,3,6),true,(302799/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(317651/1000000)⟩, ⟨areaIndex (0,5,9),true,(569231/1000000)⟩, ⟨areaIndex (0,3,5),true,(92419/200000)⟩,
   ⟨areaIndex (0,2,3),true,(440069/1000000)⟩, ⟨areaIndex (2,3,5),true,(742183/1000000)⟩, ⟨areaIndex (0,2,8),true,(41131/125000)⟩,
   ⟨areaIndex (5,6,8),true,(21087/200000)⟩, ⟨areaIndex (2,6,8),true,(68917/500000)⟩, ⟨areaIndex (0,5,8),true,(160201/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[3, 141, 2, 144, 72],⟨areaIndex (2,4,6),true,(4543/20000)⟩⟩, .regular ⟨.polynomial 12,[8, 144, 146, 145, 114],⟨areaIndex (2,5,7),true,(147699/500000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 145, 147, 1, 115],⟨areaIndex (2,6,7),true,(23629/200000)⟩⟩, .regular ⟨.polynomial 43,[8, 128, 16, 137, 68],⟨areaIndex (0,5,8),true,(3263/20000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 129, 138, 19, 69],⟨areaIndex (5,6,8),true,(53473/500000)⟩⟩, .regular ⟨.polynomial 46,[169, 128, 34, 135, 123],⟨areaIndex (4,8,9),true,(155983/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 2, 144, 14, 13, 170, 27],⟨areaIndex (0,3,8),true,(221407/1000000)⟩⟩, .regular ⟨.polynomial 17,[131, 174, 166, 151, 11, 150, 117],⟨areaIndex (0,5,7),true,(193389/500000)⟩⟩,
   .regular ⟨.polynomial 18,[130, 175, 37, 151, 167, 150, 118],⟨areaIndex (0,7,8),true,(278431/1000000)⟩⟩, .regular ⟨.polynomial 19,[131, 12, 52, 152, 141, 151, 119],⟨areaIndex (3,7,8),true,(161909/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[181, 134, 165, 14, 79, 36, 124],⟨areaIndex (0,3,7),true,(124683/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 135, 154, 37, 156, 35, 120],⟨areaIndex (3,4,7),true,(831/6250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(831/6250)⟩, ⟨areaIndex (0,3,7),true,(124683/1000000)⟩, ⟨areaIndex (3,7,8),true,(161909/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(278431/1000000)⟩, ⟨areaIndex (0,5,7),true,(193389/500000)⟩, ⟨areaIndex (0,3,8),true,(221407/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(155983/1000000)⟩, ⟨areaIndex (5,6,8),true,(53473/500000)⟩, ⟨areaIndex (0,5,8),true,(3263/20000)⟩,
   ⟨areaIndex (2,6,7),true,(23629/200000)⟩, ⟨areaIndex (2,5,7),true,(147699/500000)⟩, ⟨areaIndex (2,4,6),true,(4543/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[15, 7, 150, 22, 19, 141, 33],⟨areaIndex (3,6,8),true,(16931/100000)⟩⟩, .regular ⟨.polynomial 51,[16, 137, 151, 152, 157, 145, 85],⟨areaIndex (4,7,9),true,(25467/250000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 3, 159],⟨areaIndex (0,2,3),true,(13929/31250)⟩⟩, .regular ⟨.polynomial 25,[8, 11, 149],⟨areaIndex (0,3,5),true,(477557/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[180, 12, 146],⟨areaIndex (0,4,5),true,(6983/20000)⟩⟩, .regular ⟨.polynomial 26,[9, 176, 141],⟨areaIndex (0,5,9),true,(286389/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 177, 140],⟨areaIndex (0,8,9),true,(464431/1000000)⟩⟩, .regular ⟨.polynomial 30,[164, 162, 7],⟨areaIndex (2,3,4),true,(3987/12500)⟩⟩,
   .regular ⟨.polynomial 31,[165, 17, 153],⟨areaIndex (2,3,6),true,(60829/200000)⟩⟩, .regular ⟨.polynomial 32,[155, 8, 16],⟨areaIndex (3,5,6),true,(46157/125000)⟩⟩,
   .regular ⟨.polynomial 56,[156, 12, 147],⟨areaIndex (3,5,7),true,(347909/1000000)⟩⟩, .regular ⟨.polynomial 53,[153, 152, 18],⟨areaIndex (4,5,6),true,(146473/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(146473/500000)⟩, ⟨areaIndex (3,5,7),true,(347909/1000000)⟩, ⟨areaIndex (3,5,6),true,(46157/125000)⟩,
   ⟨areaIndex (2,3,6),true,(60829/200000)⟩, ⟨areaIndex (2,3,4),true,(3987/12500)⟩, ⟨areaIndex (0,8,9),true,(464431/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(286389/500000)⟩, ⟨areaIndex (0,4,5),true,(6983/20000)⟩, ⟨areaIndex (0,3,5),true,(477557/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(13929/31250)⟩, ⟨areaIndex (4,7,9),true,(25467/250000)⟩, ⟨areaIndex (3,6,8),true,(16931/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 54,[154, 18, 147],⟨areaIndex (4,5,9),true,(341983/1000000)⟩⟩, .regular ⟨.polynomial 55,[8],⟨areaIndex (0,2,5),true,(6983/20000)⟩⟩,
   .regular ⟨.polynomial 35,[33],⟨areaIndex (3,4,5),false,(257817/1000000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(8513/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[149, 173, 17, 28, 192, 170, 165],⟨areaIndex (4,7,8),true,(110131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[148, 159, 25, 193, 29, 172, 27],⟨areaIndex (2,7,8),true,(447/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[143, 18, 173, 175, 15, 197],⟨areaIndex (0,2,7),true,(229307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[144, 19, 174, 176, 10, 30],⟨areaIndex (2,6,7),true,(23689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[145, 20, 175, 177, 4, 5],⟨areaIndex (4,5,7),false,(434859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[146, 21, 176, 178, 174, 11, 9],⟨areaIndex (5,6,7),true,(199163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[144, 20, 173, 177, 8, 17, 16],⟨areaIndex (0,5,7),true,(79801/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[100, 160, 25, 169, 19, 0],⟨areaIndex (0,5,8),true,(169179/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(169179/1000000)⟩, ⟨areaIndex (0,5,7),true,(79801/200000)⟩, ⟨areaIndex (5,6,7),true,(199163/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(434859/1000000)⟩, ⟨areaIndex (2,6,7),true,(23689/200000)⟩, ⟨areaIndex (0,2,7),true,(229307/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(447/3125)⟩, ⟨areaIndex (4,7,8),true,(110131/1000000)⟩, ⟨areaIndex (2,4,5),false,(8513/12500)⟩,
   ⟨areaIndex (3,4,5),false,(257817/1000000)⟩, ⟨areaIndex (0,2,5),true,(6983/20000)⟩, ⟨areaIndex (4,5,9),true,(341983/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[101, 161, 26, 170, 15, 177, 4],⟨areaIndex (2,6,8),true,(69331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[102, 162, 27, 171, 15, 3],⟨areaIndex (5,6,8),true,(54853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 163, 9, 168, 205, 12, 7],⟨areaIndex (0,2,8),true,(167633/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 164],⟨areaIndex (2,3,5),true,(74289/100000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 29, 185],⟨areaIndex (0,2,3),true,(44699/100000)⟩⟩, .regular ⟨.polynomial 40,[34, 5, 175],⟨areaIndex (0,3,5),true,(241793/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 201, 166],⟨areaIndex (0,5,9),true,(117001/200000)⟩⟩, .regular ⟨.polynomial 41,[188, 11, 176],⟨areaIndex (2,3,6),true,(60889/200000)⟩⟩,
   .regular ⟨.polynomial 42,[178, 31, 6],⟨areaIndex (3,5,6),true,(23251/62500)⟩⟩, .regular ⟨.polynomial 8,[4, 188, 212, 190, 158],⟨areaIndex (0,2,7),true,(57397/250000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 187, 2, 190, 118],⟨areaIndex (2,4,6),true,(114171/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 190, 192, 191, 160],⟨areaIndex (2,5,7),true,(73889/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(73889/250000)⟩, ⟨areaIndex (2,4,6),true,(114171/500000)⟩, ⟨areaIndex (0,2,7),true,(57397/250000)⟩,
   ⟨areaIndex (3,5,6),true,(23251/62500)⟩, ⟨areaIndex (2,3,6),true,(60889/200000)⟩, ⟨areaIndex (0,5,9),true,(117001/200000)⟩,
   ⟨areaIndex (0,3,5),true,(241793/500000)⟩, ⟨areaIndex (0,2,3),true,(44699/100000)⟩, ⟨areaIndex (2,3,5),true,(74289/100000)⟩,
   ⟨areaIndex (0,2,8),true,(167633/500000)⟩, ⟨areaIndex (5,6,8),true,(54853/500000)⟩, ⟨areaIndex (2,6,8),true,(69331/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[4, 191, 193, 1, 161],⟨areaIndex (2,6,7),true,(59389/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 174, 14, 183, 114],⟨areaIndex (0,5,8),true,(85171/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 175, 184, 16, 115],⟨areaIndex (5,6,8),true,(110239/1000000)⟩⟩, .regular ⟨.polynomial 46,[215, 174, 32, 181, 169],⟨areaIndex (4,8,9),true,(19711/125000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 2, 190, 13, 12, 216, 24],⟨areaIndex (0,3,8),true,(113503/500000)⟩⟩, .regular ⟨.polynomial 18,[175, 220, 34, 196, 212, 195, 163],⟨areaIndex (0,7,8),true,(11191/40000)⟩⟩,
   .regular ⟨.polynomial 57,[31, 196, 179, 34, 188, 197, 26],⟨areaIndex (3,7,8),true,(81173/500000)⟩⟩, .regular ⟨.polynomial 50,[226, 179, 210, 12, 124, 81, 169],⟨areaIndex (0,3,7),true,(126227/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[36, 180, 199, 82, 201, 31, 165],⟨areaIndex (3,4,7),true,(134107/1000000)⟩⟩, .regular ⟨.polynomial 22,[37, 6, 195, 20, 17, 186, 29],⟨areaIndex (3,6,8),true,(17201/100000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 182, 196, 197, 202, 190, 130],⟨areaIndex (4,7,9),true,(51001/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 3, 204],⟨areaIndex (0,2,3),true,(89763/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(89763/200000)⟩, ⟨areaIndex (4,7,9),true,(51001/500000)⟩, ⟨areaIndex (3,6,8),true,(17201/100000)⟩,
   ⟨areaIndex (3,4,7),true,(134107/1000000)⟩, ⟨areaIndex (0,3,7),true,(126227/1000000)⟩, ⟨areaIndex (3,7,8),true,(81173/500000)⟩,
   ⟨areaIndex (0,7,8),true,(11191/40000)⟩, ⟨areaIndex (0,3,8),true,(113503/500000)⟩, ⟨areaIndex (4,8,9),true,(19711/125000)⟩,
   ⟨areaIndex (5,6,8),true,(110239/1000000)⟩, ⟨areaIndex (0,5,8),true,(85171/500000)⟩, ⟨areaIndex (2,6,7),true,(59389/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[7, 10, 194],⟨areaIndex (0,3,5),true,(122587/250000)⟩⟩, .regular ⟨.polynomial 52,[225, 11, 191],⟨areaIndex (0,4,5),true,(178171/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 221, 184],⟨areaIndex (0,8,9),true,(18631/40000)⟩⟩, .regular ⟨.polynomial 30,[208, 206, 6],⟨areaIndex (2,3,4),true,(320107/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[209, 15, 197],⟨areaIndex (2,3,6),true,(152389/500000)⟩⟩, .regular ⟨.polynomial 58,[208, 204, 6],⟨areaIndex (2,4,9),true,(144001/500000)⟩⟩,
   .regular ⟨.polynomial 32,[200, 8, 15],⟨areaIndex (3,5,6),true,(375249/1000000)⟩⟩, .regular ⟨.polynomial 56,[201, 12, 192],⟨areaIndex (3,5,7),true,(174173/500000)⟩⟩,
   .regular ⟨.polynomial 53,[198, 197, 17],⟨areaIndex (4,5,6),true,(296239/1000000)⟩⟩, .regular ⟨.polynomial 54,[199, 17, 192],⟨areaIndex (4,5,9),true,(42961/125000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (0,2,5),true,(178171/500000)⟩⟩, .regular ⟨.polynomial 35,[31],⟨areaIndex (3,4,5),false,(25711/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(25711/100000)⟩, ⟨areaIndex (0,2,5),true,(178171/500000)⟩, ⟨areaIndex (4,5,9),true,(42961/125000)⟩,
   ⟨areaIndex (4,5,6),true,(296239/1000000)⟩, ⟨areaIndex (3,5,7),true,(174173/500000)⟩, ⟨areaIndex (3,5,6),true,(375249/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144001/500000)⟩, ⟨areaIndex (2,3,6),true,(152389/500000)⟩, ⟨areaIndex (2,3,4),true,(320107/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(18631/40000)⟩, ⟨areaIndex (0,4,5),true,(178171/500000)⟩, ⟨areaIndex (0,3,5),true,(122587/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(679893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[194, 218, 17, 27, 237, 215, 210],⟨areaIndex (4,7,8),true,(110343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[193, 204, 24, 238, 28, 217, 26],⟨areaIndex (2,7,8),true,(35823/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[188, 18, 218, 220, 15, 242],⟨areaIndex (0,2,7),true,(45999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[189, 19, 219, 221, 11, 29],⟨areaIndex (2,6,7),true,(29713/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[190, 20, 220, 222, 4, 5],⟨areaIndex (4,5,7),false,(86813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[191, 21, 221, 223, 219, 11, 9],⟨areaIndex (5,6,7),true,(201233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[189, 20, 218, 222, 8, 17, 36],⟨areaIndex (0,5,7),true,(407319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[145, 205, 25, 214, 19, 0],⟨areaIndex (0,5,8),true,(43313/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[146, 206, 26, 215, 16, 222, 4],⟨areaIndex (2,6,8),true,(138863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[147, 207, 27, 216, 15, 3],⟨areaIndex (5,6,8),true,(55631/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 208, 9, 213, 250, 12, 7],⟨areaIndex (0,2,8),true,(21107/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(21107/62500)⟩, ⟨areaIndex (5,6,8),true,(55631/500000)⟩, ⟨areaIndex (2,6,8),true,(138863/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(43313/250000)⟩, ⟨areaIndex (0,5,7),true,(407319/1000000)⟩, ⟨areaIndex (5,6,7),true,(201233/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(86813/200000)⟩, ⟨areaIndex (2,6,7),true,(29713/250000)⟩, ⟨areaIndex (0,2,7),true,(45999/200000)⟩,
   ⟨areaIndex (2,7,8),true,(35823/250000)⟩, ⟨areaIndex (4,7,8),true,(110343/1000000)⟩, ⟨areaIndex (2,4,5),false,(679893/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[9, 209],⟨areaIndex (2,3,5),true,(371571/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 29, 230],⟨areaIndex (0,2,3),true,(224611/500000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 5, 220],⟨areaIndex (0,3,5),true,(246629/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 246, 211],⟨areaIndex (0,5,9),true,(593319/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[233, 11, 221],⟨areaIndex (2,3,6),true,(76213/250000)⟩⟩, .regular ⟨.polynomial 42,[223, 31, 6],⟨areaIndex (3,5,6),true,(23517/62500)⟩⟩,
   .regular ⟨.polynomial 8,[4, 233, 257, 235, 203],⟨areaIndex (0,2,7),true,(115043/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 232, 2, 235, 163],⟨areaIndex (2,4,6),true,(114361/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 235, 237, 236, 205],⟨areaIndex (2,5,7),true,(73903/250000)⟩⟩, .regular ⟨.polynomial 13,[4, 236, 238, 1, 206],⟨areaIndex (2,6,7),true,(118953/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 219, 14, 228, 159],⟨areaIndex (0,5,8),true,(173813/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 220, 229, 16, 160],⟨areaIndex (5,6,8),true,(5573/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(5573/50000)⟩, ⟨areaIndex (0,5,8),true,(173813/1000000)⟩, ⟨areaIndex (2,6,7),true,(118953/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(73903/250000)⟩, ⟨areaIndex (2,4,6),true,(114361/500000)⟩, ⟨areaIndex (0,2,7),true,(115043/500000)⟩,
   ⟨areaIndex (3,5,6),true,(23517/62500)⟩, ⟨areaIndex (2,3,6),true,(76213/250000)⟩, ⟨areaIndex (0,5,9),true,(593319/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(246629/500000)⟩, ⟨areaIndex (0,2,3),true,(224611/500000)⟩, ⟨areaIndex (2,3,5),true,(371571/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[260, 219, 33, 226, 214],⟨areaIndex (4,8,9),true,(39517/250000)⟩⟩, .regular ⟨.polynomial 47,[33, 2, 235, 13, 12, 261, 24],⟨areaIndex (0,3,8),true,(2871/12500)⟩⟩,
   .regular ⟨.polynomial 18,[220, 265, 35, 241, 257, 240, 208],⟨areaIndex (0,7,8),true,(11203/40000)⟩⟩, .regular ⟨.polynomial 57,[31, 241, 224, 35, 233, 242, 26],⟨areaIndex (3,7,8),true,(16291/100000)⟩⟩,
   .regular ⟨.polynomial 59,[234, 34, 223, 36, 126, 242, 27],⟨areaIndex (3,8,9),true,(201369/1000000)⟩⟩, .regular ⟨.polynomial 50,[272, 225, 256, 13, 170, 127, 215],⟨areaIndex (0,3,7),true,(397/3125)⟩⟩,
   .regular ⟨.polynomial 21,[38, 226, 245, 128, 247, 32, 211],⟨areaIndex (3,4,7),true,(16809/125000)⟩⟩, .regular ⟨.polynomial 22,[39, 7, 241, 21, 18, 232, 30],⟨areaIndex (3,6,8),true,(173123/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[40, 228, 242, 243, 248, 236, 176],⟨areaIndex (4,7,9),true,(2553/25000)⟩⟩, .regular ⟨.polynomial 24,[14, 3, 250],⟨areaIndex (0,2,3),true,(225063/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 11, 240],⟨areaIndex (0,3,5),true,(496493/1000000)⟩⟩, .regular ⟨.polynomial 52,[271, 12, 237],⟨areaIndex (0,4,5),true,(359813/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(359813/1000000)⟩, ⟨areaIndex (0,3,5),true,(496493/1000000)⟩, ⟨areaIndex (0,2,3),true,(225063/500000)⟩,
   ⟨areaIndex (4,7,9),true,(2553/25000)⟩, ⟨areaIndex (3,6,8),true,(173123/1000000)⟩, ⟨areaIndex (3,4,7),true,(16809/125000)⟩,
   ⟨areaIndex (0,3,7),true,(397/3125)⟩, ⟨areaIndex (3,8,9),true,(201369/1000000)⟩, ⟨areaIndex (3,7,8),true,(16291/100000)⟩,
   ⟨areaIndex (0,7,8),true,(11203/40000)⟩, ⟨areaIndex (0,3,8),true,(2871/12500)⟩, ⟨areaIndex (4,8,9),true,(39517/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[9, 267, 230],⟨areaIndex (0,8,9),true,(18643/40000)⟩⟩, .regular ⟨.polynomial 30,[254, 252, 6],⟨areaIndex (2,3,4),true,(40059/125000)⟩⟩,
   .regular ⟨.polynomial 31,[255, 16, 243],⟨areaIndex (2,3,6),true,(304953/1000000)⟩⟩, .regular ⟨.polynomial 58,[254, 250, 6],⟨areaIndex (2,4,9),true,(7203/25000)⟩⟩,
   .regular ⟨.polynomial 32,[246, 8, 16],⟨areaIndex (3,5,6),true,(377583/1000000)⟩⟩, .regular ⟨.polynomial 56,[247, 13, 238],⟨areaIndex (3,5,7),true,(34891/100000)⟩⟩,
   .regular ⟨.polynomial 33,[248, 13, 237],⟨areaIndex (3,5,9),true,(387369/1000000)⟩⟩, .regular ⟨.polynomial 53,[245, 244, 19],⟨areaIndex (4,5,6),true,(14873/50000)⟩⟩,
   .regular ⟨.polynomial 54,[246, 19, 239],⟨areaIndex (4,5,9),true,(86017/250000)⟩⟩, .regular ⟨.polynomial 55,[9],⟨areaIndex (0,2,5),true,(359813/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33],⟨areaIndex (3,4,5),false,(128429/500000)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(84941/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(84941/125000)⟩, ⟨areaIndex (3,4,5),false,(128429/500000)⟩, ⟨areaIndex (0,2,5),true,(359813/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(86017/250000)⟩, ⟨areaIndex (4,5,6),true,(14873/50000)⟩, ⟨areaIndex (3,5,9),true,(387369/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34891/100000)⟩, ⟨areaIndex (3,5,6),true,(377583/1000000)⟩, ⟨areaIndex (2,4,9),true,(7203/25000)⟩,
   ⟨areaIndex (2,3,6),true,(304953/1000000)⟩, ⟨areaIndex (2,3,4),true,(40059/125000)⟩, ⟨areaIndex (0,8,9),true,(18643/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[241, 265, 18, 29, 284, 262, 257],⟨areaIndex (4,7,8),true,(22091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[240, 251, 26, 285, 30, 264, 28],⟨areaIndex (2,7,8),true,(71687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[235, 19, 265, 267, 16, 289],⟨areaIndex (0,2,7),true,(230287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[236, 20, 266, 268, 12, 31],⟨areaIndex (2,6,7),true,(1859/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[237, 21, 267, 269, 4, 5],⟨areaIndex (4,5,7),false,(433807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[238, 22, 268, 270, 266, 12, 9],⟨areaIndex (5,6,7),true,(101013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[236, 21, 265, 269, 8, 18, 38],⟨areaIndex (0,5,7),true,(41187/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[192, 252, 27, 261, 20, 0],⟨areaIndex (0,5,8),true,(43829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[193, 253, 28, 262, 17, 269, 4],⟨areaIndex (2,6,8),true,(3473/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[194, 254, 29, 263, 16, 3],⟨areaIndex (5,6,8),true,(55933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 255, 9, 260, 297, 12, 7],⟨areaIndex (0,2,8),true,(338847/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 256],⟨areaIndex (2,3,5),true,(92903/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(92903/125000)⟩, ⟨areaIndex (0,2,8),true,(338847/1000000)⟩, ⟨areaIndex (5,6,8),true,(55933/500000)⟩,
   ⟨areaIndex (2,6,8),true,(3473/25000)⟩, ⟨areaIndex (0,5,8),true,(43829/250000)⟩, ⟨areaIndex (0,5,7),true,(41187/100000)⟩,
   ⟨areaIndex (5,6,7),true,(101013/500000)⟩, ⟨areaIndex (4,5,7),false,(433807/1000000)⟩, ⟨areaIndex (2,6,7),true,(1859/15625)⟩,
   ⟨areaIndex (0,2,7),true,(230287/1000000)⟩, ⟨areaIndex (2,7,8),true,(71687/500000)⟩, ⟨areaIndex (4,7,8),true,(22091/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[9, 30, 277],⟨areaIndex (0,2,3),true,(450327/1000000)⟩⟩, .regular ⟨.polynomial 40,[35, 5, 267],⟨areaIndex (0,3,5),true,(124499/250000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 293, 258],⟨areaIndex (0,5,9),true,(59787/100000)⟩⟩, .regular ⟨.polynomial 41,[280, 11, 268],⟨areaIndex (2,3,6),true,(19061/62500)⟩⟩,
   .regular ⟨.polynomial 42,[270, 32, 6],⟨areaIndex (3,5,6),true,(377989/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 280, 304, 282, 250],⟨areaIndex (0,2,7),true,(57583/250000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 279, 2, 282, 210],⟨areaIndex (2,4,6),true,(228839/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 282, 284, 283, 252],⟨areaIndex (2,5,7),true,(29563/100000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 283, 285, 1, 253],⟨areaIndex (2,6,7),true,(119007/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 266, 14, 275, 206],⟨areaIndex (0,5,8),true,(87803/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 267, 276, 16, 207],⟨areaIndex (5,6,8),true,(13993/125000)⟩⟩, .regular ⟨.polynomial 46,[307, 266, 34, 273, 261],⟨areaIndex (4,8,9),true,(158153/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(158153/1000000)⟩, ⟨areaIndex (5,6,8),true,(13993/125000)⟩, ⟨areaIndex (0,5,8),true,(87803/500000)⟩,
   ⟨areaIndex (2,6,7),true,(119007/1000000)⟩, ⟨areaIndex (2,5,7),true,(29563/100000)⟩, ⟨areaIndex (2,4,6),true,(228839/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(57583/250000)⟩, ⟨areaIndex (3,5,6),true,(377989/1000000)⟩, ⟨areaIndex (2,3,6),true,(19061/62500)⟩,
   ⟨areaIndex (0,5,9),true,(59787/100000)⟩, ⟨areaIndex (0,3,5),true,(124499/250000)⟩, ⟨areaIndex (0,2,3),true,(450327/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[34, 2, 282, 13, 12, 308, 24],⟨areaIndex (0,3,8),true,(230909/1000000)⟩⟩, .regular ⟨.polynomial 18,[267, 312, 36, 288, 304, 287, 255],⟨areaIndex (0,7,8),true,(280141/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 288, 271, 36, 280, 289, 26],⟨areaIndex (3,7,8),true,(8161/50000)⟩⟩, .regular ⟨.polynomial 59,[281, 35, 270, 37, 32, 289, 27],⟨areaIndex (3,8,9),true,(100839/500000)⟩⟩,
   .regular ⟨.polynomial 50,[319, 272, 303, 13, 217, 33, 262],⟨areaIndex (0,3,7),true,(25509/200000)⟩⟩, .regular ⟨.polynomial 21,[39, 273, 292, 34, 294, 32, 258],⟨areaIndex (3,4,7),true,(134623/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 7, 288, 21, 18, 279, 30],⟨areaIndex (3,6,8),true,(173523/1000000)⟩⟩, .regular ⟨.polynomial 51,[41, 275, 289, 290, 295, 283, 223],⟨areaIndex (4,7,9),true,(51079/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 3, 297],⟨areaIndex (0,2,3),true,(450877/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 11, 287],⟨areaIndex (0,3,5),true,(99903/200000)⟩⟩,
   .regular ⟨.polynomial 52,[318, 12, 284],⟨areaIndex (0,4,5),true,(180803/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 314, 277],⟨areaIndex (0,8,9),true,(466141/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(466141/1000000)⟩, ⟨areaIndex (0,4,5),true,(180803/500000)⟩, ⟨areaIndex (0,3,5),true,(99903/200000)⟩,
   ⟨areaIndex (0,2,3),true,(450877/1000000)⟩, ⟨areaIndex (4,7,9),true,(51079/500000)⟩, ⟨areaIndex (3,6,8),true,(173523/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(134623/1000000)⟩, ⟨areaIndex (0,3,7),true,(25509/200000)⟩, ⟨areaIndex (3,8,9),true,(100839/500000)⟩,
   ⟨areaIndex (3,7,8),true,(8161/50000)⟩, ⟨areaIndex (0,7,8),true,(280141/1000000)⟩, ⟨areaIndex (0,3,8),true,(230909/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[301, 299, 6],⟨areaIndex (2,3,4),true,(320623/1000000)⟩⟩, .regular ⟨.polynomial 31,[302, 16, 290],⟨areaIndex (2,3,6),true,(305007/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[301, 297, 6],⟨areaIndex (2,4,9),true,(144079/500000)⟩⟩, .regular ⟨.polynomial 32,[293, 8, 16],⟨areaIndex (3,5,6),true,(378467/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[294, 13, 285],⟨areaIndex (3,5,7),true,(17461/50000)⟩⟩, .regular ⟨.polynomial 33,[295, 13, 284],⟨areaIndex (3,5,9),true,(193839/500000)⟩⟩,
   .regular ⟨.polynomial 53,[292, 291, 19],⟨areaIndex (4,5,6),true,(37243/125000)⟩⟩, .regular ⟨.polynomial 54,[293, 19, 286],⟨areaIndex (4,5,9),true,(344153/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9],⟨areaIndex (0,2,5),true,(180803/500000)⟩⟩, .regular ⟨.polynomial 35,[33],⟨areaIndex (3,4,5),false,(32097/125000)⟩⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(679377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[288, 312, 18, 29, 331, 309, 304],⟨areaIndex (4,7,8),true,(27631/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(27631/250000)⟩, ⟨areaIndex (2,4,5),false,(679377/1000000)⟩, ⟨areaIndex (3,4,5),false,(32097/125000)⟩,
   ⟨areaIndex (0,2,5),true,(180803/500000)⟩, ⟨areaIndex (4,5,9),true,(344153/1000000)⟩, ⟨areaIndex (4,5,6),true,(37243/125000)⟩,
   ⟨areaIndex (3,5,9),true,(193839/500000)⟩, ⟨areaIndex (3,5,7),true,(17461/50000)⟩, ⟨areaIndex (3,5,6),true,(378467/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144079/500000)⟩, ⟨areaIndex (2,3,6),true,(305007/1000000)⟩, ⟨areaIndex (2,3,4),true,(320623/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[287, 298, 26, 332, 30, 311, 28],⟨areaIndex (2,7,8),true,(71707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[282, 19, 312, 314, 16, 336],⟨areaIndex (0,2,7),true,(46091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[283, 20, 313, 315, 12, 31],⟨areaIndex (2,6,7),true,(59507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[284, 21, 314, 316, 4, 5],⟨areaIndex (4,5,7),false,(86741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[285, 22, 315, 317, 313, 12, 9],⟨areaIndex (5,6,7),true,(202331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[283, 21, 312, 316, 8, 18, 38],⟨areaIndex (0,5,7),true,(207139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[239, 299, 27, 308, 20, 0],⟨areaIndex (0,5,8),true,(44091/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[240, 300, 28, 309, 17, 316, 4],⟨areaIndex (2,6,8),true,(69469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[241, 301, 29, 310, 16, 3],⟨areaIndex (5,6,8),true,(22419/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 302, 9, 307, 344, 12, 7],⟨areaIndex (0,2,8),true,(4243/12500)⟩⟩,
   .regular ⟨.polynomial 37,[9, 303],⟨areaIndex (2,3,5),true,(23227/31250)⟩⟩, .regular ⟨.polynomial 38,[9, 30, 324],⟨areaIndex (0,2,3),true,(451/1000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(451/1000)⟩, ⟨areaIndex (2,3,5),true,(23227/31250)⟩, ⟨areaIndex (0,2,8),true,(4243/12500)⟩,
   ⟨areaIndex (5,6,8),true,(22419/200000)⟩, ⟨areaIndex (2,6,8),true,(69469/500000)⟩, ⟨areaIndex (0,5,8),true,(44091/250000)⟩,
   ⟨areaIndex (0,5,7),true,(207139/500000)⟩, ⟨areaIndex (5,6,7),true,(202331/1000000)⟩, ⟨areaIndex (4,5,7),false,(86741/200000)⟩,
   ⟨areaIndex (2,6,7),true,(59507/500000)⟩, ⟨areaIndex (0,2,7),true,(46091/200000)⟩, ⟨areaIndex (2,7,8),true,(71707/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[35, 5, 314],⟨areaIndex (0,3,5),true,(500273/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 340, 305],⟨areaIndex (0,5,9),true,(300139/500000)⟩⟩,
   .regular ⟨.polynomial 41,[327, 11, 315],⟨areaIndex (2,3,6),true,(152507/500000)⟩⟩, .regular ⟨.polynomial 42,[317, 32, 6],⟨areaIndex (3,5,6),true,(189309/500000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 327, 351, 329, 297],⟨areaIndex (0,2,7),true,(115241/500000)⟩⟩, .regular ⟨.polynomial 11,[28, 326, 2, 329, 257],⟨areaIndex (2,4,6),true,(228879/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 329, 331, 330, 299],⟨areaIndex (2,5,7),true,(295639/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 330, 332, 1, 300],⟨areaIndex (2,6,7),true,(7439/62500)⟩⟩,
   .regular ⟨.polynomial 43,[7, 313, 14, 322, 253],⟨areaIndex (0,5,8),true,(176511/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 314, 323, 16, 254],⟨areaIndex (5,6,8),true,(28031/250000)⟩⟩,
   .regular ⟨.polynomial 46,[354, 313, 34, 320, 308],⟨areaIndex (4,8,9),true,(39543/250000)⟩⟩, .regular ⟨.polynomial 47,[34, 2, 329, 13, 12, 355, 24],⟨areaIndex (0,3,8),true,(231513/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(231513/1000000)⟩, ⟨areaIndex (4,8,9),true,(39543/250000)⟩, ⟨areaIndex (5,6,8),true,(28031/250000)⟩,
   ⟨areaIndex (0,5,8),true,(176511/1000000)⟩, ⟨areaIndex (2,6,7),true,(7439/62500)⟩, ⟨areaIndex (2,5,7),true,(295639/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(228879/1000000)⟩, ⟨areaIndex (0,2,7),true,(115241/500000)⟩, ⟨areaIndex (3,5,6),true,(189309/500000)⟩,
   ⟨areaIndex (2,3,6),true,(152507/500000)⟩, ⟨areaIndex (0,5,9),true,(300139/500000)⟩, ⟨areaIndex (0,3,5),true,(500273/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 18,[314, 359, 36, 335, 351, 334, 302],⟨areaIndex (0,7,8),true,(70039/250000)⟩⟩, .regular ⟨.polynomial 57,[32, 335, 318, 36, 327, 336, 26],⟨areaIndex (3,7,8),true,(163371/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[328, 35, 317, 37, 32, 336, 27],⟨areaIndex (3,8,9),true,(201843/1000000)⟩⟩, .regular ⟨.polynomial 50,[366, 319, 350, 13, 264, 33, 309],⟨areaIndex (0,3,7),true,(63911/500000)⟩⟩,
   .regular ⟨.polynomial 21,[39, 320, 339, 34, 341, 32, 305],⟨areaIndex (3,4,7),true,(134693/1000000)⟩⟩, .regular ⟨.polynomial 22,[40, 7, 335, 21, 18, 326, 30],⟨areaIndex (3,6,8),true,(2171/12500)⟩⟩,
   .regular ⟨.polynomial 51,[41, 322, 336, 337, 342, 330, 270],⟨areaIndex (4,7,9),true,(102173/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 3, 344],⟨areaIndex (0,2,3),true,(56413/125000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 11, 334],⟨areaIndex (0,3,5),true,(15657/31250)⟩⟩, .regular ⟨.polynomial 52,[365, 12, 331],⟨areaIndex (0,4,5),true,(362511/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 361, 324],⟨areaIndex (0,8,9),true,(116539/250000)⟩⟩, .regular ⟨.polynomial 30,[348, 346, 6],⟨areaIndex (2,3,4),true,(320693/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(320693/1000000)⟩, ⟨areaIndex (0,8,9),true,(116539/250000)⟩, ⟨areaIndex (0,4,5),true,(362511/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15657/31250)⟩, ⟨areaIndex (0,2,3),true,(56413/125000)⟩, ⟨areaIndex (4,7,9),true,(102173/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(2171/12500)⟩, ⟨areaIndex (3,4,7),true,(134693/1000000)⟩, ⟨areaIndex (0,3,7),true,(63911/500000)⟩,
   ⟨areaIndex (3,8,9),true,(201843/1000000)⟩, ⟨areaIndex (3,7,8),true,(163371/1000000)⟩, ⟨areaIndex (0,7,8),true,(70039/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[349, 16, 337],⟨areaIndex (2,3,6),true,(4766/15625)⟩⟩, .regular ⟨.polynomial 58,[348, 344, 6],⟨areaIndex (2,4,9),true,(288173/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[340, 8, 16],⟨areaIndex (3,5,6),true,(94701/250000)⟩⟩, .regular ⟨.polynomial 56,[341, 13, 332],⟨areaIndex (3,5,7),true,(349371/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[342, 13, 331],⟨areaIndex (3,5,9),true,(387843/1000000)⟩⟩, .regular ⟨.polynomial 53,[339, 338, 19],⟨areaIndex (4,5,6),true,(74531/250000)⟩⟩,
   .regular ⟨.polynomial 54,[340, 19, 333],⟨areaIndex (4,5,9),true,(86043/250000)⟩⟩, .regular ⟨.polynomial 55,[9],⟨areaIndex (0,2,5),true,(362511/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33],⟨areaIndex (3,4,5),false,(8023/31250)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(679307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[335, 359, 18, 29, 378, 356, 351],⟨areaIndex (4,7,8),true,(55281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[334, 345, 26, 379, 30, 358, 28],⟨areaIndex (2,7,8),true,(143437/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(143437/1000000)⟩, ⟨areaIndex (4,7,8),true,(55281/500000)⟩, ⟨areaIndex (2,4,5),false,(679307/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(8023/31250)⟩, ⟨areaIndex (0,2,5),true,(362511/1000000)⟩, ⟨areaIndex (4,5,9),true,(86043/250000)⟩,
   ⟨areaIndex (4,5,6),true,(74531/250000)⟩, ⟨areaIndex (3,5,9),true,(387843/1000000)⟩, ⟨areaIndex (3,5,7),true,(349371/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(94701/250000)⟩, ⟨areaIndex (2,4,9),true,(288173/1000000)⟩, ⟨areaIndex (2,3,6),true,(4766/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[329, 19, 359, 361, 16, 383],⟨areaIndex (0,2,7),true,(4611/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[330, 20, 360, 362, 12, 31],⟨areaIndex (2,6,7),true,(119027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[331, 21, 361, 363, 4, 5],⟨areaIndex (4,5,7),false,(433657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[332, 22, 362, 364, 360, 12, 9],⟨areaIndex (5,6,7),true,(101223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[330, 21, 359, 363, 8, 18, 38],⟨areaIndex (0,5,7),true,(207759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[286, 346, 27, 355, 20, 0],⟨areaIndex (0,5,8),true,(35379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[287, 347, 28, 356, 17, 363, 4],⟨areaIndex (2,6,8),true,(2171/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[288, 348, 29, 357, 16, 3],⟨areaIndex (5,6,8),true,(56091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 349, 9, 354, 391, 12, 7],⟨areaIndex (0,2,8),true,(10617/31250)⟩⟩, .regular ⟨.polynomial 37,[9, 350],⟨areaIndex (2,3,5),true,(743287/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 30, 371],⟨areaIndex (0,2,3),true,(112843/250000)⟩⟩, .regular ⟨.polynomial 40,[35, 5, 361],⟨areaIndex (0,3,5),true,(15669/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(15669/31250)⟩, ⟨areaIndex (0,2,3),true,(112843/250000)⟩, ⟨areaIndex (2,3,5),true,(743287/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(10617/31250)⟩, ⟨areaIndex (5,6,8),true,(56091/500000)⟩, ⟨areaIndex (2,6,8),true,(2171/15625)⟩,
   ⟨areaIndex (0,5,8),true,(35379/200000)⟩, ⟨areaIndex (0,5,7),true,(207759/500000)⟩, ⟨areaIndex (5,6,7),true,(101223/500000)⟩,
   ⟨areaIndex (4,5,7),false,(433657/1000000)⟩, ⟨areaIndex (2,6,7),true,(119027/1000000)⟩, ⟨areaIndex (0,2,7),true,(4611/20000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 0,[7, 387, 352],⟨areaIndex (0,5,9),true,(300759/500000)⟩⟩, .regular ⟨.polynomial 41,[374, 11, 362],⟨areaIndex (2,3,6),true,(305027/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[364, 32, 6],⟨areaIndex (3,5,6),true,(189431/500000)⟩⟩, .regular ⟨.polynomial 8,[4, 374, 398, 376, 344],⟨areaIndex (0,2,7),true,(46113/200000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 373, 2, 376, 304],⟨areaIndex (2,4,6),true,(114447/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 376, 378, 377, 346],⟨areaIndex (2,5,7),true,(73911/250000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 377, 379, 1, 347],⟨areaIndex (2,6,7),true,(119031/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 360, 14, 369, 300],⟨areaIndex (0,5,8),true,(176969/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 361, 370, 16, 301],⟨areaIndex (5,6,8),true,(56097/500000)⟩⟩, .regular ⟨.polynomial 46,[401, 360, 34, 367, 355],⟨areaIndex (4,8,9),true,(4943/31250)⟩⟩,
   .regular ⟨.polynomial 47,[34, 2, 376, 13, 12, 402, 24],⟨areaIndex (0,3,8),true,(28977/125000)⟩⟩, .regular ⟨.polynomial 18,[361, 406, 36, 382, 398, 381, 349],⟨areaIndex (0,7,8),true,(280159/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(280159/1000000)⟩, ⟨areaIndex (0,3,8),true,(28977/125000)⟩, ⟨areaIndex (4,8,9),true,(4943/31250)⟩,
   ⟨areaIndex (5,6,8),true,(56097/500000)⟩, ⟨areaIndex (0,5,8),true,(176969/1000000)⟩, ⟨areaIndex (2,6,7),true,(119031/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(73911/250000)⟩, ⟨areaIndex (2,4,6),true,(114447/500000)⟩, ⟨areaIndex (0,2,7),true,(46113/200000)⟩,
   ⟨areaIndex (3,5,6),true,(189431/500000)⟩, ⟨areaIndex (2,3,6),true,(305027/1000000)⟩, ⟨areaIndex (0,5,9),true,(300759/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[32, 382, 365, 36, 374, 383, 26],⟨areaIndex (3,7,8),true,(40861/250000)⟩⟩, .regular ⟨.polynomial 59,[375, 35, 364, 37, 32, 383, 27],⟨areaIndex (3,8,9),true,(100963/500000)⟩⟩,
   .regular ⟨.polynomial 50,[413, 366, 397, 13, 311, 33, 356],⟨areaIndex (0,3,7),true,(25593/200000)⟩⟩, .regular ⟨.polynomial 21,[39, 367, 386, 34, 388, 32, 352],⟨areaIndex (3,4,7),true,(5389/40000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 7, 382, 21, 18, 373, 30],⟨areaIndex (3,6,8),true,(86873/500000)⟩⟩, .regular ⟨.polynomial 51,[41, 369, 383, 384, 389, 377, 317],⟨areaIndex (4,7,9),true,(5109/50000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 3, 391],⟨areaIndex (0,2,3),true,(45153/100000)⟩⟩, .regular ⟨.polynomial 25,[8, 11, 381],⟨areaIndex (0,3,5),true,(100357/200000)⟩⟩,
   .regular ⟨.polynomial 52,[412, 12, 378],⟨areaIndex (0,4,5),true,(362969/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 408, 371],⟨areaIndex (0,8,9),true,(466159/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[395, 393, 6],⟨areaIndex (2,3,4),true,(12829/40000)⟩⟩, .regular ⟨.polynomial 31,[396, 16, 384],⟨areaIndex (2,3,6),true,(305031/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(305031/1000000)⟩, ⟨areaIndex (2,3,4),true,(12829/40000)⟩, ⟨areaIndex (0,8,9),true,(466159/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(362969/1000000)⟩, ⟨areaIndex (0,3,5),true,(100357/200000)⟩, ⟨areaIndex (0,2,3),true,(45153/100000)⟩,
   ⟨areaIndex (4,7,9),true,(5109/50000)⟩, ⟨areaIndex (3,6,8),true,(86873/500000)⟩, ⟨areaIndex (3,4,7),true,(5389/40000)⟩,
   ⟨areaIndex (0,3,7),true,(25593/200000)⟩, ⟨areaIndex (3,8,9),true,(100963/500000)⟩, ⟨areaIndex (3,7,8),true,(40861/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 58,[395, 391, 6],⟨areaIndex (2,4,9),true,(14409/50000)⟩⟩, .regular ⟨.polynomial 32,[387, 8, 16],⟨areaIndex (3,5,6),true,(18947/50000)⟩⟩,
   .regular ⟨.polynomial 56,[388, 13, 379],⟨areaIndex (3,5,7),true,(87361/250000)⟩⟩, .regular ⟨.polynomial 33,[389, 13, 378],⟨areaIndex (3,5,9),true,(193963/500000)⟩⟩,
   .regular ⟨.polynomial 53,[386, 385, 19],⟨areaIndex (4,5,6),true,(149097/500000)⟩⟩, .regular ⟨.polynomial 54,[387, 19, 380],⟨areaIndex (4,5,9),true,(21511/62500)⟩⟩,
   .regular ⟨.polynomial 55,[9],⟨areaIndex (0,2,5),true,(362969/1000000)⟩⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(27171/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[379, 390, 24, 424, 28, 403, 26],⟨areaIndex (2,7,8),true,(2869/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[374, 17, 404, 406, 14, 428],⟨areaIndex (0,2,7),true,(1153/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[375, 18, 405, 407, 10, 29],⟨areaIndex (2,6,7),true,(14879/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[376, 19, 406, 408, 404, 9, 6],⟨areaIndex (5,6,7),true,(50623/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(50623/250000)⟩, ⟨areaIndex (2,6,7),true,(14879/125000)⟩, ⟨areaIndex (0,2,7),true,(1153/5000)⟩,
   ⟨areaIndex (2,7,8),true,(2869/20000)⟩, ⟨areaIndex (2,4,5),false,(27171/40000)⟩, ⟨areaIndex (0,2,5),true,(362969/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(21511/62500)⟩, ⟨areaIndex (4,5,6),true,(149097/500000)⟩, ⟨areaIndex (3,5,9),true,(193963/500000)⟩,
   ⟨areaIndex (3,5,7),true,(87361/250000)⟩, ⟨areaIndex (3,5,6),true,(18947/50000)⟩, ⟨areaIndex (2,4,9),true,(14409/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[374, 18, 403, 407, 5, 15, 35],⟨areaIndex (0,5,7),true,(8323/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[330, 390, 24, 399, 17, 0],⟨areaIndex (0,5,8),true,(44291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[331, 391, 25, 400, 14, 407, 3],⟨areaIndex (2,6,8),true,(69473/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[332, 392, 26, 401, 13, 3],⟨areaIndex (5,6,8),true,(56109/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 393],⟨areaIndex (2,3,5),true,(7433/10000)⟩⟩, .regular ⟨.polynomial 38,[7, 26, 414],⟨areaIndex (0,2,3),true,(90313/200000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 4, 404],⟨areaIndex (0,3,5),true,(25099/50000)⟩⟩, .regular ⟨.polynomial 0,[6, 430, 395],⟨areaIndex (0,5,9),true,(12043/20000)⟩⟩,
   .regular ⟨.polynomial 41,[417, 9, 405],⟨areaIndex (2,3,6),true,(38129/125000)⟩⟩, .regular ⟨.polynomial 42,[407, 28, 5],⟨areaIndex (3,5,6),true,(94741/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 417, 441, 419, 387],⟨areaIndex (0,2,7),true,(14413/62500)⟩⟩, .regular ⟨.polynomial 11,[24, 416, 2, 419, 347],⟨areaIndex (2,4,6),true,(228901/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(228901/1000000)⟩, ⟨areaIndex (0,2,7),true,(14413/62500)⟩, ⟨areaIndex (3,5,6),true,(94741/250000)⟩,
   ⟨areaIndex (2,3,6),true,(38129/125000)⟩, ⟨areaIndex (0,5,9),true,(12043/20000)⟩, ⟨areaIndex (0,3,5),true,(25099/50000)⟩,
   ⟨areaIndex (0,2,3),true,(90313/200000)⟩, ⟨areaIndex (2,3,5),true,(7433/10000)⟩, ⟨areaIndex (5,6,8),true,(56109/500000)⟩,
   ⟨areaIndex (2,6,8),true,(69473/500000)⟩, ⟨areaIndex (0,5,8),true,(44291/250000)⟩, ⟨areaIndex (0,5,7),true,(8323/20000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 12,[7, 419, 421, 420, 389],⟨areaIndex (2,5,7),true,(295647/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 420, 422, 1, 390],⟨areaIndex (2,6,7),true,(119033/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 403, 13, 412, 343],⟨areaIndex (0,5,8),true,(177201/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 404, 413, 15, 344],⟨areaIndex (5,6,8),true,(56111/500000)⟩⟩,
   .regular ⟨.polynomial 46,[444, 403, 30, 410, 398],⟨areaIndex (4,8,9),true,(158177/1000000)⟩⟩, .regular ⟨.polynomial 57,[26, 423, 406, 30, 415, 424, 21],⟨areaIndex (3,7,8),true,(81739/500000)⟩⟩,
   .regular ⟨.polynomial 59,[416, 29, 405, 31, 26, 424, 22],⟨areaIndex (3,8,9),true,(100983/500000)⟩⟩, .regular ⟨.polynomial 21,[32, 407, 426, 27, 428, 25, 392],⟨areaIndex (3,4,7),true,(134741/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[33, 4, 422, 17, 15, 413, 24],⟨areaIndex (3,6,8),true,(6951/40000)⟩⟩, .regular ⟨.polynomial 51,[34, 409, 423, 424, 429, 417, 357],⟨areaIndex (4,7,9),true,(102183/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[450, 7, 416],⟨areaIndex (0,4,5),true,(363201/1000000)⟩⟩, .regular ⟨.polynomial 30,[432, 430, 3],⟨areaIndex (2,3,4),true,(320741/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(320741/1000000)⟩, ⟨areaIndex (0,4,5),true,(363201/1000000)⟩, ⟨areaIndex (4,7,9),true,(102183/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(6951/40000)⟩, ⟨areaIndex (3,4,7),true,(134741/1000000)⟩, ⟨areaIndex (3,8,9),true,(100983/500000)⟩,
   ⟨areaIndex (3,7,8),true,(81739/500000)⟩, ⟨areaIndex (4,8,9),true,(158177/1000000)⟩, ⟨areaIndex (5,6,8),true,(56111/500000)⟩,
   ⟨areaIndex (0,5,8),true,(177201/1000000)⟩, ⟨areaIndex (2,6,7),true,(119033/1000000)⟩, ⟨areaIndex (2,5,7),true,(295647/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[433, 10, 421],⟨areaIndex (2,3,6),true,(305033/1000000)⟩⟩, .regular ⟨.polynomial 58,[432, 428, 3],⟨areaIndex (2,4,9),true,(288183/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[424, 5, 10],⟨areaIndex (3,5,6),true,(378997/1000000)⟩⟩, .regular ⟨.polynomial 56,[425, 9, 416],⟨areaIndex (3,5,7),true,(174739/500000)⟩⟩,
   .regular ⟨.polynomial 33,[426, 9, 415],⟨areaIndex (3,5,9),true,(193983/500000)⟩⟩, .regular ⟨.polynomial 53,[423, 422, 13],⟨areaIndex (4,5,6),true,(149111/500000)⟩⟩,
   .regular ⟨.polynomial 54,[424, 13, 417],⟨areaIndex (4,5,9),true,(344177/1000000)⟩⟩, .regular ⟨.polynomial 55,[8],⟨areaIndex (0,2,5),true,(363201/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(679259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[416, 427, 18, 461, 22, 440, 20],⟨areaIndex (2,7,8),true,(143457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[411, 14, 441, 443, 9, 22],⟨areaIndex (2,6,7),true,(59517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[412, 15, 442, 444, 440, 8, 5],⟨areaIndex (5,6,7),true,(202511/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(202511/1000000)⟩, ⟨areaIndex (2,6,7),true,(59517/500000)⟩, ⟨areaIndex (2,7,8),true,(143457/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(679259/1000000)⟩, ⟨areaIndex (0,2,5),true,(363201/1000000)⟩, ⟨areaIndex (4,5,9),true,(344177/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(149111/500000)⟩, ⟨areaIndex (3,5,9),true,(193983/500000)⟩, ⟨areaIndex (3,5,7),true,(174739/500000)⟩,
   ⟨areaIndex (3,5,6),true,(378997/1000000)⟩, ⟨areaIndex (2,4,9),true,(288183/1000000)⟩, ⟨areaIndex (2,3,6),true,(305033/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[410, 14, 439, 443, 4, 13, 28],⟨areaIndex (0,5,7),true,(416471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[366, 426, 19, 435, 10, 1],⟨areaIndex (5,6,8),true,(14029/125000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 427],⟨areaIndex (2,3,5),true,(743307/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 462, 427],⟨areaIndex (0,5,9),true,(602471/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[449, 5, 437],⟨areaIndex (2,3,6),true,(152517/500000)⟩⟩, .regular ⟨.polynomial 42,[439, 20, 3],⟨areaIndex (3,5,6),true,(379007/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 447, 1, 450, 378],⟨areaIndex (2,4,6),true,(28613/125000)⟩⟩, .regular ⟨.polynomial 44,[1, 432, 441, 7, 372],⟨areaIndex (5,6,8),true,(56117/500000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 450, 433, 20, 442, 451, 11],⟨areaIndex (3,7,8),true,(32699/200000)⟩⟩, .regular ⟨.polynomial 59,[443, 19, 432, 21, 16, 451, 12],⟨areaIndex (3,8,9),true,(40397/200000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 434, 453, 17, 455, 15, 419],⟨areaIndex (3,4,7),true,(33687/250000)⟩⟩, .regular ⟨.polynomial 51,[23, 435, 449, 450, 455, 443, 383],⟨areaIndex (4,7,9),true,(20437/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(20437/200000)⟩, ⟨areaIndex (3,4,7),true,(33687/250000)⟩, ⟨areaIndex (3,8,9),true,(40397/200000)⟩,
   ⟨areaIndex (3,7,8),true,(32699/200000)⟩, ⟨areaIndex (5,6,8),true,(56117/500000)⟩, ⟨areaIndex (2,4,6),true,(28613/125000)⟩,
   ⟨areaIndex (3,5,6),true,(379007/1000000)⟩, ⟨areaIndex (2,3,6),true,(152517/500000)⟩, ⟨areaIndex (0,5,9),true,(602471/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(743307/1000000)⟩, ⟨areaIndex (5,6,8),true,(14029/125000)⟩, ⟨areaIndex (0,5,7),true,(416471/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[457, 455, 1],⟨areaIndex (2,3,4),true,(80187/250000)⟩⟩, .regular ⟨.polynomial 58,[456, 452, 1],⟨areaIndex (2,4,9),true,(57637/200000)⟩⟩,
   .regular ⟨.polynomial 33,[448, 4, 437],⟨areaIndex (3,5,9),true,(77597/200000)⟩⟩, .regular ⟨.polynomial 53,[445, 444, 7],⟨areaIndex (4,5,6),true,(149117/500000)⟩⟩,
   .regular ⟨.polynomial 35,[13],⟨areaIndex (3,4,5),false,(256693/1000000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(169813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[431, 7, 461, 463, 0, 1],⟨areaIndex (4,5,7),false,(433617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[384, 444, 10, 453, 6, 1, 462],⟨areaIndex (2,4,8),false,(337203/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(337203/1000000)⟩, ⟨areaIndex (4,5,7),false,(433617/1000000)⟩, ⟨areaIndex (2,4,5),false,(169813/250000)⟩,
   ⟨areaIndex (3,4,5),false,(256693/1000000)⟩, ⟨areaIndex (4,5,6),true,(149117/500000)⟩, ⟨areaIndex (3,5,9),true,(77597/200000)⟩,
   ⟨areaIndex (2,4,9),true,(57637/200000)⟩, ⟨areaIndex (2,3,4),true,(80187/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(602471/1000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(169813/250000)⟩, ⟨areaIndex (2,4,6),true,(28613/125000)⟩,
   ⟨areaIndex (2,4,8),false,(337203/1000000)⟩, ⟨areaIndex (2,4,9),true,(57637/200000)⟩, ⟨areaIndex (3,5,9),true,(77597/200000)⟩,
   ⟨areaIndex (4,5,6),true,(149117/500000)⟩, ⟨areaIndex (4,5,7),false,(433617/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmStage0
