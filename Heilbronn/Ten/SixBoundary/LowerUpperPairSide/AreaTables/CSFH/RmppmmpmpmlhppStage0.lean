module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhppStage0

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (1,4,6) true,
   Bracket.fact (1,6,7) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(141821607479/250000000000)⟩, ⟨areaIndex (3,5,9),false,(99410471/125000000)⟩, ⟨areaIndex (2,8,9),false,(21681389649/40000000000)⟩,
   ⟨areaIndex (2,5,9),false,(726674026621/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(834313876289/2000000000000)⟩, ⟨areaIndex (2,4,5),false,(188654360269/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(945795601/1000000000)⟩, ⟨areaIndex (2,3,4),false,(834313393647/2000000000000)⟩, ⟨areaIndex (1,4,5),false,(89459/125000)⟩,
   ⟨areaIndex (1,2,4),false,(187937/250000)⟩, ⟨areaIndex (0,3,4),false,(594984247473/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(1373358241739/2000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(751744673297/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(840281172089/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(834598658549/1000000000000)⟩,
   ⟨areaIndex (0,1,8),false,(138702764251/400000000000)⟩, ⟨areaIndex (0,1,5),false,(176318985979/500000000000)⟩, ⟨areaIndex (0,1,4),false,(2107864511/4000000000)⟩,
   ⟨areaIndex (0,1,3),false,(301292999143/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(269676011417/2000000000000)⟩, ⟨areaIndex (4,7,8),true,(207721068703/2000000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(415349670307/2000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(291421681531/500000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(3044039087/16000000000)⟩,
   ⟨areaIndex (1,5,7),true,(30155074103/100000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(226140872047/500000000000)⟩,
   ⟨areaIndex (1,3,8),true,(2841185721/8000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(338962757319/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(1253841/4000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(328537/1000000)⟩, ⟨areaIndex (0,3,4),true,(29730047433/125000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(1165686123711/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(202507755603/500000000000)⟩, ⟨areaIndex (0,1,9),true,(6734703129/62500000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (141821607479/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (89459/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (594984247473/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1373358241739/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (751744673297/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (840281172089/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (138702764251/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (176318985979/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (2107864511/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (301292999143/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (3044039087/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (30155074103/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (338962757319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (1253841/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (328537/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (6734703129/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,8) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,4) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,8,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (2,3,4) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (2,5,9) 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .fan (4,5,7) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (4,5,9) 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨0,1,4,5,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨1,0,3,5,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨1,0,5,6,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨1,0,5,6,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨6,0,1,4,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨6,0,1,5,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 6 0 2 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 6 3 5 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 4 3 7 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 0 3 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 4 0 1 5 6

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 7 0 1 2 4

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 6 0 1 2 3

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 7 1 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 6 0 1 2 4

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 9 2 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,4,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,5,6)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,6,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,5,6)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,5,6,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,6,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,3,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[(0,1,5),(0,1,8)]), ((-2697/5000),[(0,1,5)]), ((-2697/5000),[(0,5,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 1) (c := 8) (d := 5) (sg := true) (ps := [6]) (i := 0) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-1),[(0,5,6)]), ((1),[(4,5,6)]), ((-449/1000),[])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,6,4,5)) (ps := [8]) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,2,8) 6

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,2,3) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,5,6) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,4,5,6⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 8 1 2 5 6

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 3 4 7 8 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 5 8 0 1 3 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 5 8 2 3 4 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,2,5,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,4,5,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,5,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (1,4,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (2,3,5) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 6 8 2 3 4 5

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 7 9 0 1 2 4

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,2,5,8)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,5,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (3,5,6,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (4,5,6,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (1,3,5) 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (3,5,7) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨1,0,2,6,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨5,2,4,6,8⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,2,4,5,6⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 1 6 0 2 5 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 1 8 2 3 4 5

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (0,4,5,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (1,3,5,8)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (0,4,5) 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (2,3,6) 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (2,3,8) 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (4,5,6) 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨8,0,1,2,5⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 4 8 2 3 5 6

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 5 6 0 1 2 3

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨1,2,5,6,8⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .affine (0,1,2,8)

def clause111 : Clause := [(relation111.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 67, 58],⟨areaIndex (1,4,6),false,(340967/1000000)⟩⟩, .regular ⟨.polynomial 1,[17, 68, 47],⟨areaIndex (0,5,6),false,(83319/500000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 69, 57],⟨areaIndex (1,6,8),false,(160757/1000000)⟩⟩, .regular ⟨.polynomial 3,[16, 65, 61],⟨areaIndex (2,4,6),false,(327141/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 47, 25],⟨areaIndex (1,5,9),true,(9751/20000)⟩⟩, .regular ⟨.polynomial 5,[49, 48, 24],⟨areaIndex (1,8,9),true,(94063/250000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 46, 43],⟨areaIndex (3,4,7),false,(231157/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 42, 28],⟨areaIndex (2,5,7),false,(21627/40000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 33, 30],⟨areaIndex (4,5,7),true,(14493/50000)⟩⟩, .regular ⟨.polynomial 9,[36, 33, 29],⟨areaIndex (4,5,9),true,(160419/500000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 70, 78, 74, 22],⟨areaIndex (0,1,3),true,(2387/12500)⟩⟩, .regular ⟨.polynomial 11,[79, 69, 78, 70, 9],⟨areaIndex (0,1,4),true,(311417/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(311417/1000000)⟩, ⟨areaIndex (0,1,3),true,(2387/12500)⟩, ⟨areaIndex (4,5,9),true,(160419/500000)⟩,
   ⟨areaIndex (4,5,7),true,(14493/50000)⟩, ⟨areaIndex (2,5,7),false,(21627/40000)⟩, ⟨areaIndex (3,4,7),false,(231157/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(94063/250000)⟩, ⟨areaIndex (1,5,9),true,(9751/20000)⟩, ⟨areaIndex (2,4,6),false,(327141/500000)⟩,
   ⟨areaIndex (1,6,8),false,(160757/1000000)⟩, ⟨areaIndex (0,5,6),false,(83319/500000)⟩, ⟨areaIndex (1,4,6),false,(340967/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[81, 62, 80, 65, 30],⟨areaIndex (1,2,5),true,(46761/200000)⟩⟩, .regular ⟨.polynomial 13,[2, 59, 80, 63, 29],⟨areaIndex (1,3,6),true,(57287/250000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 11, 80, 60, 81],⟨areaIndex (1,5,8),false,(1033/3125)⟩⟩, .regular ⟨.polynomial 15,[82, 10, 80, 61, 31],⟨areaIndex (1,6,9),true,(156997/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[80, 53, 79, 56, 23],⟨areaIndex (0,2,7),true,(220231/1000000)⟩⟩, .regular ⟨.polynomial 17,[70, 55, 4, 59, 23],⟨areaIndex (1,2,4),true,(120451/500000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 55, 0, 58, 25],⟨areaIndex (1,2,7),true,(23181/200000)⟩⟩, .regular ⟨.polynomial 19,[60, 56, 59, 57, 26],⟨areaIndex (2,5,7),true,(17791/62500)⟩⟩,
   .regular ⟨.polynomial 20,[70, 40, 15, 50, 21],⟨areaIndex (1,5,8),true,(136289/1000000)⟩⟩, .regular ⟨.polynomial 21,[59, 43, 1, 48, 21],⟨areaIndex (2,5,8),true,(17777/125000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 50, 80, 68, 20],⟨areaIndex (1,4,6),true,(207611/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 22, 81, 69, 90],⟨areaIndex (4,5,6),false,(517947/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(517947/1000000)⟩, ⟨areaIndex (1,4,6),true,(207611/1000000)⟩, ⟨areaIndex (2,5,8),true,(17777/125000)⟩,
   ⟨areaIndex (1,5,8),true,(136289/1000000)⟩, ⟨areaIndex (2,5,7),true,(17791/62500)⟩, ⟨areaIndex (1,2,7),true,(23181/200000)⟩,
   ⟨areaIndex (1,2,4),true,(120451/500000)⟩, ⟨areaIndex (0,2,7),true,(220231/1000000)⟩, ⟨areaIndex (1,6,9),true,(156997/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(1033/3125)⟩, ⟨areaIndex (1,3,6),true,(57287/250000)⟩, ⟨areaIndex (1,2,5),true,(46761/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[91, 47, 79, 70, 21],⟨areaIndex (0,5,6),true,(107603/1000000)⟩⟩, .regular ⟨.polynomial 23,[92, 48, 80, 71, 23],⟨areaIndex (1,6,8),true,(20761/200000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 23, 81, 72, 93],⟨areaIndex (5,6,8),false,(97523/500000)⟩⟩, .regular ⟨.polynomial 24,[67, 18, 64, 58, 19],⟨areaIndex (3,4,7),true,(12231/125000)⟩⟩,
   .regular ⟨.polynomial 25,[76, 48, 22, 58, 13],⟨areaIndex (3,8,9),true,(51443/250000)⟩⟩, .regular ⟨.polynomial 26,[92, 75, 67, 96, 88, 81, 28],⟨areaIndex (0,2,5),true,(394043/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[60, 14, 50, 16, 1, 76, 27],⟨areaIndex (3,5,9),true,(342431/1000000)⟩⟩, .regular ⟨.polynomial 28,[50, 73, 2, 68, 60, 67, 35],⟨areaIndex (3,7,8),true,(38593/250000)⟩⟩,
   .regular ⟨.polynomial 29,[93, 10, 65, 2, 89, 73, 37],⟨areaIndex (0,3,8),true,(35783/200000)⟩⟩, .regular ⟨.polynomial 30,[79, 94, 8, 84, 100, 67, 49],⟨areaIndex (3,4,6),true,(182899/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[103, 6, 97, 83, 22, 74, 43],⟨areaIndex (0,3,7),true,(24547/200000)⟩⟩, .regular ⟨.polynomial 32,[104, 1, 88, 93, 99, 12, 31],⟨areaIndex (0,1,3),true,(19417/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(19417/100000)⟩, ⟨areaIndex (0,3,7),true,(24547/200000)⟩, ⟨areaIndex (3,4,6),true,(182899/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(35783/200000)⟩, ⟨areaIndex (3,7,8),true,(38593/250000)⟩, ⟨areaIndex (3,5,9),true,(342431/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(394043/1000000)⟩, ⟨areaIndex (3,8,9),true,(51443/250000)⟩, ⟨areaIndex (3,4,7),true,(12231/125000)⟩,
   ⟨areaIndex (5,6,8),false,(97523/500000)⟩, ⟨areaIndex (1,6,8),true,(20761/200000)⟩, ⟨areaIndex (0,5,6),true,(107603/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[89, 27, 86, 73, 23, 8, 42],⟨areaIndex (1,4,7),true,(88177/500000)⟩⟩, .regular ⟨.polynomial 34,[106, 65, 19, 12, 100, 83, 54],⟨areaIndex (2,5,6),true,(20129/100000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 59, 75, 7, 78, 28, 41],⟨areaIndex (3,4,7),true,(120591/1000000)⟩⟩, .regular ⟨.polynomial 36,[106, 97, 16],⟨areaIndex (0,1,4),true,(393611/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[107, 15, 86],⟨areaIndex (0,1,5),true,(293603/1000000)⟩⟩, .regular ⟨.polynomial 38,[108, 96, 15],⟨areaIndex (0,1,8),true,(57961/200000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 7, 82],⟨areaIndex (0,2,3),true,(217983/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 99, 73],⟨areaIndex (0,3,5),true,(72983/200000)⟩⟩,
   .regular ⟨.polynomial 41,[102, 42, 20],⟨areaIndex (0,4,5),false,(118317/200000)⟩⟩, .regular ⟨.polynomial 42,[43, 100, 18],⟨areaIndex (0,5,8),false,(67171/250000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 95, 86],⟨areaIndex (1,2,3),true,(60381/200000)⟩⟩, .regular ⟨.polynomial 44,[93, 44, 20],⟨areaIndex (1,5,8),false,(262803/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(262803/1000000)⟩, ⟨areaIndex (1,2,3),true,(60381/200000)⟩, ⟨areaIndex (0,5,8),false,(67171/250000)⟩,
   ⟨areaIndex (0,4,5),false,(118317/200000)⟩, ⟨areaIndex (0,3,5),true,(72983/200000)⟩, ⟨areaIndex (0,2,3),true,(217983/500000)⟩,
   ⟨areaIndex (0,1,8),true,(57961/200000)⟩, ⟨areaIndex (0,1,5),true,(293603/1000000)⟩, ⟨areaIndex (0,1,4),true,(393611/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120591/1000000)⟩, ⟨areaIndex (2,5,6),true,(20129/100000)⟩, ⟨areaIndex (1,4,7),true,(88177/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[88, 85, 9],⟨areaIndex (2,3,4),true,(306591/1000000)⟩⟩, .regular ⟨.polynomial 45,[56, 86, 10],⟨areaIndex (2,3,7),false,(101783/500000)⟩⟩,
   .regular ⟨.polynomial 46,[80, 18, 72],⟨areaIndex (3,5,7),true,(85093/250000)⟩⟩, .support 47 ⟨areaIndex (0,1,5), areaIndex (0,1,8), areaIndex (0,5,8), (2697/5000)⟩ [10, 66] ⟨areaIndex (0,5,8),true,(52429/500000)⟩,
   .regular ⟨.polynomial 48,[50],⟨areaIndex (4,5,6),true,(141181/500000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (1,2,5),true,(60381/200000)⟩⟩,
   .regular ⟨.polynomial 50,[88],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 50,[96],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 51,[7],⟨areaIndex (2,4,5),false,(693409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[73, 103, 32, 124, 126, 3],⟨areaIndex (1,2,6),true,(52073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[74, 104, 33, 125, 22, 108],⟨areaIndex (1,3,6),true,(114997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[75, 105, 34, 126, 19, 106],⟨areaIndex (1,4,6),true,(55771/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(55771/250000)⟩, ⟨areaIndex (1,3,6),true,(114997/500000)⟩, ⟨areaIndex (1,2,6),true,(52073/500000)⟩,
   ⟨areaIndex (2,4,5),false,(693409/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(60381/200000)⟩, ⟨areaIndex (4,5,6),true,(141181/500000)⟩, ⟨areaIndex (0,5,8),true,(52429/500000)⟩,
   ⟨areaIndex (3,5,7),true,(85093/250000)⟩, ⟨areaIndex (2,3,7),false,(101783/500000)⟩, ⟨areaIndex (2,3,4),true,(306591/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,1,8, false⟩,[76, 106, 35, 127, 18, 39],⟨areaIndex (1,6,8),true,(28093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[77, 107, 36, 128, 18, 14, 102],⟨areaIndex (2,3,6),true,(220333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[78, 108, 37, 129, 125, 44, 100],⟨areaIndex (2,4,6),true,(421259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[79, 109, 38, 130, 28, 112, 12],⟨areaIndex (3,6,7),true,(519/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[80, 110, 39, 131, 19, 72],⟨areaIndex (4,5,6),false,(247103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,5, false⟩,[80, 4, 120, 132, 21, 115, 95],⟨areaIndex (3,5,6),true,(168997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,8, false⟩,[81, 5, 121, 133, 33, 114],⟨areaIndex (3,6,8),true,(15323/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[80, 4, 125, 129, 81, 74],⟨areaIndex (2,3,6),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[23, 95, 16, 125, 51, 105, 48],⟨areaIndex (2,7,8),true,(14313/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[24, 96, 17, 126, 34, 30, 18],⟨areaIndex (3,7,8),true,(77739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[77, 31, 107, 110, 139, 34, 30],⟨areaIndex (0,1,7),true,(45643/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[78, 32, 108, 111, 28, 134],⟨areaIndex (0,2,7),true,(227131/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(227131/1000000)⟩, ⟨areaIndex (0,1,7),true,(45643/250000)⟩, ⟨areaIndex (3,7,8),true,(77739/500000)⟩,
   ⟨areaIndex (2,7,8),true,(14313/100000)⟩, ⟨areaIndex (2,3,6),false,(696027/1000000)⟩, ⟨areaIndex (3,6,8),true,(15323/100000)⟩,
   ⟨areaIndex (3,5,6),true,(168997/500000)⟩, ⟨areaIndex (4,5,6),false,(247103/500000)⟩, ⟨areaIndex (3,6,7),true,(519/3125)⟩,
   ⟨areaIndex (2,4,6),true,(421259/1000000)⟩, ⟨areaIndex (2,3,6),true,(220333/500000)⟩, ⟨areaIndex (1,6,8),true,(28093/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[79, 33, 109, 112, 18, 122, 119],⟨areaIndex (1,5,7),true,(209629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[80, 34, 110, 113, 15, 14, 13],⟨areaIndex (1,6,7),true,(79359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[81, 35, 111, 114, 12, 11],⟨areaIndex (2,6,7),true,(38431/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[82, 36, 112, 115, 20, 109],⟨areaIndex (3,5,7),false,(240929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[83, 37, 113, 116, 19, 20],⟨areaIndex (4,5,7),false,(226227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[84, 38, 114, 117, 39, 11, 24],⟨areaIndex (5,6,7),true,(3123/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[23, 27, 58, 118, 31, 24],⟨areaIndex (1,2,7),true,(62853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[11, 15, 4, 119, 115, 112, 105],⟨areaIndex (4,7,8),true,(60181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[82, 99, 115, 11, 31, 113, 112],⟨areaIndex (3,4,7),true,(129647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 103, 11, 111, 131, 8],⟨areaIndex (1,5,8),true,(211759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[6, 104, 12, 112, 27, 32],⟨areaIndex (2,3,8),false,(298091/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[7, 105, 13, 113, 34, 26, 120],⟨areaIndex (2,4,8),false,(348627/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(348627/1000000)⟩, ⟨areaIndex (2,3,8),false,(298091/500000)⟩, ⟨areaIndex (1,5,8),true,(211759/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129647/1000000)⟩, ⟨areaIndex (4,7,8),true,(60181/500000)⟩, ⟨areaIndex (1,2,7),true,(62853/500000)⟩,
   ⟨areaIndex (5,6,7),true,(3123/12500)⟩, ⟨areaIndex (4,5,7),false,(226227/500000)⟩, ⟨areaIndex (3,5,7),false,(240929/500000)⟩,
   ⟨areaIndex (2,6,7),true,(38431/200000)⟩, ⟨areaIndex (1,6,7),true,(79359/500000)⟩, ⟨areaIndex (1,5,7),true,(209629/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[8, 106, 14, 114, 22, 46, 9],⟨areaIndex (2,6,8),true,(48613/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[9, 107, 15, 115, 19, 7],⟨areaIndex (5,6,8),true,(113453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,1,7, false⟩,[21, 0, 112, 113, 49, 13, 12],⟨areaIndex (1,7,8),true,(42359/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[22, 1, 113, 114, 124, 67, 12],⟨areaIndex (2,7,8),true,(36931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[11, 110, 8, 115, 28, 134, 14],⟨areaIndex (1,6,8),true,(66623/500000)⟩⟩, .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [49, 99] ⟨areaIndex (0,1,3),true,(266993/1000000)⟩,
   .regular ⟨.polynomial 53,[2, 112],⟨areaIndex (2,3,5),true,(373787/500000)⟩⟩, .regular ⟨.polynomial 0,[158, 149, 31],⟨areaIndex (0,1,4),true,(102271/250000)⟩⟩,
   .regular ⟨.polynomial 2,[159, 147, 3],⟨areaIndex (0,1,8),true,(159623/500000)⟩⟩, .regular ⟨.polynomial 54,[21, 58, 133],⟨areaIndex (0,2,3),true,(221433/500000)⟩⟩,
   .regular ⟨.polynomial 3,[156, 152, 31],⟨areaIndex (0,2,4),true,(607259/1000000)⟩⟩, .regular ⟨.polynomial 55,[157, 150, 10],⟨areaIndex (0,2,8),true,(85813/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(85813/200000)⟩, ⟨areaIndex (0,2,4),true,(607259/1000000)⟩, ⟨areaIndex (0,2,3),true,(221433/500000)⟩,
   ⟨areaIndex (0,1,8),true,(159623/500000)⟩, ⟨areaIndex (0,1,4),true,(102271/250000)⟩, ⟨areaIndex (2,3,5),true,(373787/500000)⟩,
   ⟨areaIndex (0,1,3),true,(266993/1000000)⟩, ⟨areaIndex (1,6,8),true,(66623/500000)⟩, ⟨areaIndex (2,7,8),true,(36931/250000)⟩,
   ⟨areaIndex (1,7,8),true,(42359/200000)⟩, ⟨areaIndex (5,6,8),true,(113453/1000000)⟩, ⟨areaIndex (2,6,8),true,(48613/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[17, 145, 136],⟨areaIndex (1,2,3),true,(155853/500000)⟩⟩, .regular ⟨.polynomial 4,[24, 140, 118],⟨areaIndex (1,5,9),true,(302629/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 141, 117],⟨areaIndex (1,8,9),true,(79559/200000)⟩⟩, .regular ⟨.polynomial 6,[139, 136, 18],⟨areaIndex (2,3,4),true,(315647/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[130, 33, 14],⟨areaIndex (3,5,6),true,(359683/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 147, 168, 151, 117],⟨areaIndex (1,3,6),true,(623/2500)⟩⟩,
   .regular ⟨.polynomial 58,[10, 148, 169, 149, 118],⟨areaIndex (1,4,6),true,(45433/200000)⟩⟩, .regular ⟨.polynomial 16,[9, 140, 8, 143, 110],⟨areaIndex (0,2,7),true,(3658/15625)⟩⟩,
   .regular ⟨.polynomial 17,[7, 142, 50, 4, 49],⟨areaIndex (1,2,4),true,(30537/100000)⟩⟩, .regular ⟨.polynomial 19,[14, 142, 145, 143, 112],⟨areaIndex (2,5,7),true,(1483/5000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 139, 163, 6, 22],⟨areaIndex (0,3,4),true,(49239/200000)⟩⟩, .regular ⟨.polynomial 60,[59, 52, 53, 137, 157],⟨areaIndex (2,5,8),false,(31019/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(31019/100000)⟩, ⟨areaIndex (0,3,4),true,(49239/200000)⟩, ⟨areaIndex (2,5,7),true,(1483/5000)⟩,
   ⟨areaIndex (1,2,4),true,(30537/100000)⟩, ⟨areaIndex (0,2,7),true,(3658/15625)⟩, ⟨areaIndex (1,4,6),true,(45433/200000)⟩,
   ⟨areaIndex (1,3,6),true,(623/2500)⟩, ⟨areaIndex (3,5,6),true,(359683/1000000)⟩, ⟨areaIndex (2,3,4),true,(315647/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(79559/200000)⟩, ⟨areaIndex (1,5,9),true,(302629/500000)⟩, ⟨areaIndex (1,2,3),true,(155853/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 61,[158, 130, 35, 138, 60],⟨areaIndex (3,5,7),true,(97067/250000)⟩⟩, .regular ⟨.polynomial 62,[18, 131, 3, 139, 33],⟨areaIndex (2,5,8),true,(25191/125000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 132, 140, 32, 34],⟨areaIndex (5,6,8),true,(117639/1000000)⟩⟩, .regular ⟨.polynomial 23,[178, 0, 166, 157, 108],⟨areaIndex (0,5,6),true,(121857/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[161, 6, 39, 152, 36],⟨areaIndex (1,2,7),true,(69081/500000)⟩⟩, .regular ⟨.polynomial 65,[20, 140, 170, 31, 67],⟨areaIndex (1,4,8),true,(183797/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 141, 171, 4, 30],⟨areaIndex (0,5,8),true,(168217/1000000)⟩⟩, .regular ⟨.polynomial 67,[163, 137, 28, 145, 67],⟨areaIndex (3,7,8),true,(50157/250000)⟩⟩,
   .regular ⟨.polynomial 68,[2, 138, 29, 143, 68],⟨areaIndex (4,7,8),true,(139991/1000000)⟩⟩, .regular ⟨.polynomial 69,[3, 137, 18, 144, 69],⟨areaIndex (4,8,9),true,(51453/250000)⟩⟩,
   .regular ⟨.polynomial 70,[64, 173, 164, 22, 60, 3, 133],⟨areaIndex (2,5,6),true,(30821/125000)⟩⟩, .regular ⟨.polynomial 71,[2, 158, 138, 19, 1, 159, 36],⟨areaIndex (4,7,9),true,(103181/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(103181/1000000)⟩, ⟨areaIndex (2,5,6),true,(30821/125000)⟩, ⟨areaIndex (4,8,9),true,(51453/250000)⟩,
   ⟨areaIndex (4,7,8),true,(139991/1000000)⟩, ⟨areaIndex (3,7,8),true,(50157/250000)⟩, ⟨areaIndex (0,5,8),true,(168217/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(183797/1000000)⟩, ⟨areaIndex (1,2,7),true,(69081/500000)⟩, ⟨areaIndex (0,5,6),true,(121857/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(117639/1000000)⟩, ⟨areaIndex (2,5,8),true,(25191/125000)⟩, ⟨areaIndex (3,5,7),true,(97067/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 72,[30, 142, 169, 5, 49, 150, 72],⟨areaIndex (0,3,7),true,(109309/500000)⟩⟩, .regular ⟨.polynomial 73,[21, 143, 158, 151, 161, 148, 13],⟨areaIndex (3,4,7),true,(150401/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[22, 144, 159, 152, 162, 149, 115],⟨areaIndex (2,5,8),true,(6307/31250)⟩⟩, .regular ⟨.polynomial 36,[190, 181, 20],⟨areaIndex (0,1,4),true,(82633/200000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 3, 164],⟨areaIndex (0,2,3),true,(54573/100000)⟩⟩, .regular ⟨.polynomial 41,[183, 123, 60],⟨areaIndex (0,4,5),false,(141961/250000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 175, 166],⟨areaIndex (1,2,3),true,(162081/500000)⟩⟩, .regular ⟨.polynomial 74,[73, 79, 4],⟨areaIndex (1,2,8),true,(120463/500000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 46, 155],⟨areaIndex (1,4,5),true,(122139/250000)⟩⟩, .regular ⟨.polynomial 44,[175, 47, 126],⟨areaIndex (5,6,8),true,(72001/500000)⟩⟩,
   .regular ⟨.polynomial 76,[82, 32, 150],⟨areaIndex (1,8,9),true,(87091/200000)⟩⟩, .regular ⟨.polynomial 45,[171, 168, 9],⟨areaIndex (2,3,4),true,(336401/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(336401/1000000)⟩, ⟨areaIndex (1,8,9),true,(87091/200000)⟩, ⟨areaIndex (5,6,8),true,(72001/500000)⟩,
   ⟨areaIndex (1,4,5),true,(122139/250000)⟩, ⟨areaIndex (1,2,8),true,(120463/500000)⟩, ⟨areaIndex (1,2,3),true,(162081/500000)⟩,
   ⟨areaIndex (0,4,5),false,(141961/250000)⟩, ⟨areaIndex (0,2,3),true,(54573/100000)⟩, ⟨areaIndex (0,1,4),true,(82633/200000)⟩,
   ⟨areaIndex (2,5,8),true,(6307/31250)⟩, ⟨areaIndex (3,4,7),true,(150401/1000000)⟩, ⟨areaIndex (0,3,7),true,(109309/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[139, 169, 10],⟨areaIndex (2,3,7),false,(43439/250000)⟩⟩, .regular ⟨.polynomial 77,[173, 27, 24],⟨areaIndex (2,3,5),true,(194467/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7],⟨areaIndex (1,2,5),true,(162081/500000)⟩⟩, .regular ⟨.polynomial 50,[1],⟨areaIndex (3,4,5),false,(55533/250000)⟩⟩,
   .regular ⟨.polynomial 51,[4],⟨areaIndex (2,4,5),false,(663599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[153, 183, 25, 204, 206, 2],⟨areaIndex (1,2,6),true,(1719/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[154, 184, 26, 205, 14, 9],⟨areaIndex (1,4,6),true,(237807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[155, 185, 27, 206, 14, 12, 5],⟨areaIndex (2,3,6),true,(502249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[156, 186, 28, 207, 45, 35, 178],⟨areaIndex (2,4,6),true,(458163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[157, 187, 29, 208, 15, 149],⟨areaIndex (4,5,6),false,(97589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[149, 20, 179, 182, 211, 52, 18],⟨areaIndex (0,1,7),true,(101583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[150, 21, 180, 183, 18, 48],⟨areaIndex (0,2,7),true,(64261/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(64261/250000)⟩, ⟨areaIndex (0,1,7),true,(101583/500000)⟩, ⟨areaIndex (4,5,6),false,(97589/200000)⟩,
   ⟨areaIndex (2,4,6),true,(458163/1000000)⟩, ⟨areaIndex (2,3,6),true,(502249/1000000)⟩, ⟨areaIndex (1,4,6),true,(237807/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(1719/15625)⟩, ⟨areaIndex (2,4,5),false,(663599/1000000)⟩, ⟨areaIndex (3,4,5),false,(55533/250000)⟩,
   ⟨areaIndex (1,2,5),true,(162081/500000)⟩, ⟨areaIndex (2,3,5),true,(194467/250000)⟩, ⟨areaIndex (2,3,7),false,(43439/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[151, 22, 181, 184, 9, 194, 15],⟨areaIndex (1,5,7),true,(219839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[152, 23, 182, 185, 7, 43, 6],⟨areaIndex (1,6,7),true,(84767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[153, 24, 183, 186, 12, 184],⟨areaIndex (2,5,7),true,(151677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[154, 25, 184, 187, 7, 6],⟨areaIndex (2,6,7),true,(6691/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[155, 26, 185, 188, 11, 12],⟨areaIndex (4,5,7),false,(417239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[94, 40, 2, 189, 22, 14],⟨areaIndex (1,2,7),true,(141657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[95, 41, 3, 190, 18, 184],⟨areaIndex (3,4,7),true,(76771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[155, 31, 186, 188, 23, 37, 20],⟨areaIndex (1,7,8),true,(254031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[76, 174, 36, 182, 25, 17, 2],⟨areaIndex (1,2,8),true,(252869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[77, 175, 37, 183, 203, 8],⟨areaIndex (1,5,8),true,(2157/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[78, 176, 38, 184, 99, 21],⟨areaIndex (2,3,8),false,(590429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[79, 177, 39, 185, 23, 18, 192],⟨areaIndex (2,4,8),false,(324571/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(324571/1000000)⟩, ⟨areaIndex (2,3,8),false,(590429/1000000)⟩, ⟨areaIndex (1,5,8),true,(2157/10000)⟩,
   ⟨areaIndex (1,2,8),true,(252869/1000000)⟩, ⟨areaIndex (1,7,8),true,(254031/1000000)⟩, ⟨areaIndex (3,4,7),true,(76771/500000)⟩,
   ⟨areaIndex (1,2,7),true,(141657/1000000)⟩, ⟨areaIndex (4,5,7),false,(417239/1000000)⟩, ⟨areaIndex (2,6,7),true,(6691/31250)⟩,
   ⟨areaIndex (2,5,7),true,(151677/500000)⟩, ⟨areaIndex (1,6,7),true,(84767/500000)⟩, ⟨areaIndex (1,5,7),true,(219839/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[80, 178, 40, 186, 22, 9],⟨areaIndex (2,5,8),true,(208679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[81, 179, 41, 187, 17, 38, 9],⟨areaIndex (2,6,8),true,(70809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[9, 180, 41, 185, 19, 204, 12],⟨areaIndex (1,6,8),true,(28467/200000)⟩⟩, .regular ⟨.polynomial 0,[226, 217, 20],⟨areaIndex (0,1,4),true,(423807/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[227, 215, 1],⟨areaIndex (0,1,8),true,(65667/200000)⟩⟩, .regular ⟨.polynomial 54,[17, 40, 201],⟨areaIndex (0,2,3),true,(284331/500000)⟩⟩,
   .regular ⟨.polynomial 3,[224, 220, 21],⟨areaIndex (0,2,4),true,(644163/1000000)⟩⟩, .regular ⟨.polynomial 55,[225, 218, 5],⟨areaIndex (0,2,8),true,(117309/250000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 213, 204],⟨areaIndex (1,2,3),true,(327657/1000000)⟩⟩, .regular ⟨.polynomial 78,[51, 11, 192],⟨areaIndex (1,4,5),true,(492497/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 209, 185],⟨areaIndex (1,8,9),true,(440031/1000000)⟩⟩, .regular ⟨.polynomial 6,[207, 204, 16],⟨areaIndex (2,3,4),true,(169771/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(169771/500000)⟩, ⟨areaIndex (1,8,9),true,(440031/1000000)⟩, ⟨areaIndex (1,4,5),true,(492497/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(327657/1000000)⟩, ⟨areaIndex (0,2,8),true,(117309/250000)⟩, ⟨areaIndex (0,2,4),true,(644163/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(284331/500000)⟩, ⟨areaIndex (0,1,8),true,(65667/200000)⟩, ⟨areaIndex (0,1,4),true,(423807/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(28467/200000)⟩, ⟨areaIndex (2,6,8),true,(70809/250000)⟩, ⟨areaIndex (2,5,8),true,(208679/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 79,[208, 21, 59],⟨areaIndex (2,3,5),true,(392311/500000)⟩⟩, .regular ⟨.polynomial 80,[238, 62, 9, 7, 182],⟨areaIndex (0,1,3),true,(15703/50000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 216, 237, 220, 186],⟨areaIndex (1,3,6),true,(65403/250000)⟩⟩, .regular ⟨.polynomial 58,[11, 217, 238, 5, 187],⟨areaIndex (1,4,6),true,(241653/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 209, 9, 212, 179],⟨areaIndex (0,2,7),true,(16899/62500)⟩⟩, .regular ⟨.polynomial 17,[8, 211, 38, 5, 118],⟨areaIndex (1,2,4),true,(165953/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 211, 0, 214, 181],⟨areaIndex (1,2,7),true,(147041/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 212, 215, 213, 182],⟨areaIndex (2,5,7),true,(304859/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 209, 233, 8, 20],⟨areaIndex (0,3,4),true,(281863/1000000)⟩⟩, .regular ⟨.polynomial 81,[129, 40, 42, 204, 20],⟨areaIndex (1,4,5),false,(43203/62500)⟩⟩,
   .regular ⟨.polynomial 81,[130, 41, 43, 205, 12],⟨areaIndex (2,5,8),false,(292893/1000000)⟩⟩, .regular ⟨.polynomial 61,[229, 201, 34, 209, 131],⟨areaIndex (3,5,7),true,(197747/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(197747/500000)⟩, ⟨areaIndex (2,5,8),false,(292893/1000000)⟩, ⟨areaIndex (1,4,5),false,(43203/62500)⟩,
   ⟨areaIndex (0,3,4),true,(281863/1000000)⟩, ⟨areaIndex (2,5,7),true,(304859/1000000)⟩, ⟨areaIndex (1,2,7),true,(147041/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(165953/500000)⟩, ⟨areaIndex (0,2,7),true,(16899/62500)⟩, ⟨areaIndex (1,4,6),true,(241653/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(65403/250000)⟩, ⟨areaIndex (0,1,3),true,(15703/50000)⟩, ⟨areaIndex (2,3,5),true,(392311/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 62,[11, 202, 4, 210, 104],⟨areaIndex (2,5,8),true,(210273/1000000)⟩⟩, .regular ⟨.polynomial 23,[248, 51, 236, 227, 178],⟨areaIndex (0,5,6),true,(34277/250000)⟩⟩,
   .regular ⟨.polynomial 65,[21, 209, 239, 28, 136],⟨areaIndex (1,4,8),true,(188307/1000000)⟩⟩, .regular ⟨.polynomial 66,[19, 210, 240, 2, 27],⟨areaIndex (0,5,8),true,(194701/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[31, 211, 1, 3, 136],⟨areaIndex (2,4,8),true,(30019/125000)⟩⟩, .regular ⟨.polynomial 67,[233, 207, 33, 215, 137],⟨areaIndex (3,7,8),true,(107787/500000)⟩⟩,
   .regular ⟨.polynomial 68,[3, 208, 34, 213, 138],⟨areaIndex (4,7,8),true,(156533/1000000)⟩⟩, .regular ⟨.polynomial 69,[4, 207, 20, 214, 139],⟨areaIndex (4,8,9),true,(111177/500000)⟩⟩,
   .regular ⟨.polynomial 70,[53, 243, 234, 24, 50, 4, 203],⟨areaIndex (2,5,6),true,(274561/1000000)⟩⟩, .regular ⟨.polynomial 71,[2, 228, 208, 21, 1, 229, 34],⟨areaIndex (4,7,9),true,(113161/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 212, 239, 6, 47, 220, 142],⟨areaIndex (0,3,7),true,(125967/500000)⟩⟩, .regular ⟨.polynomial 73,[23, 213, 228, 221, 231, 218, 12],⟨areaIndex (3,4,7),true,(166871/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(166871/1000000)⟩, ⟨areaIndex (0,3,7),true,(125967/500000)⟩, ⟨areaIndex (4,7,9),true,(113161/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(274561/1000000)⟩, ⟨areaIndex (4,8,9),true,(111177/500000)⟩, ⟨areaIndex (4,7,8),true,(156533/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(107787/500000)⟩, ⟨areaIndex (2,4,8),true,(30019/125000)⟩, ⟨areaIndex (0,5,8),true,(194701/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(188307/1000000)⟩, ⟨areaIndex (0,5,6),true,(34277/250000)⟩, ⟨areaIndex (2,5,8),true,(210273/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 73,[24, 214, 229, 222, 232, 219, 185],⟨areaIndex (2,5,8),true,(105719/500000)⟩⟩, .regular ⟨.polynomial 83,[25, 63, 227, 35, 24, 219, 56],⟨areaIndex (3,6,8),true,(44667/200000)⟩⟩,
   .regular ⟨.polynomial 84,[263, 4, 20, 248, 34, 229, 207],⟨areaIndex (1,7,9),true,(24041/250000)⟩⟩, .regular ⟨.polynomial 36,[262, 253, 23],⟨areaIndex (0,1,4),true,(427653/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 5, 236],⟨areaIndex (0,2,3),true,(307659/500000)⟩⟩, .regular ⟨.polynomial 85,[208, 151, 4],⟨areaIndex (0,2,5),false,(371963/500000)⟩⟩,
   .regular ⟨.polynomial 41,[256, 196, 56],⟨areaIndex (0,4,5),false,(561583/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 248, 239],⟨areaIndex (1,2,3),true,(333041/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[65, 152, 7],⟨areaIndex (1,2,8),true,(272797/1000000)⟩⟩, .regular ⟨.polynomial 75,[18, 47, 228],⟨areaIndex (1,4,5),true,(497007/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[248, 48, 199],⟨areaIndex (5,6,8),true,(147943/1000000)⟩⟩, .regular ⟨.polynomial 86,[58, 8, 224],⟨areaIndex (1,5,9),true,(314421/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(314421/500000)⟩, ⟨areaIndex (5,6,8),true,(147943/1000000)⟩, ⟨areaIndex (1,4,5),true,(497007/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(272797/1000000)⟩, ⟨areaIndex (1,2,3),true,(333041/1000000)⟩, ⟨areaIndex (0,4,5),false,(561583/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(371963/500000)⟩, ⟨areaIndex (0,2,3),true,(307659/500000)⟩, ⟨areaIndex (0,1,4),true,(427653/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(24041/250000)⟩, ⟨areaIndex (3,6,8),true,(44667/200000)⟩, ⟨areaIndex (2,5,8),true,(105719/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 76,[156, 0, 224],⟨areaIndex (1,8,9),true,(459039/1000000)⟩⟩, .regular ⟨.polynomial 45,[245, 242, 13],⟨areaIndex (2,3,4),true,(352871/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[213, 243, 14],⟨areaIndex (2,3,7),false,(78643/500000)⟩⟩, .regular ⟨.polynomial 77,[247, 31, 27],⟨areaIndex (2,3,5),true,(793353/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[238, 14, 5],⟨areaIndex (3,5,6),true,(232139/500000)⟩⟩, .regular ⟨.polynomial 46,[239, 23, 231],⟨areaIndex (3,5,7),true,(200787/500000)⟩⟩,
   .regular ⟨.polynomial 88,[237, 236, 7],⟨areaIndex (4,5,6),true,(333943/1000000)⟩⟩, .regular ⟨.polynomial 49,[11],⟨areaIndex (1,2,5),true,(333041/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4],⟨areaIndex (3,4,5),false,(206647/1000000)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (2,4,5),false,(647129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[230, 260, 32, 281, 283, 2],⟨areaIndex (1,2,6),true,(56179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[231, 261, 33, 282, 19, 13],⟨areaIndex (1,4,6),true,(243857/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(243857/1000000)⟩, ⟨areaIndex (1,2,6),true,(56179/500000)⟩, ⟨areaIndex (2,4,5),false,(647129/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(206647/1000000)⟩, ⟨areaIndex (1,2,5),true,(333041/1000000)⟩, ⟨areaIndex (4,5,6),true,(333943/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(200787/500000)⟩, ⟨areaIndex (3,5,6),true,(232139/500000)⟩, ⟨areaIndex (2,3,5),true,(793353/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(78643/500000)⟩, ⟨areaIndex (2,3,4),true,(352871/1000000)⟩, ⟨areaIndex (1,8,9),true,(459039/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[232, 262, 34, 283, 19, 16, 8],⟨areaIndex (2,3,6),true,(528881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[233, 263, 35, 284, 54, 43, 255],⟨areaIndex (2,4,6),true,(96087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[234, 264, 36, 285, 27, 267, 8],⟨areaIndex (3,6,7),true,(108147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[235, 265, 37, 286, 20, 41],⟨areaIndex (4,5,6),false,(7418/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[21, 247, 36, 277, 50, 271, 270],⟨areaIndex (1,3,8),true,(93479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[22, 248, 37, 278, 30, 29, 11],⟨areaIndex (3,7,8),true,(8793/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[229, 30, 259, 262, 291, 52, 26],⟨areaIndex (0,1,7),true,(216889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[230, 31, 260, 263, 26, 60],⟨areaIndex (0,2,7),true,(56157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[231, 32, 261, 264, 24, 50],⟨areaIndex (1,2,7),true,(148241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[232, 33, 262, 265, 13, 275, 23],⟨areaIndex (1,5,7),true,(446483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[233, 34, 263, 266, 11, 55, 10],⟨areaIndex (1,6,7),true,(43737/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[234, 35, 264, 267, 19, 265],⟨areaIndex (2,5,7),true,(153403/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(153403/500000)⟩, ⟨areaIndex (1,6,7),true,(43737/250000)⟩, ⟨areaIndex (1,5,7),true,(446483/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(148241/1000000)⟩, ⟨areaIndex (0,2,7),true,(56157/200000)⟩, ⟨areaIndex (0,1,7),true,(216889/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(8793/40000)⟩, ⟨areaIndex (1,3,8),true,(93479/250000)⟩, ⟨areaIndex (4,5,6),false,(7418/15625)⟩,
   ⟨areaIndex (3,6,7),true,(108147/500000)⟩, ⟨areaIndex (2,4,6),true,(96087/200000)⟩, ⟨areaIndex (2,3,6),true,(528881/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[235, 36, 265, 268, 11, 10],⟨areaIndex (2,6,7),true,(112507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[236, 37, 266, 269, 15, 16],⟨areaIndex (4,5,7),false,(20233/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[237, 38, 267, 270, 41, 21, 19],⟨areaIndex (5,6,7),true,(165047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, true⟩,[17, 258, 38, 46, 244, 33],⟨areaIndex (0,2,8),false,(341883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[236, 42, 267, 269, 31, 49, 27],⟨areaIndex (1,7,8),true,(135791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[157, 255, 11, 263, 283, 7],⟨areaIndex (1,5,8),true,(108507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[158, 256, 12, 264, 179, 27],⟨areaIndex (2,3,8),false,(2349/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[159, 257, 13, 265, 29, 21, 272],⟨areaIndex (2,4,8),false,(3891/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[160, 258, 14, 266, 28, 8],⟨areaIndex (2,5,8),true,(212333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[161, 259, 15, 267, 20, 48, 8],⟨areaIndex (2,6,8),true,(38283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[162, 260, 16, 268, 29, 7],⟨areaIndex (5,6,8),true,(38329/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[19, 0, 265, 266, 47, 29, 20],⟨areaIndex (3,7,8),true,(3477/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3477/15625)⟩, ⟨areaIndex (5,6,8),true,(38329/250000)⟩, ⟨areaIndex (2,6,8),true,(38283/125000)⟩,
   ⟨areaIndex (2,5,8),true,(212333/1000000)⟩, ⟨areaIndex (2,4,8),false,(3891/12500)⟩, ⟨areaIndex (2,3,8),false,(2349/4000)⟩,
   ⟨areaIndex (1,5,8),true,(108507/500000)⟩, ⟨areaIndex (1,7,8),true,(135791/500000)⟩, ⟨areaIndex (0,2,8),false,(341883/500000)⟩,
   ⟨areaIndex (5,6,7),true,(165047/500000)⟩, ⟨areaIndex (4,5,7),false,(20233/50000)⟩, ⟨areaIndex (2,6,7),true,(112507/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[10, 262, 53, 267, 24, 286, 13],⟨areaIndex (1,6,8),true,(146503/1000000)⟩⟩, .regular ⟨.polynomial 0,[308, 299, 25],⟨areaIndex (0,1,4),true,(429857/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[309, 297, 1],⟨areaIndex (0,1,8),true,(332503/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 52, 283],⟨areaIndex (0,2,3),true,(625719/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[306, 302, 26],⟨areaIndex (0,2,4),true,(133287/200000)⟩⟩, .regular ⟨.polynomial 55,[307, 300, 7],⟨areaIndex (0,2,8),true,(61533/125000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 295, 286],⟨areaIndex (1,2,3),true,(334241/1000000)⟩⟩, .regular ⟨.polynomial 89,[26, 13, 277],⟨areaIndex (1,3,5),true,(68393/100000)⟩⟩,
   .regular ⟨.polynomial 78,[65, 14, 275],⟨areaIndex (1,4,5),true,(498321/1000000)⟩⟩, .regular ⟨.polynomial 5,[16, 54, 268],⟨areaIndex (1,8,9),true,(230373/500000)⟩⟩,
   .regular ⟨.polynomial 79,[290, 22, 40],⟨areaIndex (2,3,5),true,(40069/50000)⟩⟩, .regular ⟨.polynomial 57,[281, 57, 12],⟨areaIndex (3,5,6),true,(469651/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(469651/1000000)⟩, ⟨areaIndex (2,3,5),true,(40069/50000)⟩, ⟨areaIndex (1,8,9),true,(230373/500000)⟩,
   ⟨areaIndex (1,4,5),true,(498321/1000000)⟩, ⟨areaIndex (1,3,5),true,(68393/100000)⟩, ⟨areaIndex (1,2,3),true,(334241/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(61533/125000)⟩, ⟨areaIndex (0,2,4),true,(133287/200000)⟩, ⟨areaIndex (0,2,3),true,(625719/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(332503/1000000)⟩, ⟨areaIndex (0,1,4),true,(429857/1000000)⟩, ⟨areaIndex (1,6,8),true,(146503/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 90,[282, 12, 274],⟨areaIndex (3,5,7),true,(25533/62500)⟩⟩, .regular ⟨.polynomial 80,[322, 76, 11, 9, 266],⟨areaIndex (0,1,3),true,(35129/100000)⟩⟩,
   .regular ⟨.polynomial 91,[323, 13, 321, 53, 269],⟨areaIndex (1,2,6),true,(14057/125000)⟩⟩, .regular ⟨.polynomial 58,[13, 301, 322, 6, 271],⟨areaIndex (1,4,6),true,(48957/200000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 293, 11, 296, 263],⟨areaIndex (0,2,7),true,(288069/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 295, 45, 51, 202],⟨areaIndex (1,2,4),true,(68871/200000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 295, 0, 298, 265],⟨areaIndex (1,2,7),true,(37821/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 296, 299, 297, 266],⟨areaIndex (2,5,7),true,(61719/200000)⟩⟩,
   .regular ⟨.polynomial 81,[212, 46, 48, 287, 23],⟨areaIndex (1,4,5),false,(327539/500000)⟩⟩, .regular ⟨.polynomial 81,[213, 47, 49, 288, 12],⟨areaIndex (2,5,8),false,(279127/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 284, 36, 292, 186],⟨areaIndex (1,5,8),true,(218173/1000000)⟩⟩, .regular ⟨.polynomial 62,[12, 285, 3, 293, 187],⟨areaIndex (2,5,8),true,(53557/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(53557/250000)⟩, ⟨areaIndex (1,5,8),true,(218173/1000000)⟩, ⟨areaIndex (2,5,8),false,(279127/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(327539/500000)⟩, ⟨areaIndex (2,5,7),true,(61719/200000)⟩, ⟨areaIndex (1,2,7),true,(37821/250000)⟩,
   ⟨areaIndex (1,2,4),true,(68871/200000)⟩, ⟨areaIndex (0,2,7),true,(288069/1000000)⟩, ⟨areaIndex (1,4,6),true,(48957/200000)⟩,
   ⟨areaIndex (1,2,6),true,(14057/125000)⟩, ⟨areaIndex (0,1,3),true,(35129/100000)⟩, ⟨areaIndex (3,5,7),true,(25533/62500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 92,[50, 237, 75, 291, 0],⟨areaIndex (4,5,6),false,(234997/500000)⟩⟩, .regular ⟨.polynomial 63,[13, 287, 295, 34, 189],⟨areaIndex (5,6,8),true,(154353/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[333, 0, 321, 312, 263],⟨areaIndex (0,5,6),true,(17887/125000)⟩⟩, .regular ⟨.polynomial 65,[24, 294, 324, 4, 221],⟨areaIndex (1,4,8),true,(95303/500000)⟩⟩,
   .regular ⟨.polynomial 66,[22, 295, 325, 4, 32],⟨areaIndex (0,5,8),true,(52769/250000)⟩⟩, .regular ⟨.polynomial 82,[68, 296, 1, 5, 221],⟨areaIndex (2,4,8),true,(31489/125000)⟩⟩,
   .regular ⟨.polynomial 82,[222, 34, 2, 6, 297],⟨areaIndex (1,2,8),false,(220281/500000)⟩⟩, .regular ⟨.polynomial 67,[50, 293, 38, 301, 223],⟨areaIndex (3,7,8),true,(228427/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 294, 39, 299, 224],⟨areaIndex (4,7,8),true,(163557/1000000)⟩⟩, .regular ⟨.polynomial 69,[5, 293, 23, 300, 225],⟨areaIndex (4,8,9),true,(115249/500000)⟩⟩,
   .regular ⟨.polynomial 93,[10, 300, 36, 301, 38],⟨areaIndex (5,6,8),true,(31101/200000)⟩⟩, .regular ⟨.polynomial 70,[63, 330, 321, 29, 20, 6, 290],⟨areaIndex (2,5,6),true,(289799/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(289799/1000000)⟩, ⟨areaIndex (5,6,8),true,(31101/200000)⟩, ⟨areaIndex (4,8,9),true,(115249/500000)⟩,
   ⟨areaIndex (4,7,8),true,(163557/1000000)⟩, ⟨areaIndex (3,7,8),true,(228427/1000000)⟩, ⟨areaIndex (1,2,8),false,(220281/500000)⟩,
   ⟨areaIndex (2,4,8),true,(31489/125000)⟩, ⟨areaIndex (0,5,8),true,(52769/250000)⟩, ⟨areaIndex (1,4,8),true,(95303/500000)⟩,
   ⟨areaIndex (0,5,6),true,(17887/125000)⟩, ⟨areaIndex (5,6,8),true,(154353/1000000)⟩, ⟨areaIndex (4,5,6),false,(234997/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 94,[12, 343, 7, 21, 30, 322, 273],⟨areaIndex (0,2,5),true,(55637/100000)⟩⟩, .regular ⟨.polynomial 95,[71, 14, 311, 76, 26, 9, 63],⟨areaIndex (1,3,8),true,(39421/100000)⟩⟩,
   .regular ⟨.polynomial 71,[5, 317, 297, 72, 4, 318, 43],⟨areaIndex (4,7,9),true,(118287/1000000)⟩⟩, .regular ⟨.polynomial 72,[25, 301, 328, 10, 56, 309, 231],⟨areaIndex (0,3,7),true,(3447/12500)⟩⟩,
   .regular ⟨.polynomial 73,[74, 302, 317, 310, 320, 307, 18],⟨areaIndex (3,4,7),true,(179541/1000000)⟩⟩, .regular ⟨.polynomial 73,[75, 303, 318, 311, 321, 308, 274],⟨areaIndex (2,5,8),true,(271/1250)⟩⟩,
   .regular ⟨.polynomial 83,[76, 7, 316, 44, 31, 308, 68],⟨areaIndex (3,6,8),true,(30497/125000)⟩⟩, .regular ⟨.polynomial 84,[352, 4, 25, 337, 41, 318, 296],⟨areaIndex (1,7,9),true,(98779/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[351, 342, 28],⟨areaIndex (0,1,4),true,(86157/200000)⟩⟩, .regular ⟨.polynomial 39,[28, 5, 325],⟨areaIndex (0,2,3),true,(656829/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[54, 240, 4],⟨areaIndex (0,2,5),false,(14713/20000)⟩⟩, .regular ⟨.polynomial 41,[345, 285, 22],⟨areaIndex (0,4,5),false,(33977/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(33977/62500)⟩, ⟨areaIndex (0,2,5),false,(14713/20000)⟩, ⟨areaIndex (0,2,3),true,(656829/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(86157/200000)⟩, ⟨areaIndex (1,7,9),true,(98779/1000000)⟩, ⟨areaIndex (3,6,8),true,(30497/125000)⟩,
   ⟨areaIndex (2,5,8),true,(271/1250)⟩, ⟨areaIndex (3,4,7),true,(179541/1000000)⟩, ⟨areaIndex (0,3,7),true,(3447/12500)⟩,
   ⟨areaIndex (4,7,9),true,(118287/1000000)⟩, ⟨areaIndex (1,3,8),true,(39421/100000)⟩, ⟨areaIndex (0,2,5),true,(55637/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 96,[345, 19, 315],⟨areaIndex (0,4,5),true,(99269/250000)⟩⟩, .regular ⟨.polynomial 43,[30, 338, 329],⟨areaIndex (1,2,3),true,(84321/250000)⟩⟩,
   .regular ⟨.polynomial 74,[19, 242, 8],⟨areaIndex (1,2,5),false,(97313/200000)⟩⟩, .regular ⟨.polynomial 74,[79, 243, 9],⟨areaIndex (1,2,8),true,(143519/500000)⟩⟩,
   .regular ⟨.polynomial 97,[14, 29, 322],⟨areaIndex (1,3,5),true,(705383/1000000)⟩⟩, .regular ⟨.polynomial 75,[25, 30, 320],⟨areaIndex (1,4,5),true,(501779/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[68, 10, 315],⟨areaIndex (1,5,9),true,(319131/500000)⟩⟩, .regular ⟨.polynomial 76,[247, 0, 315],⟨areaIndex (1,8,9),true,(468459/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[336, 333, 15],⟨areaIndex (2,3,4),true,(365541/1000000)⟩⟩, .regular ⟨.polynomial 77,[337, 37, 44],⟨areaIndex (2,3,5),true,(810123/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[328, 15, 23],⟨areaIndex (3,5,6),true,(492481/1000000)⟩⟩, .regular ⟨.polynomial 46,[329, 27, 321],⟨areaIndex (3,5,7),true,(414427/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(414427/1000000)⟩, ⟨areaIndex (3,5,6),true,(492481/1000000)⟩, ⟨areaIndex (2,3,5),true,(810123/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(365541/1000000)⟩, ⟨areaIndex (1,8,9),true,(468459/1000000)⟩, ⟨areaIndex (1,5,9),true,(319131/500000)⟩,
   ⟨areaIndex (1,4,5),true,(501779/1000000)⟩, ⟨areaIndex (1,3,5),true,(705383/1000000)⟩, ⟨areaIndex (1,2,8),true,(143519/500000)⟩,
   ⟨areaIndex (1,2,5),false,(97313/200000)⟩, ⟨areaIndex (1,2,3),true,(84321/250000)⟩, ⟨areaIndex (0,4,5),true,(99269/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 88,[327, 326, 25],⟨areaIndex (4,5,6),true,(68301/200000)⟩⟩, .regular ⟨.polynomial 49,[11],⟨areaIndex (1,2,5),true,(84321/250000)⟩⟩,
   .regular ⟨.polynomial 50,[4],⟨areaIndex (3,4,5),false,(189877/1000000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,4,5),false,(634459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[320, 350, 37, 371, 50, 11],⟨areaIndex (1,3,6),true,(17417/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[321, 351, 38, 372, 20, 11],⟨areaIndex (1,4,6),true,(245941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[322, 352, 39, 373, 20, 16, 8],⟨areaIndex (2,3,6),true,(34141/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[323, 353, 40, 374, 62, 49, 345],⟨areaIndex (2,4,6),true,(492191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[324, 354, 41, 375, 28, 357, 8],⟨areaIndex (3,6,7),true,(225967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[325, 355, 42, 376, 21, 48],⟨areaIndex (4,5,6),false,(226463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,2, false⟩,[325, 69, 365, 377, 379, 18],⟨areaIndex (1,2,6),true,(4651/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,5, true⟩,[326, 70, 366, 378, 24, 20, 29],⟨areaIndex (2,5,6),false,(2067/5000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,6),false,(2067/5000)⟩, ⟨areaIndex (1,2,6),true,(4651/40000)⟩, ⟨areaIndex (4,5,6),false,(226463/500000)⟩,
   ⟨areaIndex (3,6,7),true,(225967/1000000)⟩, ⟨areaIndex (2,4,6),true,(492191/1000000)⟩, ⟨areaIndex (2,3,6),true,(34141/62500)⟩,
   ⟨areaIndex (1,4,6),true,(245941/1000000)⟩, ⟨areaIndex (1,3,6),true,(17417/62500)⟩, ⟨areaIndex (2,4,5),false,(634459/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(189877/1000000)⟩, ⟨areaIndex (1,2,5),true,(84321/250000)⟩, ⟨areaIndex (4,5,6),true,(68301/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[24, 339, 43, 369, 32, 31, 12],⟨areaIndex (3,7,8),true,(236183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[320, 32, 350, 353, 382, 59, 28],⟨areaIndex (0,1,7),true,(225887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[321, 33, 351, 354, 28, 69],⟨areaIndex (0,2,7),true,(59001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[322, 34, 352, 355, 25, 57],⟨areaIndex (1,2,7),true,(151963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[323, 35, 353, 356, 14, 23, 22],⟨areaIndex (1,5,7),true,(456019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[324, 36, 354, 357, 6, 12, 11],⟨areaIndex (1,6,7),true,(90693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[325, 37, 355, 358, 20, 356],⟨areaIndex (2,5,7),true,(19409/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[326, 38, 356, 359, 12, 11],⟨areaIndex (2,6,7),true,(231509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[327, 39, 357, 360, 16, 17],⟨areaIndex (4,5,7),false,(3939/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[328, 40, 358, 361, 45, 22, 20],⟨areaIndex (5,6,7),true,(346511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[18, 349, 40, 52, 45, 33],⟨areaIndex (0,5,8),true,(217237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[327, 44, 358, 360, 31, 55, 27],⟨areaIndex (1,7,8),true,(279893/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(279893/1000000)⟩, ⟨areaIndex (0,5,8),true,(217237/1000000)⟩, ⟨areaIndex (5,6,7),true,(346511/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(3939/10000)⟩, ⟨areaIndex (2,6,7),true,(231509/1000000)⟩, ⟨areaIndex (2,5,7),true,(19409/62500)⟩,
   ⟨areaIndex (1,6,7),true,(90693/500000)⟩, ⟨areaIndex (1,5,7),true,(456019/1000000)⟩, ⟨areaIndex (1,2,7),true,(151963/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(59001/200000)⟩, ⟨areaIndex (0,1,7),true,(225887/1000000)⟩, ⟨areaIndex (3,7,8),true,(236183/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[248, 346, 11, 354, 27, 20, 361],⟨areaIndex (2,4,8),false,(60211/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[249, 347, 12, 355, 26, 3],⟨areaIndex (5,6,8),true,(161927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[16, 0, 352, 353, 363, 7, 6],⟨areaIndex (2,7,8),true,(41527/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[17, 1, 353, 354, 46, 27, 18],⟨areaIndex (3,7,8),true,(237303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[7, 350, 55, 355, 34, 11],⟨areaIndex (1,5,8),true,(28267/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[8, 351, 56, 356, 23, 375, 11],⟨areaIndex (1,6,8),true,(149977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[9, 352, 57, 357, 29, 8],⟨areaIndex (5,6,8),true,(4061/25000)⟩⟩, .regular ⟨.polynomial 0,[398, 389, 25],⟨areaIndex (0,1,4),true,(431941/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[399, 387, 2],⟨areaIndex (0,1,8),true,(335977/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 53, 373],⟨areaIndex (0,2,3),true,(132753/200000)⟩⟩,
   .regular ⟨.polynomial 98,[391, 11, 361],⟨areaIndex (0,4,5),true,(403237/1000000)⟩⟩, .regular ⟨.polynomial 56,[19, 384, 375],⟨areaIndex (1,2,3),true,(337963/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(337963/1000000)⟩, ⟨areaIndex (0,4,5),true,(403237/1000000)⟩, ⟨areaIndex (0,2,3),true,(132753/200000)⟩,
   ⟨areaIndex (0,1,8),true,(335977/1000000)⟩, ⟨areaIndex (0,1,4),true,(431941/1000000)⟩, ⟨areaIndex (5,6,8),true,(4061/25000)⟩,
   ⟨areaIndex (1,6,8),true,(149977/1000000)⟩, ⟨areaIndex (1,5,8),true,(28267/125000)⟩, ⟨areaIndex (3,7,8),true,(237303/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(41527/250000)⟩, ⟨areaIndex (5,6,8),true,(161927/1000000)⟩, ⟨areaIndex (2,4,8),false,(60211/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 78,[68, 7, 363],⟨areaIndex (1,4,5),true,(254871/500000)⟩⟩, .regular ⟨.polynomial 79,[377, 18, 37],⟨areaIndex (2,3,5),true,(817971/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[378, 18, 29],⟨areaIndex (2,3,6),true,(137619/250000)⟩⟩, .regular ⟨.polynomial 100,[379, 12, 11],⟨areaIndex (2,3,8),true,(496411/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[370, 12, 362],⟨areaIndex (3,5,7),true,(423303/1000000)⟩⟩, .regular ⟨.polynomial 101,[368, 367, 10],⟨areaIndex (4,5,6),true,(8711/25000)⟩⟩,
   .regular ⟨.polynomial 91,[411, 12, 409, 50, 357],⟨areaIndex (1,2,6),true,(117207/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 389, 410, 6, 359],⟨areaIndex (1,4,6),true,(124173/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 382, 42, 47, 289],⟨areaIndex (1,2,4),true,(353109/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 382, 0, 385, 352],⟨areaIndex (1,2,7),true,(77033/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 383, 386, 384, 353],⟨areaIndex (2,5,7),true,(156147/500000)⟩⟩, .regular ⟨.polynomial 102,[70, 374, 12, 65, 43],⟨areaIndex (0,5,8),true,(219343/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(219343/1000000)⟩, ⟨areaIndex (2,5,7),true,(156147/500000)⟩, ⟨areaIndex (1,2,7),true,(77033/500000)⟩,
   ⟨areaIndex (1,2,4),true,(353109/1000000)⟩, ⟨areaIndex (1,4,6),true,(124173/500000)⟩, ⟨areaIndex (1,2,6),true,(117207/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(8711/25000)⟩, ⟨areaIndex (3,5,7),true,(423303/1000000)⟩, ⟨areaIndex (2,3,8),true,(496411/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(137619/250000)⟩, ⟨areaIndex (2,3,5),true,(817971/1000000)⟩, ⟨areaIndex (1,4,5),true,(254871/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 81,[300, 44, 46, 375, 11],⟨areaIndex (2,5,8),false,(265567/1000000)⟩⟩, .regular ⟨.polynomial 103,[12, 371, 32, 376, 28],⟨areaIndex (1,5,8),true,(14251/62500)⟩⟩,
   .regular ⟨.polynomial 62,[12, 372, 3, 380, 274],⟨areaIndex (2,5,8),true,(6817/31250)⟩⟩, .regular ⟨.polynomial 92,[47, 324, 75, 378, 0],⟨areaIndex (4,5,6),false,(110933/250000)⟩⟩,
   .regular ⟨.polynomial 104,[10, 374, 379, 30, 31],⟨areaIndex (5,6,8),true,(82039/500000)⟩⟩, .regular ⟨.polynomial 23,[420, 0, 408, 399, 350],⟨areaIndex (0,5,6),true,(74361/500000)⟩⟩,
   .regular ⟨.polynomial 105,[21, 3, 6, 62, 306],⟨areaIndex (0,2,8),true,(518453/1000000)⟩⟩, .regular ⟨.polynomial 65,[22, 382, 412, 5, 309],⟨areaIndex (1,4,8),true,(39043/200000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 383, 413, 5, 31],⟨areaIndex (0,5,8),true,(28443/125000)⟩⟩, .regular ⟨.polynomial 106,[65, 390, 1, 17, 32],⟨areaIndex (1,3,8),true,(1283/3125)⟩⟩,
   .regular ⟨.polynomial 82,[66, 385, 2, 7, 33],⟨areaIndex (1,5,8),true,(115061/500000)⟩⟩, .regular ⟨.polynomial 82,[67, 386, 3, 8, 311],⟨areaIndex (2,4,8),true,(263617/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(263617/1000000)⟩, ⟨areaIndex (1,5,8),true,(115061/500000)⟩, ⟨areaIndex (1,3,8),true,(1283/3125)⟩,
   ⟨areaIndex (0,5,8),true,(28443/125000)⟩, ⟨areaIndex (1,4,8),true,(39043/200000)⟩, ⟨areaIndex (0,2,8),true,(518453/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(74361/500000)⟩, ⟨areaIndex (5,6,8),true,(82039/500000)⟩, ⟨areaIndex (4,5,6),false,(110933/250000)⟩,
   ⟨areaIndex (2,5,8),true,(6817/31250)⟩, ⟨areaIndex (1,5,8),true,(14251/62500)⟩, ⟨areaIndex (2,5,8),false,(265567/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 67,[2, 382, 36, 390, 312],⟨areaIndex (3,7,8),true,(48867/200000)⟩⟩, .regular ⟨.polynomial 68,[5, 383, 37, 388, 313],⟨areaIndex (4,7,8),true,(168129/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[60, 417, 408, 7, 19, 5, 377],⟨areaIndex (2,5,6),true,(15321/50000)⟩⟩, .regular ⟨.polynomial 94,[12, 430, 6, 20, 8, 409, 360],⟨areaIndex (0,2,5),true,(592031/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[67, 5, 398, 72, 26, 8, 60],⟨areaIndex (1,3,8),true,(426337/1000000)⟩⟩, .regular ⟨.polynomial 107,[27, 391, 2, 398, 26, 392, 40],⟨areaIndex (3,5,6),true,(517389/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[435, 0, 30, 12, 32, 412, 54],⟨areaIndex (0,1,3),true,(3873/10000)⟩⟩, .regular ⟨.polynomial 72,[0, 389, 416, 10, 53, 397, 319],⟨areaIndex (0,3,7),true,(59503/200000)⟩⟩,
   .regular ⟨.polynomial 73,[71, 390, 405, 398, 408, 395, 19],⟨areaIndex (3,4,7),true,(96573/500000)⟩⟩, .regular ⟨.polynomial 73,[72, 391, 406, 399, 409, 396, 362],⟨areaIndex (2,5,8),true,(110949/500000)⟩⟩,
   .regular ⟨.polynomial 36,[437, 428, 26],⟨areaIndex (0,1,4),true,(217173/500000)⟩⟩, .regular ⟨.polynomial 37,[438, 17, 417],⟨areaIndex (0,1,5),true,(167361/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(167361/500000)⟩, ⟨areaIndex (0,1,4),true,(217173/500000)⟩, ⟨areaIndex (2,5,8),true,(110949/500000)⟩,
   ⟨areaIndex (3,4,7),true,(96573/500000)⟩, ⟨areaIndex (0,3,7),true,(59503/200000)⟩, ⟨areaIndex (0,1,3),true,(3873/10000)⟩,
   ⟨areaIndex (3,5,6),true,(517389/1000000)⟩, ⟨areaIndex (1,3,8),true,(426337/1000000)⟩, ⟨areaIndex (0,2,5),true,(592031/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(15321/50000)⟩, ⟨areaIndex (4,7,8),true,(168129/1000000)⟩, ⟨areaIndex (3,7,8),true,(48867/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[430, 370, 20],⟨areaIndex (0,4,5),false,(51737/100000)⟩⟩, .regular ⟨.polynomial 96,[430, 16, 400],⟨areaIndex (0,4,5),true,(51693/125000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 423, 414],⟨areaIndex (1,2,3),true,(170033/500000)⟩⟩, .regular ⟨.polynomial 74,[73, 327, 5],⟨areaIndex (1,2,8),true,(296379/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[11, 17, 406],⟨areaIndex (1,3,5),true,(749459/1000000)⟩⟩, .regular ⟨.polynomial 75,[21, 18, 404],⟨areaIndex (1,4,5),true,(518337/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[418, 415, 9],⟨areaIndex (2,3,4),true,(189573/500000)⟩⟩, .regular ⟨.polynomial 77,[419, 32, 38],⟨areaIndex (2,3,5),true,(828597/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[410, 19, 402],⟨areaIndex (3,5,7),true,(86067/200000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (1,2,5),true,(170033/500000)⟩⟩,
   .regular ⟨.polynomial 50,[2],⟨areaIndex (3,4,5),false,(171403/1000000)⟩⟩, .regular ⟨.polynomial 51,[4],⟨areaIndex (2,4,5),false,(310427/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(310427/500000)⟩, ⟨areaIndex (3,4,5),false,(171403/1000000)⟩, ⟨areaIndex (1,2,5),true,(170033/500000)⟩,
   ⟨areaIndex (3,5,7),true,(86067/200000)⟩, ⟨areaIndex (2,3,5),true,(828597/1000000)⟩, ⟨areaIndex (2,3,4),true,(189573/500000)⟩,
   ⟨areaIndex (1,4,5),true,(518337/1000000)⟩, ⟨areaIndex (1,3,5),true,(749459/1000000)⟩, ⟨areaIndex (1,2,8),true,(296379/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(170033/500000)⟩, ⟨areaIndex (0,4,5),true,(51693/125000)⟩, ⟨areaIndex (0,4,5),false,(51737/100000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[400, 430, 30, 451, 17, 7],⟨areaIndex (1,3,6),true,(299793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[401, 431, 31, 452, 14, 7],⟨areaIndex (1,4,6),true,(251247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,0,5, true⟩,[401, 56, 441, 453, 14, 29],⟨areaIndex (0,5,6),true,(150799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,2, false⟩,[402, 57, 442, 454, 456, 11],⟨areaIndex (1,2,6),true,(3741/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[15, 415, 31, 445, 20, 19, 7],⟨areaIndex (3,7,8),true,(127271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[396, 20, 426, 429, 7, 12, 11],⟨areaIndex (1,5,7),true,(235539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[397, 21, 427, 430, 2, 5, 4],⟨areaIndex (1,6,7),true,(94591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[398, 22, 428, 431, 11, 429],⟨areaIndex (2,5,7),true,(314663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[399, 23, 429, 432, 8, 9],⟨areaIndex (4,5,7),false,(382243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 420, 23, 33, 29, 19],⟨areaIndex (0,5,8),true,(118243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[318, 416, 5, 424, 15, 10, 431],⟨areaIndex (2,4,8),false,(72519/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[2, 417, 33, 422, 17, 5],⟨areaIndex (1,5,8),true,(9629/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(9629/40000)⟩, ⟨areaIndex (2,4,8),false,(72519/250000)⟩, ⟨areaIndex (0,5,8),true,(118243/500000)⟩,
   ⟨areaIndex (4,5,7),false,(382243/1000000)⟩, ⟨areaIndex (2,5,7),true,(314663/1000000)⟩, ⟨areaIndex (1,6,7),true,(94591/500000)⟩,
   ⟨areaIndex (1,5,7),true,(235539/500000)⟩, ⟨areaIndex (3,7,8),true,(127271/500000)⟩, ⟨areaIndex (1,2,6),true,(3741/31250)⟩,
   ⟨areaIndex (0,5,6),true,(150799/1000000)⟩, ⟨areaIndex (1,4,6),true,(251247/1000000)⟩, ⟨areaIndex (1,3,6),true,(299793/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[3, 418, 34, 423, 10, 442, 5],⟨areaIndex (1,6,8),true,(77451/500000)⟩⟩, .regular ⟨.polynomial 1,[464, 10, 443],⟨areaIndex (0,1,5),true,(336799/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[465, 453, 1],⟨areaIndex (0,1,8),true,(170451/500000)⟩⟩, .regular ⟨.polynomial 98,[456, 5, 426],⟨areaIndex (0,4,5),true,(211243/500000)⟩⟩,
   .regular ⟨.polynomial 78,[44, 4, 427],⟨areaIndex (1,4,5),true,(26447/50000)⟩⟩, .regular ⟨.polynomial 79,[441, 9, 20],⟨areaIndex (2,3,5),true,(418999/500000)⟩⟩,
   .regular ⟨.polynomial 91,[471, 5, 469, 26, 417],⟨areaIndex (1,2,6),true,(121033/1000000)⟩⟩, .regular ⟨.polynomial 109,[0, 7, 27, 449, 400],⟨areaIndex (1,2,5),true,(352699/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 441, 444, 442, 411],⟨areaIndex (2,5,7),true,(316759/1000000)⟩⟩, .regular ⟨.polynomial 110,[7, 35, 11, 1, 357],⟨areaIndex (0,2,5),true,(150439/250000)⟩⟩,
   .regular ⟨.polynomial 102,[0, 433, 6, 36, 22],⟨areaIndex (0,5,8),true,(120569/500000)⟩⟩, .regular ⟨.polynomial 103,[6, 429, 17, 434, 14],⟨areaIndex (1,5,8),true,(48661/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(48661/200000)⟩, ⟨areaIndex (0,5,8),true,(120569/500000)⟩, ⟨areaIndex (0,2,5),true,(150439/250000)⟩,
   ⟨areaIndex (2,5,7),true,(316759/1000000)⟩, ⟨areaIndex (1,2,5),true,(352699/1000000)⟩, ⟨areaIndex (1,2,6),true,(121033/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(418999/500000)⟩, ⟨areaIndex (1,4,5),true,(26447/50000)⟩, ⟨areaIndex (0,4,5),true,(211243/500000)⟩,
   ⟨areaIndex (0,1,8),true,(170451/500000)⟩, ⟨areaIndex (0,1,5),true,(336799/1000000)⟩, ⟨areaIndex (1,6,8),true,(77451/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 62,[6, 430, 3, 438, 332],⟨areaIndex (2,5,8),true,(222871/1000000)⟩⟩, .regular ⟨.polynomial 105,[10, 0, 2, 33, 361],⟨areaIndex (0,2,8),true,(561049/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 437, 467, 2, 364],⟨areaIndex (1,4,8),true,(50553/250000)⟩⟩, .regular ⟨.polynomial 66,[1, 438, 468, 2, 16],⟨areaIndex (0,5,8),true,(251329/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[364, 17, 1, 3, 439],⟨areaIndex (1,2,8),false,(67023/200000)⟩⟩, .regular ⟨.polynomial 94,[4, 480, 1, 10, 3, 459, 410],⟨areaIndex (0,2,5),true,(642731/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[35, 436, 451, 444, 454, 441, 407],⟨areaIndex (2,5,8),true,(227371/1000000)⟩⟩, .regular ⟨.polynomial 111,[484, 430, 2],⟨areaIndex (0,2,8),false,(73609/125000)⟩⟩,
   .regular ⟨.polynomial 85,[0, 370, 1],⟨areaIndex (0,2,5),false,(126037/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(126037/200000)⟩, ⟨areaIndex (0,2,8),false,(73609/125000)⟩, ⟨areaIndex (2,5,8),true,(227371/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(642731/1000000)⟩, ⟨areaIndex (1,2,8),false,(67023/200000)⟩, ⟨areaIndex (0,5,8),true,(251329/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(50553/250000)⟩, ⟨areaIndex (0,2,8),true,(561049/1000000)⟩, ⟨areaIndex (2,5,8),true,(222871/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (0,2,5)) (low := (642731/1000000))
    (high := (126037/200000)) hb35
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhppStage0
