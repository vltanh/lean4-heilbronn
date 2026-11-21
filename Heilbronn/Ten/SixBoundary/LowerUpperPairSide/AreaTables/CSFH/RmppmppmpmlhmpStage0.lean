module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((576479/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(598571/1000000)), ((119863/1000000),(341761/500000)), ((12551/25000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(143449/250000)), ((622619/1000000),(437703/500000)), ((745937/1000000),(1)), ((119863/1000000),(8623/15625))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(332690409837/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(810764859/1000000000)⟩, ⟨areaIndex (3,5,8),false,(691572127/2000000000)⟩,
   ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,8),false,(297561490119/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(734846241259/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (332690409837/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (810764859/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (691572127/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1083693/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (297561490119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946387453/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1509655531387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (734846241259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844492432641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (244515923/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 2 1 3 4 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 0 2 1 3 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 4 0 1 3 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 3 5 8 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (3,5,8,9)

def clause7 : Clause := [(relation7.index facts false).getD []]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation9 : Relation := .fan (0,2,8) 6

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,4,8) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (3,5,7) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (3,5,9) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 3 4 6 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,6,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,3,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 26, 48, 32, 3],⟨areaIndex (0,2,7),true,(167001/1000000)⟩⟩, .regular ⟨.polynomial 1,[40, 30, 36, 35, 7],⟨areaIndex (2,4,9),true,(10311/100000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 16, 31, 21, 3],⟨areaIndex (2,5,8),true,(111609/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 2, 26, 58, 44, 54, 15],⟨areaIndex (1,4,7),true,(118899/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 3, 24, 59, 45, 54, 16],⟨areaIndex (1,5,7),true,(91167/500000)⟩⟩, .regular ⟨.polynomial 5,[59, 37, 46, 56, 57, 44, 13],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 4, 20, 45, 24, 37, 10],⟨areaIndex (3,8,9),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 0, 21],⟨areaIndex (3,5,9),true,(297667/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[32],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[21, 46, 3, 8, 55, 40, 31],⟨areaIndex (4,7,8),true,(14871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[20, 37, 54, 59, 57, 49, 32],⟨areaIndex (3,4,6),true,(1627/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[20, 27, 56, 57, 63, 7, 6],⟨areaIndex (1,7,8),true,(106811/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106811/1000000)⟩, ⟨areaIndex (3,4,6),true,(1627/15625)⟩, ⟨areaIndex (4,7,8),true,(14871/125000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(297667/1000000)⟩, ⟨areaIndex (3,8,9),true,(111667/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(58953/500000)⟩, ⟨areaIndex (1,5,7),true,(91167/500000)⟩, ⟨areaIndex (1,4,7),true,(118899/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(111609/1000000)⟩, ⟨areaIndex (2,4,9),true,(10311/100000)⟩, ⟨areaIndex (0,2,7),true,(167001/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[21, 28, 57, 58, 6, 35, 32],⟨areaIndex (3,7,8),true,(118279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[20, 26, 53, 1, 56, 35, 34],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 33, 11, 50, 69, 68, 67],⟨areaIndex (0,1,8),true,(102629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 2, 41, 52, 70, 69, 0],⟨areaIndex (0,1,7),true,(106733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[20, 32, 13, 47, 51, 37, 8],⟨areaIndex (3,8,9),true,(39443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[20, 7, 43, 49, 51, 14],⟨areaIndex (2,5,7),true,(13827/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[21, 8, 44, 50, 9, 42, 20],⟨areaIndex (3,5,7),false,(639041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[22, 9, 45, 51, 23, 19],⟨areaIndex (4,5,7),false,(636059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 35, 7, 39, 74, 73, 4],⟨areaIndex (0,1,8),true,(53193/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 36, 11, 37, 55, 3],⟨areaIndex (2,5,8),true,(15211/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 37, 12, 38, 55, 52, 50],⟨areaIndex (2,6,8),true,(24039/200000)⟩⟩, .regular ⟨.polynomial 9,[72, 67, 0],⟨areaIndex (0,2,8),true,(61239/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(61239/200000)⟩, ⟨areaIndex (2,6,8),true,(24039/200000)⟩, ⟨areaIndex (2,5,8),true,(15211/125000)⟩,
   ⟨areaIndex (0,1,8),true,(53193/500000)⟩, ⟨areaIndex (4,5,7),false,(636059/1000000)⟩, ⟨areaIndex (3,5,7),false,(639041/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13827/100000)⟩, ⟨areaIndex (3,8,9),true,(39443/250000)⟩, ⟨areaIndex (0,1,7),true,(106733/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(102629/1000000)⟩, ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (3,7,8),true,(118279/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 10,[56, 50, 14],⟨areaIndex (2,4,8),true,(38121/125000)⟩⟩, .regular ⟨.polynomial 11,[44, 12, 40],⟨areaIndex (3,5,7),true,(304279/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[45, 9, 40],⟨areaIndex (3,5,9),true,(85943/250000)⟩⟩, .regular ⟨.polynomial 0,[78, 53, 3, 59, 30],⟨areaIndex (0,2,7),true,(42917/250000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 54, 60, 6, 31],⟨areaIndex (2,5,7),true,(7/50)⟩⟩, .regular ⟨.polynomial 14,[63, 44, 0, 45, 9],⟨areaIndex (2,5,8),true,(121941/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[84, 62, 71, 81, 14, 69, 38],⟨areaIndex (0,3,7),true,(60001/500000)⟩⟩, .regular ⟨.polynomial 15,[20, 2, 48, 65, 17, 61, 22],⟨areaIndex (4,6,7),true,(24413/250000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 60, 0],⟨areaIndex (2,4,6),true,(70913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[45, 70, 2, 5, 79, 8, 55],⟨areaIndex (4,7,8),true,(1539/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[44, 11, 78, 83, 81, 73, 56],⟨areaIndex (3,4,6),true,(106441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 51, 80, 81, 4, 21, 9],⟨areaIndex (3,7,8),true,(25623/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25623/200000)⟩, ⟨areaIndex (3,4,6),true,(106441/1000000)⟩, ⟨areaIndex (4,7,8),true,(1539/12500)⟩,
   ⟨areaIndex (2,4,6),true,(70913/250000)⟩, ⟨areaIndex (4,6,7),true,(24413/250000)⟩, ⟨areaIndex (0,3,7),true,(60001/500000)⟩,
   ⟨areaIndex (2,5,8),true,(121941/1000000)⟩, ⟨areaIndex (2,5,7),true,(7/50)⟩, ⟨areaIndex (0,2,7),true,(42917/250000)⟩,
   ⟨areaIndex (3,5,9),true,(85943/250000)⟩, ⟨areaIndex (3,5,7),true,(304279/1000000)⟩, ⟨areaIndex (2,4,8),true,(38121/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[41, 0, 62, 73, 91, 90, 15],⟨areaIndex (0,1,7),true,(2683/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[41, 53, 7, 12, 72, 58, 10],⟨areaIndex (3,8,9),true,(719/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[41, 4, 64, 70, 72, 8],⟨areaIndex (2,5,7),true,(35011/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 54, 3, 58, 93, 92, 2],⟨areaIndex (0,1,8),true,(13309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[20, 55, 6, 56, 74, 1],⟨areaIndex (2,5,8),true,(121947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[21, 56, 7, 57, 8, 71, 69],⟨areaIndex (2,6,8),true,(967/8000)⟩⟩,
   .regular ⟨.polynomial 9,[91, 86, 0],⟨areaIndex (0,2,8),true,(491/1600)⟩⟩, .regular ⟨.polynomial 17,[80, 69, 7],⟨areaIndex (2,3,8),true,(62823/200000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 70, 10],⟨areaIndex (2,4,8),true,(966/3125)⟩⟩, .regular ⟨.polynomial 11,[64, 9, 60],⟨areaIndex (3,5,7),true,(62823/200000)⟩⟩,
   .regular ⟨.polynomial 12,[65, 8, 60],⟨areaIndex (3,5,9),true,(1463/4000)⟩⟩, .regular ⟨.polynomial 0,[98, 73, 4, 79, 50],⟨areaIndex (0,2,7),true,(34357/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(34357/200000)⟩, ⟨areaIndex (3,5,9),true,(1463/4000)⟩, ⟨areaIndex (3,5,7),true,(62823/200000)⟩,
   ⟨areaIndex (2,4,8),true,(966/3125)⟩, ⟨areaIndex (2,3,8),true,(62823/200000)⟩, ⟨areaIndex (0,2,8),true,(491/1600)⟩,
   ⟨areaIndex (2,6,8),true,(967/8000)⟩, ⟨areaIndex (2,5,8),true,(121947/1000000)⟩, ⟨areaIndex (0,1,8),true,(13309/125000)⟩,
   ⟨areaIndex (2,5,7),true,(35011/250000)⟩, ⟨areaIndex (3,8,9),true,(719/4000)⟩, ⟨areaIndex (0,1,7),true,(2683/25000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[82, 74, 80, 7, 51],⟨areaIndex (2,5,7),true,(28009/200000)⟩⟩, .regular ⟨.polynomial 14,[83, 64, 0, 65, 29],⟨areaIndex (2,5,8),true,(30487/250000)⟩⟩,
   .regular ⟨.polynomial 5,[104, 82, 91, 101, 13, 89, 58],⟨areaIndex (0,3,7),true,(30023/250000)⟩⟩, .regular ⟨.polynomial 15,[16, 2, 68, 85, 37, 81, 42],⟨areaIndex (4,6,7),true,(49007/500000)⟩⟩,
   .regular ⟨.polynomial 16,[84, 80, 0],⟨areaIndex (2,4,6),true,(142007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[65, 90, 2, 5, 99, 8, 75],⟨areaIndex (4,7,8),true,(123733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 70, 99, 100, 3, 40, 8],⟨areaIndex (3,7,8),true,(25861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, true⟩,[46, 74, 5, 11, 67, 66],⟨areaIndex (0,2,8),false,(14683/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[61, 1, 82, 93, 111, 110, 16],⟨areaIndex (0,1,7),true,(107333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[61, 73, 7, 12, 92, 78, 10],⟨areaIndex (3,8,9),true,(94319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[38, 73, 4, 74, 5, 88, 86],⟨areaIndex (2,6,8),true,(3779/31250)⟩⟩, .regular ⟨.polynomial 9,[108, 103, 0],⟨areaIndex (0,2,8),true,(19183/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(19183/62500)⟩, ⟨areaIndex (2,6,8),true,(3779/31250)⟩, ⟨areaIndex (3,8,9),true,(94319/500000)⟩,
   ⟨areaIndex (0,1,7),true,(107333/1000000)⟩, ⟨areaIndex (0,2,8),false,(14683/20000)⟩, ⟨areaIndex (3,7,8),true,(25861/200000)⟩,
   ⟨areaIndex (4,7,8),true,(123733/1000000)⟩, ⟨areaIndex (2,4,6),true,(142007/500000)⟩, ⟨areaIndex (4,6,7),true,(49007/500000)⟩,
   ⟨areaIndex (0,3,7),true,(30023/250000)⟩, ⟨areaIndex (2,5,8),true,(30487/250000)⟩, ⟨areaIndex (2,5,7),true,(28009/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[92, 86, 6],⟨areaIndex (2,4,8),true,(309733/1000000)⟩⟩, .regular ⟨.polynomial 12,[80, 3, 75],⟨areaIndex (3,5,9),true,(187319/500000)⟩⟩,
   .regular ⟨.polynomial 0,[113, 88, 2, 94, 65],⟨areaIndex (0,2,7),true,(85897/500000)⟩⟩, .regular ⟨.polynomial 5,[117, 95, 104, 114, 6, 102, 71],⟨areaIndex (0,3,7),true,(60047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[76, 101, 0, 1, 110, 3, 86],⟨areaIndex (4,7,8),true,(123821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[9, 6, 109, 114, 112, 104, 87],⟨areaIndex (3,4,6),true,(26629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[70, 82, 16, 5, 101, 87, 4],⟨areaIndex (3,8,9),true,(3839/20000)⟩⟩, .regular ⟨.polynomial 10,[99, 93, 2],⟨areaIndex (2,4,8),true,(309821/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[87, 1, 82],⟨areaIndex (3,5,9),true,(7559/20000)⟩⟩, .regular ⟨.polynomial 15,[3, 20, 86, 103, 55, 99, 60],⟨areaIndex (4,6,7),true,(49013/500000)⟩⟩,
   .regular ⟨.polynomial 16,[102, 98, 0],⟨areaIndex (2,4,6),true,(142013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[83, 108, 7, 8, 117, 3, 93],⟨areaIndex (4,7,8),true,(123833/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(123833/1000000)⟩, ⟨areaIndex (2,4,6),true,(142013/500000)⟩, ⟨areaIndex (4,6,7),true,(49013/500000)⟩,
   ⟨areaIndex (3,5,9),true,(7559/20000)⟩, ⟨areaIndex (2,4,8),true,(309821/1000000)⟩, ⟨areaIndex (3,8,9),true,(3839/20000)⟩,
   ⟨areaIndex (3,4,6),true,(26629/250000)⟩, ⟨areaIndex (4,7,8),true,(123821/1000000)⟩, ⟨areaIndex (0,3,7),true,(60047/500000)⟩,
   ⟨areaIndex (0,2,7),true,(85897/500000)⟩, ⟨areaIndex (3,5,9),true,(187319/500000)⟩, ⟨areaIndex (2,4,8),true,(309733/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[76, 88, 22, 4, 107, 93, 3],⟨areaIndex (3,8,9),true,(96571/500000)⟩⟩, .regular ⟨.polynomial 10,[105, 99, 1],⟨areaIndex (2,4,8),true,(309833/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[93, 1, 88],⟨areaIndex (3,5,9),true,(189571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[87, 112, 11, 12, 121, 1, 97],⟨areaIndex (4,7,8),true,(24767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[80, 92, 26, 2, 111, 97, 1],⟨areaIndex (3,8,9),true,(38713/200000)⟩⟩, .regular ⟨.polynomial 10,[109, 103, 1],⟨areaIndex (2,4,8),true,(61967/200000)⟩⟩,
   .regular ⟨.polynomial 12,[97, 1, 92],⟨areaIndex (3,5,9),true,(75913/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[83, 95, 29, 1, 114, 100, 0],⟨areaIndex (3,8,9),true,(96857/500000)⟩⟩,
   .regular ⟨.polynomial 12,[99, 0, 94],⟨areaIndex (3,5,9),true,(189857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[85, 97, 31, 3, 116, 102, 0],⟨areaIndex (3,8,9),true,(193767/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 0, 96],⟨areaIndex (3,5,9),true,(379767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[87, 99, 33, 5, 118, 104, 0],⟨areaIndex (3,8,9),true,(38757/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(38757/200000)⟩, ⟨areaIndex (3,5,9),true,(379767/1000000)⟩, ⟨areaIndex (3,8,9),true,(193767/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(189857/500000)⟩, ⟨areaIndex (3,8,9),true,(96857/500000)⟩, ⟨areaIndex (3,5,9),true,(75913/200000)⟩,
   ⟨areaIndex (2,4,8),true,(61967/200000)⟩, ⟨areaIndex (3,8,9),true,(38713/200000)⟩, ⟨areaIndex (4,7,8),true,(24767/200000)⟩,
   ⟨areaIndex (3,5,9),true,(189571/500000)⟩, ⟨areaIndex (2,4,8),true,(309833/1000000)⟩, ⟨areaIndex (3,8,9),true,(96571/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[103, 0, 98],⟨areaIndex (3,5,9),true,(75957/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(75957/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(142013/500000)⟩,
   ⟨areaIndex (2,4,8),true,(61967/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(75957/200000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpStage0
