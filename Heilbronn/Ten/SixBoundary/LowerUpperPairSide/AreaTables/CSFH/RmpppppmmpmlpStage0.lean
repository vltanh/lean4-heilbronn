module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(756997/2000000)), ((21139/200000),(290301/500000)), ((576479/1000000),(881577/1000000)), ((469191/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(682909/1000000)), ((119863/1000000),(774649/1000000)), ((298907/1000000),(788577/1000000)), ((212863/1000000),(65741/100000)), ((21133/200000),(579557/1000000)), ((44629/100000),(223627/250000)), ((91873/125000),(1)), ((119863/1000000),(277863/500000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (4,6,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,4,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(205380943249/250000000000)⟩, ⟨areaIndex (3,5,9),false,(12684117/15625000)⟩, ⟨areaIndex (2,5,9),false,(371942684377/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩, ⟨areaIndex (1,8,9),false,(9999745609/12500000000)⟩,
   ⟨areaIndex (1,5,9),false,(95304245957/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(10522146629/15625000000)⟩,
   ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(1688826533731/2000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(255504651237/500000000000)⟩, ⟨areaIndex (0,1,3),false,(685347527903/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(6174034091/15625000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (205380943249/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (12684117/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (371942684377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946387453/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (9999745609/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95304245957/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (10522146629/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (154929/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1688826533731/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (255504651237/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (685347527903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (6174034091/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,2,3,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 9 2 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 1 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 0 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 0 3 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 8 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,5,7) 6

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 3 4 6 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,6,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 8 9 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 60, 69, 66, 15],⟨areaIndex (0,1,9),true,(94329/1000000)⟩⟩, .regular ⟨.polynomial 1,[54, 51, 53, 52, 9],⟨areaIndex (1,5,7),true,(150411/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[73, 47, 69, 59, 18],⟨areaIndex (1,2,5),true,(161509/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 49, 58, 50, 5],⟨areaIndex (1,2,3),true,(21391/200000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 45, 50, 49, 8],⟨areaIndex (2,4,9),true,(10311/100000)⟩⟩, .regular ⟨.polynomial 5,[75, 41, 70, 59, 12],⟨areaIndex (0,3,4),true,(27719/125000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 38, 58, 53, 13],⟨areaIndex (2,3,7),true,(95319/1000000)⟩⟩, .regular ⟨.polynomial 7,[72, 49, 68, 54, 22],⟨areaIndex (3,5,6),true,(41591/250000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 29, 68, 39, 9],⟨areaIndex (0,5,8),true,(39753/250000)⟩⟩, .regular ⟨.polynomial 9,[56, 30, 50, 40, 10],⟨areaIndex (2,5,8),true,(111469/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 51, 70, 65, 16],⟨areaIndex (0,2,9),true,(11917/125000)⟩⟩, .regular ⟨.polynomial 11,[34, 0, 50, 71, 1, 69, 20],⟨areaIndex (2,5,7),true,(54073/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(54073/500000)⟩, ⟨areaIndex (0,2,9),true,(11917/125000)⟩, ⟨areaIndex (2,5,8),true,(111469/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(39753/250000)⟩, ⟨areaIndex (3,5,6),true,(41591/250000)⟩, ⟨areaIndex (2,3,7),true,(95319/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(27719/125000)⟩, ⟨areaIndex (2,4,9),true,(10311/100000)⟩, ⟨areaIndex (1,2,3),true,(21391/200000)⟩,
   ⟨areaIndex (1,2,5),true,(161509/1000000)⟩, ⟨areaIndex (1,5,7),true,(150411/1000000)⟩, ⟨areaIndex (0,1,9),true,(94329/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 7, 33, 60, 42, 55, 15],⟨areaIndex (3,8,9),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 13,[83, 1, 78, 69, 82, 6, 20],⟨areaIndex (0,2,7),true,(104607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 52, 35, 0, 74, 53, 23],⟨areaIndex (2,5,7),true,(57483/500000)⟩⟩, .regular ⟨.polynomial 15,[85, 42, 80, 65, 84, 50, 22],⟨areaIndex (0,4,7),true,(152531/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 37, 50, 76, 78, 46, 16],⟨areaIndex (0,3,8),true,(135251/1000000)⟩⟩, .regular ⟨.polynomial 17,[79, 8, 43],⟨areaIndex (0,4,5),true,(86253/250000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 57, 46],⟨areaIndex (2,3,8),true,(281319/1000000)⟩⟩, .regular ⟨.polynomial 19,[22, 63, 4],⟨areaIndex (4,5,7),false,(673611/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 7, 41],⟨areaIndex (3,5,9),true,(297667/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (0,2,5),true,(86253/250000)⟩⟩,
   .regular ⟨.polynomial 22,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[70],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(86253/250000)⟩,
   ⟨areaIndex (3,5,9),true,(297667/1000000)⟩, ⟨areaIndex (4,5,7),false,(673611/1000000)⟩, ⟨areaIndex (2,3,8),true,(281319/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(86253/250000)⟩, ⟨areaIndex (0,3,8),true,(135251/1000000)⟩, ⟨areaIndex (0,4,7),true,(152531/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(57483/500000)⟩, ⟨areaIndex (0,2,7),true,(104607/1000000)⟩, ⟨areaIndex (3,8,9),true,(111667/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[42, 18, 88, 11, 87, 68, 59],⟨areaIndex (4,7,8),true,(22697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, true⟩,[40, 57, 17, 9, 45, 33],⟨areaIndex (1,3,8),false,(77907/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[39, 53, 18, 89, 95, 77, 25],⟨areaIndex (1,7,8),true,(99881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[40, 54, 19, 90, 91, 63, 60],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[40, 54, 87, 13, 100, 86, 84],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 1, 2, 82, 85, 76, 67],⟨areaIndex (2,7,9),true,(115203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[36, 51, 80, 3, 85, 65, 64],⟨areaIndex (3,4,7),true,(114623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 63, 22, 13, 103, 102, 101],⟨areaIndex (0,1,8),true,(115859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 64, 23, 14, 10],⟨areaIndex (2,3,8),false,(702531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 65, 24, 15, 82, 37],⟨areaIndex (2,4,8),false,(334143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 6, 74, 28, 106, 105, 2],⟨areaIndex (0,1,7),true,(120723/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120723/1000000)⟩, ⟨areaIndex (2,4,8),false,(334143/500000)⟩, ⟨areaIndex (2,3,8),false,(702531/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(115859/1000000)⟩, ⟨areaIndex (3,4,7),true,(114623/1000000)⟩, ⟨areaIndex (2,7,9),true,(115203/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (1,7,8),true,(99881/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(77907/100000)⟩, ⟨areaIndex (4,7,8),true,(22697/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[39, 63, 21, 80, 13, 72],⟨areaIndex (3,5,7),false,(680909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[40, 64, 22, 81, 83, 70, 16],⟨areaIndex (3,7,9),true,(11459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[41, 64, 28, 81, 13, 14],⟨areaIndex (3,4,8),false,(267309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[42, 65, 29, 82, 85, 72, 18],⟨areaIndex (3,8,9),true,(39443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 14, 79, 84, 15, 1],⟨areaIndex (3,4,7),false,(258033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 64, 12, 72, 111, 110, 5],⟨areaIndex (0,1,8),true,(12219/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[43, 63, 2, 73, 55, 52],⟨areaIndex (0,8,9),false,(192163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[44, 64, 3, 74, 20, 89],⟨areaIndex (2,3,8),false,(68853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[45, 65, 4, 75, 92, 47, 39],⟨areaIndex (2,4,8),false,(654207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[25, 68, 19, 71, 21, 4],⟨areaIndex (3,4,8),false,(257131/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 69],⟨areaIndex (1,3,5),true,(699731/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 110, 99],⟨areaIndex (0,1,3),true,(306723/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(306723/1000000)⟩, ⟨areaIndex (1,3,5),true,(699731/1000000)⟩, ⟨areaIndex (3,4,8),false,(257131/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(654207/1000000)⟩, ⟨areaIndex (2,3,8),false,(68853/100000)⟩, ⟨areaIndex (0,8,9),false,(192163/250000)⟩,
   ⟨areaIndex (0,1,8),true,(12219/100000)⟩, ⟨areaIndex (3,4,7),false,(258033/1000000)⟩, ⟨areaIndex (3,8,9),true,(39443/250000)⟩,
   ⟨areaIndex (3,4,8),false,(267309/1000000)⟩, ⟨areaIndex (3,7,9),true,(11459/100000)⟩, ⟨areaIndex (3,5,7),false,(680909/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[18, 98, 92],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 27,[101, 99, 17],⟨areaIndex (1,3,4),true,(300623/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[94, 89, 24],⟨areaIndex (2,4,8),true,(59897/200000)⟩⟩, .regular ⟨.polynomial 29,[36, 20, 73],⟨areaIndex (2,5,9),true,(323169/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 21, 72],⟨areaIndex (2,8,9),true,(301203/1000000)⟩⟩, .regular ⟨.polynomial 31,[84, 24, 76],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 14, 75],⟨areaIndex (3,5,9),true,(85943/250000)⟩⟩, .regular ⟨.polynomial 33,[81, 29, 78],⟨areaIndex (4,5,7),true,(59897/200000)⟩⟩,
   .regular ⟨.polynomial 0,[127, 116, 125, 45, 71],⟨areaIndex (0,1,9),true,(94609/1000000)⟩⟩, .regular ⟨.polynomial 2,[128, 102, 35, 8, 73],⟨areaIndex (1,2,5),true,(47523/250000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 104, 113, 105, 60],⟨areaIndex (1,2,3),true,(1727/15625)⟩⟩, .regular ⟨.polynomial 4,[107, 7, 105, 104, 36],⟨areaIndex (2,4,9),true,(56677/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(56677/500000)⟩, ⟨areaIndex (1,2,3),true,(1727/15625)⟩, ⟨areaIndex (1,2,5),true,(47523/250000)⟩,
   ⟨areaIndex (0,1,9),true,(94609/1000000)⟩, ⟨areaIndex (4,5,7),true,(59897/200000)⟩, ⟨areaIndex (3,5,9),true,(85943/250000)⟩,
   ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(301203/1000000)⟩, ⟨areaIndex (2,5,9),true,(323169/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59897/200000)⟩, ⟨areaIndex (1,3,4),true,(300623/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[1, 6, 112, 107, 67],⟨areaIndex (2,3,7),true,(49407/500000)⟩⟩, .regular ⟨.polynomial 9,[108, 82, 9, 92, 62],⟨areaIndex (2,5,8),true,(116529/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[114, 6, 112, 8, 21],⟨areaIndex (1,5,7),true,(216531/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 11, 123, 118, 69],⟨areaIndex (0,2,9),true,(99803/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 34, 12, 116, 110, 1, 41],⟨areaIndex (1,7,9),true,(24509/250000)⟩⟩, .regular ⟨.polynomial 13,[17, 50, 130, 35, 134, 4, 72],⟨areaIndex (0,2,7),true,(123851/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 35, 87, 0, 126, 105, 23],⟨areaIndex (2,5,7),true,(3837/31250)⟩⟩, .regular ⟨.polynomial 15,[19, 11, 132, 117, 136, 35, 74],⟨areaIndex (0,4,7),true,(168719/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 91, 118, 99, 120, 94, 27],⟨areaIndex (1,5,8),true,(43847/250000)⟩⟩, .regular ⟨.polynomial 37,[117, 91, 105, 38, 114, 31, 46],⟨areaIndex (4,7,9),true,(55817/500000)⟩⟩,
   .regular ⟨.polynomial 38,[77, 1, 101],⟨areaIndex (1,3,8),false,(721783/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 110, 42],⟨areaIndex (2,3,8),true,(307107/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(307107/1000000)⟩, ⟨areaIndex (1,3,8),false,(721783/1000000)⟩, ⟨areaIndex (4,7,9),true,(55817/500000)⟩,
   ⟨areaIndex (1,5,8),true,(43847/250000)⟩, ⟨areaIndex (0,4,7),true,(168719/1000000)⟩, ⟨areaIndex (2,5,7),true,(3837/31250)⟩,
   ⟨areaIndex (0,2,7),true,(123851/1000000)⟩, ⟨areaIndex (1,7,9),true,(24509/250000)⟩, ⟨areaIndex (0,2,9),true,(99803/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(216531/1000000)⟩, ⟨areaIndex (2,5,8),true,(116529/1000000)⟩, ⟨areaIndex (2,3,7),true,(49407/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[75, 116, 5],⟨areaIndex (4,5,7),false,(665793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[90, 12, 136, 7, 135, 22, 107],⟨areaIndex (4,7,8),true,(115741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[86, 100, 65, 136, 38, 124, 11],⟨areaIndex (1,7,8),true,(111129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[87, 101, 66, 137, 138, 43, 21],⟨areaIndex (3,7,8),true,(122397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[87, 6, 134, 8, 147, 27, 131],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 1, 2, 129, 132, 123, 24],⟨areaIndex (2,7,9),true,(59913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[83, 98, 13, 3, 28, 112, 111],⟨areaIndex (3,4,7),true,(7321/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[56, 110, 17, 7, 15, 92, 89],⟨areaIndex (0,8,9),false,(76771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 4, 119, 19, 151, 32, 38],⟨areaIndex (0,1,7),true,(15757/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[37, 5, 120, 20, 23, 34, 12],⟨areaIndex (1,5,7),true,(9953/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[38, 6, 121, 21, 124, 74, 106],⟨areaIndex (5,6,7),true,(102909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[86, 27, 16, 127, 60, 119],⟨areaIndex (3,5,7),false,(672041/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(672041/1000000)⟩, ⟨areaIndex (5,6,7),true,(102909/1000000)⟩, ⟨areaIndex (1,5,7),true,(9953/40000)⟩,
   ⟨areaIndex (0,1,7),true,(15757/125000)⟩, ⟨areaIndex (0,8,9),false,(76771/100000)⟩, ⟨areaIndex (3,4,7),true,(7321/62500)⟩,
   ⟨areaIndex (2,7,9),true,(59913/500000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(122397/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(111129/1000000)⟩, ⟨areaIndex (4,7,8),true,(115741/1000000)⟩, ⟨areaIndex (4,5,7),false,(665793/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[87, 28, 17, 128, 130, 117, 29],⟨areaIndex (3,7,9),true,(59727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[88, 111, 23, 34, 131, 118, 30],⟨areaIndex (3,8,9),true,(178191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[41, 12, 125, 130, 61, 40],⟨areaIndex (3,4,7),false,(255553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 110, 11, 118, 39, 156, 6],⟨areaIndex (0,1,8),true,(2543/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[89, 109, 2, 119, 136, 91, 28],⟨areaIndex (2,4,8),false,(653033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 112, 15, 115, 65, 2],⟨areaIndex (3,4,8),false,(256211/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 113],⟨areaIndex (1,3,5),true,(710979/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 154, 143],⟨areaIndex (0,1,3),true,(39007/125000)⟩⟩,
   .regular ⟨.polynomial 39,[153, 151, 9],⟨areaIndex (0,5,7),true,(288909/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 143, 137],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 27,[146, 144, 15],⟨areaIndex (1,3,4),true,(9473/31250)⟩⟩, .regular ⟨.polynomial 40,[102, 147, 13],⟨areaIndex (3,5,7),false,(324173/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(324173/500000)⟩, ⟨areaIndex (1,3,4),true,(9473/31250)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,5,7),true,(288909/1000000)⟩, ⟨areaIndex (0,1,3),true,(39007/125000)⟩, ⟨areaIndex (1,3,5),true,(710979/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(256211/1000000)⟩, ⟨areaIndex (2,4,8),false,(653033/1000000)⟩, ⟨areaIndex (0,1,8),true,(2543/20000)⟩,
   ⟨areaIndex (3,4,7),false,(255553/1000000)⟩, ⟨areaIndex (3,8,9),true,(178191/1000000)⟩, ⟨areaIndex (3,7,9),true,(59727/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[140, 135, 22],⟨areaIndex (2,4,8),true,(301741/1000000)⟩⟩, .regular ⟨.polynomial 29,[30, 19, 119],⟨areaIndex (2,5,9),true,(33561/100000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 20, 118],⟨areaIndex (2,8,9),true,(152913/500000)⟩⟩, .regular ⟨.polynomial 31,[130, 23, 122],⟨areaIndex (3,5,7),true,(308397/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[131, 14, 121],⟨areaIndex (3,5,9),true,(364191/1000000)⟩⟩, .regular ⟨.polynomial 33,[127, 27, 124],⟨areaIndex (4,5,7),true,(301741/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[173, 162, 171, 38, 117],⟨areaIndex (0,1,9),true,(11893/125000)⟩⟩, .regular ⟨.polynomial 2,[174, 148, 81, 9, 119],⟨areaIndex (1,2,5),true,(38181/200000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 150, 159, 151, 106],⟨areaIndex (1,2,3),true,(11063/100000)⟩⟩, .regular ⟨.polynomial 4,[153, 7, 151, 150, 82],⟨areaIndex (2,4,9),true,(57489/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 6, 158, 153, 113],⟨areaIndex (2,3,7),true,(99639/1000000)⟩⟩, .regular ⟨.polynomial 9,[154, 128, 9, 138, 108],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(58977/500000)⟩, ⟨areaIndex (2,3,7),true,(99639/1000000)⟩, ⟨areaIndex (2,4,9),true,(57489/500000)⟩,
   ⟨areaIndex (1,2,3),true,(11063/100000)⟩, ⟨areaIndex (1,2,5),true,(38181/200000)⟩, ⟨areaIndex (0,1,9),true,(11893/125000)⟩,
   ⟨areaIndex (4,5,7),true,(301741/1000000)⟩, ⟨areaIndex (3,5,9),true,(364191/1000000)⟩, ⟨areaIndex (3,5,7),true,(308397/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(152913/500000)⟩, ⟨areaIndex (2,5,9),true,(33561/100000)⟩, ⟨areaIndex (2,4,8),true,(301741/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[5, 10, 168, 163, 114],⟨areaIndex (0,2,9),true,(50613/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 32, 11, 161, 155, 27, 86],⟨areaIndex (1,7,9),true,(105993/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 43, 175, 33, 179, 3, 117],⟨areaIndex (0,2,7),true,(128467/1000000)⟩⟩, .regular ⟨.polynomial 14,[102, 33, 132, 0, 171, 150, 31],⟨areaIndex (2,5,7),true,(31113/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 10, 177, 162, 181, 33, 119],⟨areaIndex (0,4,7),true,(171279/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 136, 163, 144, 165, 139, 26],⟨areaIndex (1,5,8),true,(44501/250000)⟩⟩,
   .regular ⟨.polynomial 37,[162, 136, 150, 36, 159, 29, 91],⟨areaIndex (4,7,9),true,(11583/100000)⟩⟩, .regular ⟨.polynomial 38,[122, 1, 146],⟨areaIndex (1,3,8),false,(719167/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 155, 40],⟨areaIndex (2,3,8),true,(78759/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[134, 10, 180, 6, 179, 20, 151],⟨areaIndex (4,7,8),true,(115989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[130, 144, 109, 180, 37, 168, 36],⟨areaIndex (1,7,8),true,(115639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 145, 110, 181, 182, 40, 19],⟨areaIndex (3,7,8),true,(123763/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123763/1000000)⟩, ⟨areaIndex (1,7,8),true,(115639/1000000)⟩, ⟨areaIndex (4,7,8),true,(115989/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(78759/250000)⟩, ⟨areaIndex (1,3,8),false,(719167/1000000)⟩, ⟨areaIndex (4,7,9),true,(11583/100000)⟩,
   ⟨areaIndex (1,5,8),true,(44501/250000)⟩, ⟨areaIndex (0,4,7),true,(171279/1000000)⟩, ⟨areaIndex (2,5,7),true,(31113/250000)⟩,
   ⟨areaIndex (0,2,7),true,(128467/1000000)⟩, ⟨areaIndex (1,7,9),true,(105993/1000000)⟩, ⟨areaIndex (0,2,9),true,(50613/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[131, 5, 178, 7, 191, 26, 175],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 1, 2, 173, 176, 167, 22],⟨areaIndex (2,7,9),true,(120521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[127, 142, 12, 3, 27, 156, 155],⟨areaIndex (3,4,7),true,(29357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[100, 154, 15, 6, 14, 136, 133],⟨areaIndex (0,8,9),false,(383709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[80, 4, 163, 17, 195, 32, 36],⟨areaIndex (0,1,7),true,(127529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[81, 5, 164, 18, 21, 34, 11],⟨areaIndex (1,5,7),true,(31539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[129, 24, 14, 170, 172, 159, 25],⟨areaIndex (3,7,9),true,(15201/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[130, 153, 19, 30, 173, 160, 26],⟨areaIndex (3,8,9),true,(185821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[39, 10, 167, 172, 103, 38],⟨areaIndex (3,4,7),false,(63833/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[33, 152, 9, 160, 37, 198, 4],⟨areaIndex (0,1,8),true,(64687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[34, 153, 10, 161, 106, 1],⟨areaIndex (3,4,8),false,(254839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[132, 152, 3, 162, 179, 134, 25],⟨areaIndex (2,4,8),false,(652847/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(652847/1000000)⟩, ⟨areaIndex (3,4,8),false,(254839/1000000)⟩, ⟨areaIndex (0,1,8),true,(64687/500000)⟩,
   ⟨areaIndex (3,4,7),false,(63833/250000)⟩, ⟨areaIndex (3,8,9),true,(185821/1000000)⟩, ⟨areaIndex (3,7,9),true,(15201/125000)⟩,
   ⟨areaIndex (1,5,7),true,(31539/125000)⟩, ⟨areaIndex (0,1,7),true,(127529/1000000)⟩, ⟨areaIndex (0,8,9),false,(383709/500000)⟩,
   ⟨areaIndex (3,4,7),true,(29357/250000)⟩, ⟨areaIndex (2,7,9),true,(120521/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[13, 155],⟨areaIndex (1,3,5),true,(715489/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 196, 185],⟨areaIndex (0,1,3),true,(313529/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 184, 178],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 27,[187, 185, 12],⟨areaIndex (1,3,4),true,(75857/250000)⟩⟩,
   .regular ⟨.polynomial 40,[143, 188, 10],⟨areaIndex (3,5,7),false,(644859/1000000)⟩⟩, .regular ⟨.polynomial 28,[181, 176, 19],⟨areaIndex (2,4,8),true,(301989/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 16, 160],⟨areaIndex (2,5,9),true,(337973/1000000)⟩⟩, .regular ⟨.polynomial 30,[178, 17, 159],⟨areaIndex (2,8,9),true,(306521/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[171, 20, 163],⟨areaIndex (3,5,7),true,(309763/1000000)⟩⟩, .regular ⟨.polynomial 32,[172, 13, 162],⟨areaIndex (3,5,9),true,(371821/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[168, 24, 165],⟨areaIndex (4,5,7),true,(301989/1000000)⟩⟩, .regular ⟨.polynomial 0,[214, 203, 212, 34, 158],⟨areaIndex (0,1,9),true,(19063/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(19063/200000)⟩, ⟨areaIndex (4,5,7),true,(301989/1000000)⟩, ⟨areaIndex (3,5,9),true,(371821/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(309763/1000000)⟩, ⟨areaIndex (2,8,9),true,(306521/1000000)⟩, ⟨areaIndex (2,5,9),true,(337973/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(301989/1000000)⟩, ⟨areaIndex (3,5,7),false,(644859/1000000)⟩, ⟨areaIndex (1,3,4),true,(75857/250000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,1,3),true,(313529/1000000)⟩, ⟨areaIndex (1,3,5),true,(715489/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[215, 189, 122, 9, 160],⟨areaIndex (1,2,5),true,(19099/100000)⟩⟩, .regular ⟨.polynomial 3,[0, 191, 200, 192, 147],⟨areaIndex (1,2,3),true,(1383/12500)⟩⟩,
   .regular ⟨.polynomial 4,[194, 7, 192, 191, 123],⟨areaIndex (2,4,9),true,(115287/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 6, 199, 194, 154],⟨areaIndex (2,3,7),true,(19959/200000)⟩⟩,
   .regular ⟨.polynomial 9,[195, 169, 9, 179, 149],⟨areaIndex (2,5,8),true,(4729/40000)⟩⟩, .regular ⟨.polynomial 10,[5, 10, 209, 204, 155],⟨areaIndex (0,2,9),true,(101523/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 29, 11, 202, 196, 24, 127],⟨areaIndex (1,7,9),true,(1682/15625)⟩⟩, .regular ⟨.polynomial 13,[17, 39, 216, 30, 220, 3, 158],⟨areaIndex (0,2,7),true,(64673/500000)⟩⟩,
   .regular ⟨.polynomial 14,[143, 30, 173, 0, 212, 191, 28],⟨areaIndex (2,5,7),true,(499/4000)⟩⟩, .regular ⟨.polynomial 15,[19, 10, 218, 203, 222, 30, 160],⟨areaIndex (0,4,7),true,(85917/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 177, 204, 185, 206, 180, 25],⟨areaIndex (1,5,8),true,(35653/200000)⟩⟩, .regular ⟨.polynomial 37,[203, 177, 191, 33, 200, 28, 132],⟨areaIndex (4,7,9),true,(117549/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(117549/1000000)⟩, ⟨areaIndex (1,5,8),true,(35653/200000)⟩, ⟨areaIndex (0,4,7),true,(85917/500000)⟩,
   ⟨areaIndex (2,5,7),true,(499/4000)⟩, ⟨areaIndex (0,2,7),true,(64673/500000)⟩, ⟨areaIndex (1,7,9),true,(1682/15625)⟩,
   ⟨areaIndex (0,2,9),true,(101523/1000000)⟩, ⟨areaIndex (2,5,8),true,(4729/40000)⟩, ⟨areaIndex (2,3,7),true,(19959/200000)⟩,
   ⟨areaIndex (2,4,9),true,(115287/1000000)⟩, ⟨areaIndex (1,2,3),true,(1383/12500)⟩, ⟨areaIndex (1,2,5),true,(19099/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[163, 1, 187],⟨areaIndex (1,3,8),false,(359453/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 196, 37],⟨areaIndex (2,3,8),true,(158279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[175, 10, 221, 6, 220, 20, 192],⟨areaIndex (4,7,8),true,(116017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[171, 185, 150, 221, 34, 209, 33],⟨areaIndex (1,7,8),true,(116233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[172, 186, 151, 222, 223, 37, 19],⟨areaIndex (3,7,8),true,(123987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[172, 5, 219, 7, 232, 26, 216],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 1, 2, 214, 217, 208, 22],⟨areaIndex (2,7,9),true,(120621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[168, 183, 12, 3, 27, 197, 196],⟨areaIndex (3,4,7),true,(58731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[141, 195, 15, 6, 14, 177, 174],⟨areaIndex (0,8,9),false,(2398/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[121, 4, 204, 17, 236, 31, 35],⟨areaIndex (0,1,7),true,(64029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[122, 5, 205, 18, 21, 33, 11],⟨areaIndex (1,5,7),true,(253119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[170, 24, 14, 211, 213, 200, 25],⟨areaIndex (3,7,9),true,(122413/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(122413/1000000)⟩, ⟨areaIndex (1,5,7),true,(253119/1000000)⟩, ⟨areaIndex (0,1,7),true,(64029/500000)⟩,
   ⟨areaIndex (0,8,9),false,(2398/3125)⟩, ⟨areaIndex (3,4,7),true,(58731/500000)⟩, ⟨areaIndex (2,7,9),true,(120621/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(123987/1000000)⟩, ⟨areaIndex (1,7,8),true,(116233/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(116017/1000000)⟩, ⟨areaIndex (2,3,8),true,(158279/500000)⟩, ⟨areaIndex (1,3,8),false,(359453/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[171, 194, 19, 30, 214, 201, 26],⟨areaIndex (3,8,9),true,(188511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[37, 10, 208, 213, 144, 38],⟨areaIndex (3,4,7),false,(127561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[33, 193, 9, 201, 36, 239, 4],⟨areaIndex (0,1,8),true,(6493/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[34, 194, 10, 202, 147, 1],⟨areaIndex (3,4,8),false,(63633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[173, 193, 3, 203, 220, 175, 25],⟨areaIndex (2,4,8),false,(163203/250000)⟩⟩, .regular ⟨.polynomial 24,[13, 196],⟨areaIndex (1,3,5),true,(716083/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 237, 226],⟨areaIndex (0,1,3),true,(157029/500000)⟩⟩, .regular ⟨.polynomial 26,[13, 225, 219],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[228, 226, 12],⟨areaIndex (1,3,4),true,(151731/500000)⟩⟩, .regular ⟨.polynomial 40,[184, 229, 10],⟨areaIndex (3,5,7),false,(161013/250000)⟩⟩,
   .regular ⟨.polynomial 28,[222, 217, 19],⟨areaIndex (2,4,8),true,(302017/1000000)⟩⟩, .regular ⟨.polynomial 29,[26, 16, 201],⟨areaIndex (2,5,9),true,(338371/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(338371/1000000)⟩, ⟨areaIndex (2,4,8),true,(302017/1000000)⟩, ⟨areaIndex (3,5,7),false,(161013/250000)⟩,
   ⟨areaIndex (1,3,4),true,(151731/500000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,1,3),true,(157029/500000)⟩,
   ⟨areaIndex (1,3,5),true,(716083/1000000)⟩, ⟨areaIndex (2,4,8),false,(163203/250000)⟩, ⟨areaIndex (3,4,8),false,(63633/250000)⟩,
   ⟨areaIndex (0,1,8),true,(6493/50000)⟩, ⟨areaIndex (3,4,7),false,(127561/500000)⟩, ⟨areaIndex (3,8,9),true,(188511/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[219, 17, 200],⟨areaIndex (2,8,9),true,(306621/1000000)⟩⟩, .regular ⟨.polynomial 31,[212, 20, 204],⟨areaIndex (3,5,7),true,(309987/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[213, 13, 203],⟨areaIndex (3,5,9),true,(374511/1000000)⟩⟩, .regular ⟨.polynomial 33,[209, 24, 206],⟨areaIndex (4,5,7),true,(302017/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[255, 244, 253, 34, 199],⟨areaIndex (0,1,9),true,(1907/20000)⟩⟩, .regular ⟨.polynomial 2,[256, 230, 163, 9, 201],⟨areaIndex (1,2,5),true,(191/1000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 232, 241, 233, 188],⟨areaIndex (1,2,3),true,(55321/500000)⟩⟩, .regular ⟨.polynomial 4,[235, 7, 233, 232, 164],⟨areaIndex (2,4,9),true,(115339/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 6, 240, 235, 195],⟨areaIndex (2,3,7),true,(4991/50000)⟩⟩, .regular ⟨.polynomial 9,[236, 210, 9, 220, 190],⟨areaIndex (2,5,8),true,(118271/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 10, 250, 245, 196],⟨areaIndex (0,2,9),true,(4063/40000)⟩⟩, .regular ⟨.polynomial 35,[8, 29, 11, 243, 237, 24, 168],⟨areaIndex (1,7,9),true,(54061/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(54061/500000)⟩, ⟨areaIndex (0,2,9),true,(4063/40000)⟩, ⟨areaIndex (2,5,8),true,(118271/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4991/50000)⟩, ⟨areaIndex (2,4,9),true,(115339/1000000)⟩, ⟨areaIndex (1,2,3),true,(55321/500000)⟩,
   ⟨areaIndex (1,2,5),true,(191/1000)⟩, ⟨areaIndex (0,1,9),true,(1907/20000)⟩, ⟨areaIndex (4,5,7),true,(302017/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(374511/1000000)⟩, ⟨areaIndex (3,5,7),true,(309987/1000000)⟩, ⟨areaIndex (2,8,9),true,(306621/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[17, 39, 257, 30, 261, 3, 199],⟨areaIndex (0,2,7),true,(64763/500000)⟩⟩, .regular ⟨.polynomial 14,[184, 30, 214, 0, 253, 232, 28],⟨areaIndex (2,5,7),true,(62401/500000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 10, 259, 244, 263, 30, 201],⟨areaIndex (0,4,7),true,(172007/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 218, 245, 226, 247, 221, 25],⟨areaIndex (1,5,8),true,(22303/125000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 218, 232, 33, 241, 28, 173],⟨areaIndex (4,7,9),true,(3693/31250)⟩⟩, .regular ⟨.polynomial 38,[204, 1, 228],⟨areaIndex (1,3,8),false,(718747/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 237, 37],⟨areaIndex (2,3,8),true,(316807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[216, 10, 262, 6, 261, 20, 233],⟨areaIndex (4,7,8),true,(5801/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[212, 226, 191, 262, 34, 250, 33],⟨areaIndex (1,7,8),true,(116393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[213, 227, 192, 263, 264, 37, 19],⟨areaIndex (3,7,8),true,(124021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[213, 5, 260, 7, 273, 26, 257],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[210, 21, 36, 255, 221, 217],⟨areaIndex (0,5,7),false,(681911/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(681911/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,8),true,(124021/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(116393/1000000)⟩, ⟨areaIndex (4,7,8),true,(5801/50000)⟩, ⟨areaIndex (2,3,8),true,(316807/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(718747/1000000)⟩, ⟨areaIndex (4,7,9),true,(3693/31250)⟩, ⟨areaIndex (1,5,8),true,(22303/125000)⟩,
   ⟨areaIndex (0,4,7),true,(172007/1000000)⟩, ⟨areaIndex (2,5,7),true,(62401/500000)⟩, ⟨areaIndex (0,2,7),true,(64763/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 2, 3, 256, 259, 250, 23],⟨areaIndex (2,7,9),true,(377/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[210, 225, 13, 4, 28, 239, 238],⟨areaIndex (3,4,7),true,(58733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[183, 237, 16, 7, 15, 219, 216],⟨areaIndex (0,8,9),false,(15347/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[163, 5, 246, 18, 278, 32, 36],⟨areaIndex (0,1,7),true,(64101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[164, 6, 247, 19, 22, 34, 12],⟨areaIndex (1,5,7),true,(253311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[212, 235, 19, 30, 255, 242, 26],⟨areaIndex (3,8,9),true,(94721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[37, 10, 249, 254, 185, 38],⟨areaIndex (3,4,7),false,(10203/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[33, 234, 9, 242, 36, 280, 3],⟨areaIndex (0,1,8),true,(130003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[34, 235, 10, 243, 188, 1],⟨areaIndex (3,4,8),false,(254461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[214, 234, 3, 244, 261, 216, 25],⟨areaIndex (2,4,8),false,(326403/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 237],⟨areaIndex (1,3,5),true,(716243/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 278, 267],⟨areaIndex (0,1,3),true,(157101/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(157101/500000)⟩, ⟨areaIndex (1,3,5),true,(716243/1000000)⟩, ⟨areaIndex (2,4,8),false,(326403/500000)⟩,
   ⟨areaIndex (3,4,8),false,(254461/1000000)⟩, ⟨areaIndex (0,1,8),true,(130003/1000000)⟩, ⟨areaIndex (3,4,7),false,(10203/40000)⟩,
   ⟨areaIndex (3,8,9),true,(94721/500000)⟩, ⟨areaIndex (1,5,7),true,(253311/1000000)⟩, ⟨areaIndex (0,1,7),true,(64101/500000)⟩,
   ⟨areaIndex (0,8,9),false,(15347/20000)⟩, ⟨areaIndex (3,4,7),true,(58733/500000)⟩, ⟨areaIndex (2,7,9),true,(377/3125)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[268, 266, 10],⟨areaIndex (1,3,4),true,(151733/500000)⟩⟩, .regular ⟨.polynomial 40,[224, 269, 8],⟨areaIndex (3,5,7),false,(32193/50000)⟩⟩,
   .regular ⟨.polynomial 28,[262, 257, 18],⟨areaIndex (2,4,8),true,(15101/50000)⟩⟩, .regular ⟨.polynomial 29,[25, 14, 241],⟨areaIndex (2,5,9),true,(169221/500000)⟩⟩,
   .regular ⟨.polynomial 30,[259, 15, 240],⟨areaIndex (2,8,9),true,(3833/12500)⟩⟩, .regular ⟨.polynomial 31,[252, 19, 244],⟨areaIndex (3,5,7),true,(310021/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[253, 12, 243],⟨areaIndex (3,5,9),true,(187721/500000)⟩⟩, .regular ⟨.polynomial 0,[294, 283, 292, 32, 238],⟨areaIndex (0,1,9),true,(95357/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 2, 276, 271, 231],⟨areaIndex (2,3,7),true,(6239/62500)⟩⟩, .regular ⟨.polynomial 9,[272, 246, 5, 256, 226],⟨areaIndex (2,5,8),true,(118279/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 6, 286, 281, 232],⟨areaIndex (0,2,9),true,(6349/62500)⟩⟩, .regular ⟨.polynomial 35,[4, 24, 7, 279, 273, 18, 204],⟨areaIndex (1,7,9),true,(27067/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(27067/250000)⟩, ⟨areaIndex (0,2,9),true,(6349/62500)⟩, ⟨areaIndex (2,5,8),true,(118279/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6239/62500)⟩, ⟨areaIndex (0,1,9),true,(95357/1000000)⟩, ⟨areaIndex (3,5,9),true,(187721/500000)⟩,
   ⟨areaIndex (3,5,7),true,(310021/1000000)⟩, ⟨areaIndex (2,8,9),true,(3833/12500)⟩, ⟨areaIndex (2,5,9),true,(169221/500000)⟩,
   ⟨areaIndex (2,4,8),true,(15101/50000)⟩, ⟨areaIndex (3,5,7),false,(32193/50000)⟩, ⟨areaIndex (1,3,4),true,(151733/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 13,[12, 34, 293, 25, 297, 3, 235],⟨areaIndex (0,2,7),true,(64781/500000)⟩⟩, .regular ⟨.polynomial 14,[220, 24, 250, 0, 289, 268, 22],⟨areaIndex (2,5,7),true,(124811/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 253, 280, 261, 282, 256, 19],⟨areaIndex (1,5,8),true,(89229/500000)⟩⟩, .regular ⟨.polynomial 38,[238, 0, 262],⟨areaIndex (1,3,8),false,(718713/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 271, 30],⟨areaIndex (2,3,8),true,(63369/200000)⟩⟩, .regular ⟨.polynomial 41,[3, 28, 255],⟨areaIndex (2,5,9),true,(338451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[246, 260, 225, 296, 26, 284, 25],⟨areaIndex (1,7,8),true,(58217/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[247, 261, 226, 297, 298, 29, 13],⟨areaIndex (3,7,8),true,(62013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,1,2, false⟩,[32, 153, 295, 297, 307, 50, 33],⟨areaIndex (1,2,6),true,(54681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[244, 15, 28, 289, 255, 251],⟨areaIndex (0,5,7),false,(681899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 2, 3, 290, 293, 284, 17],⟨areaIndex (2,7,9),true,(30161/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[244, 259, 11, 4, 22, 273, 272],⟨areaIndex (3,4,7),true,(117467/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(117467/1000000)⟩, ⟨areaIndex (2,7,9),true,(30161/250000)⟩, ⟨areaIndex (0,5,7),false,(681899/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(54681/500000)⟩, ⟨areaIndex (3,7,8),true,(62013/500000)⟩, ⟨areaIndex (1,7,8),true,(58217/500000)⟩,
   ⟨areaIndex (2,5,9),true,(338451/1000000)⟩, ⟨areaIndex (2,3,8),true,(63369/200000)⟩, ⟨areaIndex (1,3,8),false,(718713/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(89229/500000)⟩, ⟨areaIndex (2,5,7),true,(124811/1000000)⟩, ⟨areaIndex (0,2,7),true,(64781/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[217, 271, 14, 7, 13, 253, 250],⟨areaIndex (0,8,9),false,(191837/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[197, 5, 280, 16, 312, 25, 29],⟨areaIndex (0,1,7),true,(64121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[198, 6, 281, 17, 56, 27, 11],⟨areaIndex (1,5,7),true,(63339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[246, 269, 17, 24, 289, 276, 20],⟨areaIndex (3,8,9),true,(189761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[30, 44, 283, 288, 219, 31],⟨areaIndex (3,4,7),false,(51013/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[27, 268, 9, 276, 29, 314, 3],⟨areaIndex (0,1,8),true,(130041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[247, 267, 2, 277, 293, 12],⟨areaIndex (2,5,8),true,(2957/25000)⟩⟩, .regular ⟨.polynomial 25,[5, 310, 299],⟨areaIndex (0,1,3),true,(157121/500000)⟩⟩,
   .regular ⟨.polynomial 27,[300, 298, 8],⟨areaIndex (1,3,4),true,(303467/1000000)⟩⟩, .regular ⟨.polynomial 30,[288, 10, 269],⟨areaIndex (2,8,9),true,(76661/250000)⟩⟩,
   .regular ⟨.polynomial 31,[281, 14, 273],⟨areaIndex (3,5,7),true,(155013/500000)⟩⟩, .regular ⟨.polynomial 32,[282, 7, 272],⟨areaIndex (3,5,9),true,(375761/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(375761/1000000)⟩, ⟨areaIndex (3,5,7),true,(155013/500000)⟩, ⟨areaIndex (2,8,9),true,(76661/250000)⟩,
   ⟨areaIndex (1,3,4),true,(303467/1000000)⟩, ⟨areaIndex (0,1,3),true,(157121/500000)⟩, ⟨areaIndex (2,5,8),true,(2957/25000)⟩,
   ⟨areaIndex (0,1,8),true,(130041/1000000)⟩, ⟨areaIndex (3,4,7),false,(51013/200000)⟩, ⟨areaIndex (3,8,9),true,(189761/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(63339/250000)⟩, ⟨areaIndex (0,1,7),true,(64121/500000)⟩, ⟨areaIndex (0,8,9),false,(191837/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[4, 288, 317, 3, 259],⟨areaIndex (0,3,4),true,(242211/1000000)⟩⟩, .regular ⟨.polynomial 6,[66, 2, 305, 300, 260],⟨areaIndex (2,3,7),true,(3993/40000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 24, 319, 51, 323, 0, 261],⟨areaIndex (0,2,7),true,(12957/100000)⟩⟩, .regular ⟨.polynomial 14,[246, 16, 276, 0, 315, 294, 14],⟨areaIndex (2,5,7),true,(62407/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 279, 306, 287, 308, 282, 11],⟨areaIndex (1,5,8),true,(89233/500000)⟩⟩, .regular ⟨.polynomial 38,[264, 0, 288],⟨areaIndex (1,3,8),false,(143741/200000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 19, 280],⟨areaIndex (2,5,9),true,(169229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[271, 285, 250, 321, 17, 309, 16],⟨areaIndex (1,7,8),true,(29111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,4, false⟩,[22, 177, 319, 321, 7, 296, 20],⟨areaIndex (3,4,6),true,(23771/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 25, 1, 313, 316, 307, 11],⟨areaIndex (2,7,9),true,(24129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[218, 26, 301, 8, 333, 14, 16],⟨areaIndex (0,1,7),true,(128253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[266, 289, 16, 44, 309, 296, 11],⟨areaIndex (3,8,9),true,(189871/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(189871/1000000)⟩, ⟨areaIndex (0,1,7),true,(128253/1000000)⟩, ⟨areaIndex (2,7,9),true,(24129/200000)⟩,
   ⟨areaIndex (3,4,6),true,(23771/200000)⟩, ⟨areaIndex (1,7,8),true,(29111/250000)⟩, ⟨areaIndex (2,5,9),true,(169229/500000)⟩,
   ⟨areaIndex (1,3,8),false,(143741/200000)⟩, ⟨areaIndex (1,5,8),true,(89233/500000)⟩, ⟨areaIndex (2,5,7),true,(62407/500000)⟩,
   ⟨areaIndex (0,2,7),true,(12957/100000)⟩, ⟨areaIndex (2,3,7),true,(3993/40000)⟩, ⟨areaIndex (0,3,4),true,(242211/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[265, 285, 0, 295, 311, 5],⟨areaIndex (2,5,8),true,(118281/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 328, 317],⟨areaIndex (0,1,3),true,(314253/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[305, 4, 286],⟨areaIndex (2,8,9),true,(61329/200000)⟩⟩, .regular ⟨.polynomial 32,[298, 3, 288],⟨areaIndex (3,5,9),true,(375871/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 12, 297, 313, 28, 310, 245],⟨areaIndex (4,6,7),true,(2489/25000)⟩⟩, .regular ⟨.polynomial 13,[3, 13, 334, 66, 338, 15, 276],⟨areaIndex (0,2,7),true,(129573/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 333, 16],⟨areaIndex (0,2,3),true,(161199/500000)⟩⟩, .regular ⟨.polynomial 44,[315, 311, 2],⟨areaIndex (2,4,6),true,(7139/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[275, 298, 7, 53, 318, 305, 4],⟨areaIndex (3,8,9),true,(47477/250000)⟩⟩, .regular ⟨.polynomial 32,[304, 0, 294],⟨areaIndex (3,5,9),true,(93977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[277, 300, 9, 55, 320, 307, 0],⟨areaIndex (3,8,9),true,(189921/1000000)⟩⟩, .regular ⟨.polynomial 32,[306, 0, 296],⟨areaIndex (3,5,9),true,(375921/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(375921/1000000)⟩, ⟨areaIndex (3,8,9),true,(189921/1000000)⟩, ⟨areaIndex (3,5,9),true,(93977/250000)⟩,
   ⟨areaIndex (3,8,9),true,(47477/250000)⟩, ⟨areaIndex (2,4,6),true,(7139/25000)⟩, ⟨areaIndex (0,2,3),true,(161199/500000)⟩,
   ⟨areaIndex (0,2,7),true,(129573/1000000)⟩, ⟨areaIndex (4,6,7),true,(2489/25000)⟩, ⟨areaIndex (3,5,9),true,(375871/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(61329/200000)⟩, ⟨areaIndex (0,1,3),true,(314253/1000000)⟩, ⟨areaIndex (2,5,8),true,(118281/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 45,[5, 297, 341, 9, 254, 1, 253],⟨areaIndex (0,8,9),true,(339933/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(339933/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(288909/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(39753/250000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,8,9),true,(339933/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(54681/500000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(7139/25000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(375921/1000000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpStage0
