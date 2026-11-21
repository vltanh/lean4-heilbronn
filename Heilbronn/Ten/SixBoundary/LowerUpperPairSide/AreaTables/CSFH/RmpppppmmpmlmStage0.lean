module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlmStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false,
   Bracket.fact (3,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (4,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) true, Bracket.fact (1,6,8) true,
   Bracket.fact (3,6,7) false, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (0,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(12684117/15625000)⟩, ⟨areaIndex (3,5,6),false,(174062031/200000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩, ⟨areaIndex (1,8,9),false,(9999745609/12500000000)⟩, ⟨areaIndex (1,5,9),false,(95304245957/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(13091803397/15625000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(107794450083/250000000000)⟩, ⟨areaIndex (1,2,7),false,(25503629281/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(1688826533731/2000000000000)⟩, ⟨areaIndex (0,1,3),false,(685347527903/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(293670173177/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,6),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(6174034091/15625000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(311173466269/2000000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(2533196603/15625000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (12684117/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (174062031/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (13091803397/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (107794450083/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (25503629281/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (685347527903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (293670173177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (6174034091/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (311173466269/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (2533196603/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,6) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,4,6,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,5,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 8 1 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 6 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 1 2 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,2,4)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,6)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,5,6)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (3,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[(1,2,7),(0,1,2)]), ((-1023/1000),[(1,2,7)]), ((1023/1000),[(0,2,7)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,6)]), ((-1),[(5,7,8)]), ((-1),[(6,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 6 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,1,5,6,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 3 2 5 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 6 0 2 4 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 1 7 2 3 5 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 6 1 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 8 1 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 9 1 2 3 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,5,6,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,6,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 1 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 4 1 3 5 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,4,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (4,5,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 6 0 3 4 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,3,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,2,7) 6

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 6 7 0 1 3 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,3,6,7)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,5,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 60, 54],⟨areaIndex (2,3,6),false,(127/250)⟩⟩, .regular ⟨.polynomial 1,[12, 61, 44],⟨areaIndex (1,5,6),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 44, 32],⟨areaIndex (2,3,8),false,(190097/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 33, 27],⟨areaIndex (3,6,8),false,(684311/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 54, 64, 55, 14],⟨areaIndex (1,4,6),true,(143491/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 52, 62, 54, 18],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 49, 66, 52, 17],⟨areaIndex (2,4,6),true,(16637/100000)⟩⟩, .regular ⟨.polynomial 7,[70, 38, 60, 55, 15],⟨areaIndex (2,3,7),true,(35949/250000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 28, 49, 38, 8],⟨areaIndex (2,5,8),true,(111469/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 29, 39, 32, 9],⟨areaIndex (5,6,8),true,(111469/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 42, 64, 53, 9],⟨areaIndex (1,5,6),true,(36019/250000)⟩⟩, .regular ⟨.polynomial 10,[71, 43, 65, 54, 9],⟨areaIndex (2,3,6),true,(124077/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(124077/1000000)⟩, ⟨areaIndex (1,5,6),true,(36019/250000)⟩, ⟨areaIndex (5,6,8),true,(111469/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(111469/1000000)⟩, ⟨areaIndex (2,3,7),true,(35949/250000)⟩, ⟨areaIndex (2,4,6),true,(16637/100000)⟩,
   ⟨areaIndex (2,4,9),true,(108869/1000000)⟩, ⟨areaIndex (1,4,6),true,(143491/1000000)⟩, ⟨areaIndex (3,6,8),false,(684311/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(190097/250000)⟩, ⟨areaIndex (1,5,6),false,(294941/500000)⟩, ⟨areaIndex (2,3,6),false,(127/250)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[42, 6, 32, 61, 41, 56, 14],⟨areaIndex (3,8,9),true,(4491/40000)⟩⟩, .regular ⟨.polynomial 12,[68, 51, 44, 71, 66, 4, 10],⟨areaIndex (1,5,7),true,(200883/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 2, 52, 46, 5, 42, 10],⟨areaIndex (2,5,7),true,(15791/125000)⟩⟩, .regular ⟨.polynomial 14,[77, 37, 67, 53, 76, 40, 17],⟨areaIndex (1,7,8),true,(18041/125000)⟩⟩,
   .regular ⟨.polynomial 15,[34, 31, 78],⟨areaIndex (0,1,4),false,(15039/31250)⟩⟩, .regular ⟨.polynomial 16,[77, 71, 5],⟨areaIndex (1,2,3),true,(310077/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[78, 7, 61],⟨areaIndex (1,2,5),true,(82519/250000)⟩⟩, .regular ⟨.polynomial 18,[11, 57, 46],⟨areaIndex (2,3,8),true,(82449/250000)⟩⟩,
   .regular ⟨.polynomial 19,[50, 7, 40],⟨areaIndex (3,5,9),true,(11931/40000)⟩⟩, .support 20 ⟨areaIndex (1,2,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [80, 39] ⟨areaIndex (0,2,7),true,(49727/250000)⟩,
   .support 21 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [81, 31] ⟨areaIndex (1,7,9),true,(80703/500000)⟩, .regular ⟨.polynomial 22,[89],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(80703/500000)⟩, ⟨areaIndex (0,2,7),true,(49727/250000)⟩,
   ⟨areaIndex (3,5,9),true,(11931/40000)⟩, ⟨areaIndex (2,3,8),true,(82449/250000)⟩, ⟨areaIndex (1,2,5),true,(82519/250000)⟩,
   ⟨areaIndex (1,2,3),true,(310077/1000000)⟩, ⟨areaIndex (0,1,4),false,(15039/31250)⟩, ⟨areaIndex (1,7,8),true,(18041/125000)⟩,
   ⟨areaIndex (2,5,7),true,(15791/125000)⟩, ⟨areaIndex (1,5,7),true,(200883/1000000)⟩, ⟨areaIndex (3,8,9),true,(4491/40000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[72],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[43, 19, 94, 5, 44, 9],⟨areaIndex (1,3,7),false,(414277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[44, 20, 95, 6, 93, 72, 62],⟨areaIndex (4,7,8),true,(22697/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 55, 93, 94, 96, 64, 60],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[42, 23, 25, 90, 38, 5, 66],⟨areaIndex (3,5,6),false,(844957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[43, 76, 82, 90, 44, 4],⟨areaIndex (2,3,7),false,(235647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[44, 77, 83, 91, 39, 34],⟨areaIndex (4,5,7),false,(564571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,7, true⟩,[44, 76, 22, 93, 5, 1, 64],⟨areaIndex (3,6,7),false,(374527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[45, 77, 23, 94, 18, 72, 56],⟨areaIndex (6,7,8),true,(6197/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[43, 66, 21, 88, 17, 83],⟨areaIndex (2,3,7),true,(152553/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152553/1000000)⟩, ⟨areaIndex (6,7,8),true,(6197/62500)⟩, ⟨areaIndex (3,6,7),false,(374527/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(564571/1000000)⟩, ⟨areaIndex (2,3,7),false,(235647/500000)⟩, ⟨areaIndex (3,5,6),false,(844957/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (4,7,8),true,(22697/200000)⟩, ⟨areaIndex (1,3,7),false,(414277/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[40, 55, 13, 20, 92, 70, 69],⟨areaIndex (3,4,7),true,(114623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[12, 67, 28, 17, 19, 45],⟨areaIndex (1,3,8),false,(367579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[13, 68, 29, 18, 19, 93],⟨areaIndex (1,5,8),true,(3723/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 69, 30, 19, 14],⟨areaIndex (2,3,8),false,(702531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[15, 70, 31, 20, 13, 14],⟨areaIndex (3,4,8),false,(134197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 11, 79, 5, 22, 96, 2],⟨areaIndex (1,5,7),true,(229853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[2, 12, 80, 6, 15, 1],⟨areaIndex (3,4,7),false,(257327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[3, 13, 81, 7, 86, 75, 33],⟨areaIndex (5,6,7),true,(176569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[46, 70, 35, 88, 91, 77, 23],⟨areaIndex (3,8,9),true,(31593/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[14, 1, 73, 76, 117, 115, 114],⟨areaIndex (0,1,7),true,(32967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[15, 2, 74, 77, 15],⟨areaIndex (3,5,7),false,(143847/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[0, 69, 17, 77, 102, 5],⟨areaIndex (1,5,8),true,(74661/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(74661/500000)⟩, ⟨areaIndex (3,5,7),false,(143847/250000)⟩, ⟨areaIndex (0,1,7),true,(32967/250000)⟩,
   ⟨areaIndex (3,8,9),true,(31593/200000)⟩, ⟨areaIndex (5,6,7),true,(176569/1000000)⟩, ⟨areaIndex (3,4,7),false,(257327/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(229853/1000000)⟩, ⟨areaIndex (3,4,8),false,(134197/500000)⟩, ⟨areaIndex (2,3,8),false,(702531/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(3723/31250)⟩, ⟨areaIndex (1,3,8),false,(367579/500000)⟩, ⟨areaIndex (3,4,7),true,(114623/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,6, false⟩,[1, 70, 18, 78, 17, 14],⟨areaIndex (3,6,8),false,(632351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,1,5, true⟩,[0, 14, 19, 77, 104, 38, 1],⟨areaIndex (1,5,7),true,(9243/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[1, 15, 20, 78, 97, 89, 87],⟨areaIndex (2,7,9),true,(24071/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[18, 73, 22, 77, 97, 36],⟨areaIndex (2,5,8),true,(13513/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[19, 74, 23, 78, 26, 9],⟨areaIndex (3,4,8),false,(30947/125000)⟩⟩, .regular ⟨.polynomial 25,[37, 75],⟨areaIndex (1,3,5),true,(372089/500000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 19],⟨areaIndex (3,5,6),true,(349501/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 122, 108],⟨areaIndex (0,1,3),true,(79467/250000)⟩⟩,
   .regular ⟨.polynomial 28,[109, 107, 19],⟨areaIndex (1,3,4),true,(300623/1000000)⟩⟩, .regular ⟨.polynomial 2,[32, 5, 87],⟨areaIndex (2,3,8),false,(67887/100000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 96, 29],⟨areaIndex (2,4,8),true,(59897/200000)⟩⟩, .regular ⟨.polynomial 30,[44, 8, 80],⟨areaIndex (2,5,9),true,(339683/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(339683/1000000)⟩, ⟨areaIndex (2,4,8),true,(59897/200000)⟩, ⟨areaIndex (2,3,8),false,(67887/100000)⟩,
   ⟨areaIndex (1,3,4),true,(300623/1000000)⟩, ⟨areaIndex (0,1,3),true,(79467/250000)⟩, ⟨areaIndex (3,5,6),true,(349501/500000)⟩,
   ⟨areaIndex (1,3,5),true,(372089/500000)⟩, ⟨areaIndex (3,4,8),false,(30947/125000)⟩, ⟨areaIndex (2,5,8),true,(13513/100000)⟩,
   ⟨areaIndex (2,7,9),true,(24071/200000)⟩, ⟨areaIndex (1,5,7),true,(9243/40000)⟩, ⟨areaIndex (3,6,8),false,(632351/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 31,[98, 9, 79],⟨areaIndex (2,8,9),true,(61271/200000)⟩⟩, .regular ⟨.polynomial 32,[91, 31, 83],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[92, 17, 82],⟨areaIndex (3,5,9),true,(68793/200000)⟩⟩, .regular ⟨.polynomial 34,[112, 3, 110, 109, 38],⟨areaIndex (2,4,9),true,(11551/100000)⟩⟩,
   .regular ⟨.polynomial 35,[46, 1, 10, 111, 39],⟨areaIndex (1,3,9),true,(24237/125000)⟩⟩, .regular ⟨.polynomial 36,[119, 3, 118, 10, 73],⟨areaIndex (3,6,7),true,(1879/20000)⟩⟩,
   .regular ⟨.polynomial 37,[137, 7, 131, 128, 81],⟨areaIndex (1,4,8),true,(4009/31250)⟩⟩, .regular ⟨.polynomial 38,[129, 100, 10, 3, 73],⟨areaIndex (2,3,4),true,(59237/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 90, 98, 24, 21],⟨areaIndex (5,6,8),true,(70759/500000)⟩⟩, .regular ⟨.polynomial 40,[91, 51, 107, 15, 17, 122, 31],⟨areaIndex (2,5,7),true,(150461/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[116, 139, 136, 130, 46, 65, 85],⟨areaIndex (1,5,6),true,(18507/125000)⟩⟩, .regular ⟨.polynomial 42,[8, 130, 11, 124, 118, 21, 46],⟨areaIndex (1,7,9),true,(164329/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(164329/1000000)⟩, ⟨areaIndex (1,5,6),true,(18507/125000)⟩, ⟨areaIndex (2,5,7),true,(150461/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(70759/500000)⟩, ⟨areaIndex (2,3,4),true,(59237/500000)⟩, ⟨areaIndex (1,4,8),true,(4009/31250)⟩,
   ⟨areaIndex (3,6,7),true,(1879/20000)⟩, ⟨areaIndex (1,3,9),true,(24237/125000)⟩, ⟨areaIndex (2,4,9),true,(11551/100000)⟩,
   ⟨areaIndex (3,5,9),true,(68793/200000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(61271/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[18, 111, 9, 132, 7, 115, 77],⟨areaIndex (2,3,6),true,(7819/62500)⟩⟩, .regular ⟨.polynomial 44,[16, 95, 124, 103, 126, 99, 30],⟨areaIndex (1,5,8),true,(175869/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[56, 95, 127, 14, 133, 11, 79],⟨areaIndex (2,3,7),true,(164099/1000000)⟩⟩, .regular ⟨.polynomial 14,[137, 97, 127, 113, 56, 46, 77],⟨areaIndex (1,7,8),true,(78693/500000)⟩⟩,
   .regular ⟨.polynomial 16,[136, 130, 3],⟨areaIndex (1,2,3),true,(4861/15625)⟩⟩, .regular ⟨.polynomial 17,[137, 6, 120],⟨areaIndex (1,2,5),true,(41757/125000)⟩⟩,
   .regular ⟨.polynomial 46,[86, 131, 16],⟨areaIndex (1,5,7),false,(297939/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 5, 105],⟨areaIndex (1,4,5),true,(397157/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 110, 11],⟨areaIndex (3,6,8),false,(610439/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 51, 46],⟨areaIndex (3,6,8),true,(61679/200000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (2,4,5),false,(440763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[99, 8, 150, 61, 148, 24, 117],⟨areaIndex (4,7,8),true,(115741/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(115741/1000000)⟩, ⟨areaIndex (2,4,5),false,(440763/500000)⟩, ⟨areaIndex (3,6,8),true,(61679/200000)⟩,
   ⟨areaIndex (3,6,8),false,(610439/1000000)⟩, ⟨areaIndex (1,4,5),true,(397157/1000000)⟩, ⟨areaIndex (1,5,7),false,(297939/500000)⟩,
   ⟨areaIndex (1,2,5),true,(41757/125000)⟩, ⟨areaIndex (1,2,3),true,(4861/15625)⟩, ⟨areaIndex (1,7,8),true,(78693/500000)⟩,
   ⟨areaIndex (2,3,7),true,(164099/1000000)⟩, ⟨areaIndex (1,5,8),true,(175869/1000000)⟩, ⟨areaIndex (2,3,6),true,(7819/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[98, 110, 148, 149, 151, 47, 22],⟨areaIndex (3,7,8),true,(120557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[97, 130, 136, 144, 92, 2],⟨areaIndex (4,5,7),false,(141141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[97, 129, 15, 146, 10, 124, 108],⟨areaIndex (6,7,8),true,(100717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[91, 106, 15, 11, 30, 121, 120],⟨areaIndex (3,4,7),true,(7321/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[63, 26, 18, 13, 101, 99],⟨areaIndex (1,2,7),false,(252281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[31, 4, 127, 14, 11, 35, 15],⟨areaIndex (1,5,7),true,(140907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[32, 5, 128, 15, 63, 37],⟨areaIndex (3,4,7),false,(124979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[33, 6, 129, 16, 134, 36, 22],⟨areaIndex (5,6,7),true,(37549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 118, 40, 33, 139, 125, 29],⟨areaIndex (3,8,9),true,(178261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[62, 1, 27, 31, 37, 163, 162],⟨areaIndex (0,1,7),true,(35741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[63, 2, 28, 32, 63],⟨areaIndex (3,5,7),false,(281631/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[64, 26, 13, 125, 103, 149],⟨areaIndex (1,3,8),false,(705113/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(705113/1000000)⟩, ⟨areaIndex (3,5,7),false,(281631/500000)⟩, ⟨areaIndex (0,1,7),true,(35741/250000)⟩,
   ⟨areaIndex (3,8,9),true,(178261/1000000)⟩, ⟨areaIndex (5,6,7),true,(37549/200000)⟩, ⟨areaIndex (3,4,7),false,(124979/500000)⟩,
   ⟨areaIndex (1,5,7),true,(140907/500000)⟩, ⟨areaIndex (1,2,7),false,(252281/500000)⟩, ⟨areaIndex (3,4,7),true,(7321/62500)⟩,
   ⟨areaIndex (6,7,8),true,(100717/1000000)⟩, ⟨areaIndex (4,5,7),false,(141141/250000)⟩, ⟨areaIndex (3,7,8),true,(120557/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 118, 11, 126, 144, 26],⟨areaIndex (2,5,8),true,(34857/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[2, 119, 12, 127, 71, 6],⟨areaIndex (3,4,8),false,(15389/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[17, 11, 13, 32, 145, 137, 37],⟨areaIndex (2,7,9),true,(31459/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[13, 121, 15, 125, 161, 21, 158],⟨areaIndex (1,2,8),true,(358649/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 122],⟨areaIndex (1,3,5),true,(189309/250000)⟩⟩, .regular ⟨.polynomial 26,[123, 14],⟨areaIndex (3,5,6),true,(700567/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 169, 155],⟨areaIndex (0,1,3),true,(82241/250000)⟩⟩, .regular ⟨.polynomial 28,[156, 154, 15],⟨areaIndex (1,3,4),true,(9473/31250)⟩⟩,
   .regular ⟨.polynomial 2,[79, 7, 134],⟨areaIndex (2,3,8),false,(168643/250000)⟩⟩, .regular ⟨.polynomial 29,[150, 143, 21],⟨areaIndex (2,4,8),true,(301741/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 7, 127],⟨areaIndex (2,5,9),true,(369297/1000000)⟩⟩, .regular ⟨.polynomial 31,[145, 8, 126],⟨areaIndex (2,8,9),true,(77959/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(77959/250000)⟩, ⟨areaIndex (2,5,9),true,(369297/1000000)⟩, ⟨areaIndex (2,4,8),true,(301741/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(168643/250000)⟩, ⟨areaIndex (1,3,4),true,(9473/31250)⟩, ⟨areaIndex (0,1,3),true,(82241/250000)⟩,
   ⟨areaIndex (3,5,6),true,(700567/1000000)⟩, ⟨areaIndex (1,3,5),true,(189309/250000)⟩, ⟨areaIndex (1,2,8),true,(358649/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(31459/250000)⟩, ⟨areaIndex (3,4,8),false,(15389/62500)⟩, ⟨areaIndex (2,5,8),true,(34857/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[138, 23, 130],⟨areaIndex (3,5,7),true,(306557/1000000)⟩⟩, .regular ⟨.polynomial 33,[139, 16, 129],⟨areaIndex (3,5,9),true,(364261/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[172, 160, 170, 161, 21],⟨areaIndex (1,4,6),true,(72529/500000)⟩⟩, .regular ⟨.polynomial 34,[43, 4, 158, 157, 86],⟨areaIndex (2,4,9),true,(59699/500000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 2, 11, 159, 87],⟨areaIndex (1,3,9),true,(101293/500000)⟩⟩, .regular ⟨.polynomial 36,[167, 4, 166, 11, 121],⟨areaIndex (3,6,7),true,(1478/15625)⟩⟩,
   .regular ⟨.polynomial 37,[185, 8, 179, 176, 129],⟨areaIndex (1,4,8),true,(128703/1000000)⟩⟩, .regular ⟨.polynomial 38,[177, 148, 11, 3, 121],⟨areaIndex (2,3,4),true,(120227/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 138, 146, 24, 21],⟨areaIndex (5,6,8),true,(36667/250000)⟩⟩, .regular ⟨.polynomial 50,[1, 187, 163, 14, 91, 135, 92],⟨areaIndex (0,1,4),true,(1031/6250)⟩⟩,
   .regular ⟨.polynomial 40,[140, 41, 156, 17, 21, 171, 22],⟨areaIndex (2,5,7),true,(159297/1000000)⟩⟩, .regular ⟨.polynomial 41,[165, 188, 185, 179, 95, 8, 134],⟨areaIndex (1,5,6),true,(18569/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(18569/125000)⟩, ⟨areaIndex (2,5,7),true,(159297/1000000)⟩, ⟨areaIndex (0,1,4),true,(1031/6250)⟩,
   ⟨areaIndex (5,6,8),true,(36667/250000)⟩, ⟨areaIndex (2,3,4),true,(120227/1000000)⟩, ⟨areaIndex (1,4,8),true,(128703/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(1478/15625)⟩, ⟨areaIndex (1,3,9),true,(101293/500000)⟩, ⟨areaIndex (2,4,9),true,(59699/500000)⟩,
   ⟨areaIndex (1,4,6),true,(72529/500000)⟩, ⟨areaIndex (3,5,9),true,(364261/1000000)⟩, ⟨areaIndex (3,5,7),true,(306557/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[10, 179, 13, 173, 167, 30, 95],⟨areaIndex (1,7,9),true,(178811/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 183, 174, 167, 42, 94, 129],⟨areaIndex (2,4,7),true,(11987/125000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 161, 12, 182, 9, 165, 127],⟨areaIndex (2,3,6),true,(64603/500000)⟩⟩, .regular ⟨.polynomial 12,[22, 161, 14, 23, 176, 26, 18],⟨areaIndex (1,5,7),true,(57321/200000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 146, 175, 154, 177, 150, 33],⟨areaIndex (1,5,8),true,(181989/1000000)⟩⟩, .regular ⟨.polynomial 45,[48, 146, 178, 18, 184, 15, 130],⟨areaIndex (2,3,7),true,(173031/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[188, 148, 46, 164, 48, 42, 43],⟨areaIndex (1,7,8),true,(2484/15625)⟩⟩, .regular ⟨.polynomial 16,[187, 181, 4],⟨areaIndex (1,2,3),true,(157603/500000)⟩⟩,
   .regular ⟨.polynomial 17,[188, 8, 171],⟨areaIndex (1,2,5),true,(41819/125000)⟩⟩, .regular ⟨.polynomial 46,[137, 182, 20],⟨areaIndex (1,5,7),false,(295307/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 5, 156],⟨areaIndex (1,4,5),true,(100923/250000)⟩⟩, .regular ⟨.polynomial 52,[9, 169, 47],⟨areaIndex (2,4,8),true,(304637/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(304637/1000000)⟩, ⟨areaIndex (1,4,5),true,(100923/250000)⟩, ⟨areaIndex (1,5,7),false,(295307/500000)⟩,
   ⟨areaIndex (1,2,5),true,(41819/125000)⟩, ⟨areaIndex (1,2,3),true,(157603/500000)⟩, ⟨areaIndex (1,7,8),true,(2484/15625)⟩,
   ⟨areaIndex (2,3,7),true,(173031/1000000)⟩, ⟨areaIndex (1,5,8),true,(181989/1000000)⟩, ⟨areaIndex (1,5,7),true,(57321/200000)⟩,
   ⟨areaIndex (2,3,6),true,(64603/500000)⟩, ⟨areaIndex (2,4,7),true,(11987/125000)⟩, ⟨areaIndex (1,7,9),true,(178811/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[18, 47, 45],⟨areaIndex (3,6,8),true,(157933/500000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (2,4,5),false,(879773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[150, 8, 201, 112, 199, 2, 168],⟨areaIndex (4,7,8),true,(29077/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[149, 161, 199, 200, 202, 47, 26],⟨areaIndex (3,7,8),true,(121489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[148, 129, 25, 196, 144, 111, 172],⟨areaIndex (3,5,6),false,(844789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,8, true⟩,[148, 180, 17, 197, 41, 32, 167],⟨areaIndex (3,6,8),false,(603601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[149, 181, 18, 198, 11, 176, 160],⟨areaIndex (6,7,8),true,(25227/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,4, false⟩,[147, 30, 15, 192, 201, 112, 185],⟨areaIndex (2,4,7),true,(97523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[144, 159, 19, 13, 36, 174, 173],⟨areaIndex (3,4,7),true,(29357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[116, 32, 22, 15, 154, 152],⟨areaIndex (1,2,7),false,(499261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[37, 6, 180, 16, 13, 41, 17],⟨areaIndex (1,5,7),true,(288771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[38, 7, 181, 17, 116, 45],⟨areaIndex (3,4,7),false,(248481/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(248481/1000000)⟩, ⟨areaIndex (1,5,7),true,(288771/1000000)⟩, ⟨areaIndex (1,2,7),false,(499261/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(29357/250000)⟩, ⟨areaIndex (2,4,7),true,(97523/1000000)⟩, ⟨areaIndex (6,7,8),true,(25227/250000)⟩,
   ⟨areaIndex (3,6,8),false,(603601/1000000)⟩, ⟨areaIndex (3,5,6),false,(844789/1000000)⟩, ⟨areaIndex (3,7,8),true,(121489/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(29077/250000)⟩, ⟨areaIndex (2,4,5),false,(879773/1000000)⟩, ⟨areaIndex (3,6,8),true,(157933/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[39, 8, 182, 18, 187, 42, 27],⟨areaIndex (5,6,7),true,(2977/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 171, 48, 13, 192, 178, 35],⟨areaIndex (3,8,9),true,(11683/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[9, 1, 32, 37, 43, 216, 215],⟨areaIndex (0,1,7),true,(146217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[10, 2, 33, 38, 10],⟨areaIndex (3,5,7),false,(559669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[11, 31, 15, 178, 156, 202],⟨areaIndex (1,3,8),false,(34951/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 171, 13, 179, 197, 30],⟨areaIndex (2,5,8),true,(4431/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[2, 172, 14, 180, 124, 6],⟨areaIndex (3,4,8),false,(49119/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[13, 12, 15, 37, 198, 190, 43],⟨areaIndex (2,7,9),true,(63647/500000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 174],⟨areaIndex (1,3,5),true,(379413/500000)⟩⟩, .regular ⟨.polynomial 26,[175, 14],⟨areaIndex (3,5,6),true,(350379/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 221, 207],⟨areaIndex (0,1,3),true,(332217/1000000)⟩⟩, .regular ⟨.polynomial 28,[208, 206, 14],⟨areaIndex (1,3,4),true,(75857/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(75857/250000)⟩, ⟨areaIndex (0,1,3),true,(332217/1000000)⟩, ⟨areaIndex (3,5,6),true,(350379/500000)⟩,
   ⟨areaIndex (1,3,5),true,(379413/500000)⟩, ⟨areaIndex (2,7,9),true,(63647/500000)⟩, ⟨areaIndex (3,4,8),false,(49119/200000)⟩,
   ⟨areaIndex (2,5,8),true,(4431/31250)⟩, ⟨areaIndex (1,3,8),false,(34951/50000)⟩, ⟨areaIndex (3,5,7),false,(559669/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(146217/1000000)⟩, ⟨areaIndex (3,8,9),true,(11683/62500)⟩, ⟨areaIndex (5,6,7),true,(2977/15625)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[131, 6, 186],⟨areaIndex (2,3,8),false,(42013/62500)⟩⟩, .regular ⟨.polynomial 29,[17, 195, 22],⟨areaIndex (2,4,8),true,(306831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 6, 179],⟨areaIndex (2,5,9),true,(379591/1000000)⟩⟩, .regular ⟨.polynomial 31,[197, 7, 178],⟨areaIndex (2,8,9),true,(156647/500000)⟩⟩,
   .regular ⟨.polynomial 32,[190, 24, 182],⟨areaIndex (3,5,7),true,(307489/1000000)⟩⟩, .regular ⟨.polynomial 33,[191, 15, 181],⟨areaIndex (3,5,9),true,(5827/15625)⟩⟩,
   .regular ⟨.polynomial 4,[224, 212, 222, 213, 20],⟨areaIndex (1,4,6),true,(73299/500000)⟩⟩, .regular ⟨.polynomial 34,[47, 4, 210, 209, 138],⟨areaIndex (2,4,9),true,(30369/250000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 2, 11, 211, 139],⟨areaIndex (1,3,9),true,(12963/62500)⟩⟩, .regular ⟨.polynomial 36,[219, 4, 218, 11, 173],⟨areaIndex (3,6,7),true,(94697/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[48, 8, 231, 228, 181],⟨areaIndex (1,4,8),true,(209/1600)⟩⟩, .regular ⟨.polynomial 38,[229, 200, 11, 3, 173],⟨areaIndex (2,3,4),true,(121021/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(121021/1000000)⟩, ⟨areaIndex (1,4,8),true,(209/1600)⟩, ⟨areaIndex (3,6,7),true,(94697/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(12963/62500)⟩, ⟨areaIndex (2,4,9),true,(30369/250000)⟩, ⟨areaIndex (1,4,6),true,(73299/500000)⟩,
   ⟨areaIndex (3,5,9),true,(5827/15625)⟩, ⟨areaIndex (3,5,7),true,(307489/1000000)⟩, ⟨areaIndex (2,8,9),true,(156647/500000)⟩,
   ⟨areaIndex (2,5,9),true,(379591/1000000)⟩, ⟨areaIndex (2,4,8),true,(306831/1000000)⟩, ⟨areaIndex (2,3,8),false,(42013/62500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[14, 190, 198, 23, 20],⟨areaIndex (5,6,8),true,(18513/125000)⟩⟩, .regular ⟨.polynomial 50,[1, 239, 215, 14, 143, 187, 144],⟨areaIndex (0,1,4),true,(16753/100000)⟩⟩,
   .regular ⟨.polynomial 40,[192, 42, 208, 17, 20, 223, 21],⟨areaIndex (2,5,7),true,(161757/1000000)⟩⟩, .regular ⟨.polynomial 41,[217, 240, 237, 231, 147, 8, 186],⟨areaIndex (1,5,6),true,(149039/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 231, 13, 225, 219, 29, 147],⟨areaIndex (1,7,9),true,(91623/500000)⟩⟩, .regular ⟨.polynomial 51,[12, 235, 226, 219, 43, 146, 181],⟨areaIndex (2,4,7),true,(1534/15625)⟩⟩,
   .regular ⟨.polynomial 43,[21, 213, 12, 234, 9, 217, 179],⟨areaIndex (2,3,6),true,(65339/500000)⟩⟩, .regular ⟨.polynomial 44,[19, 197, 226, 205, 228, 201, 31],⟨areaIndex (1,5,8),true,(9159/50000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 197, 229, 17, 235, 14, 181],⟨areaIndex (2,3,7),true,(176973/1000000)⟩⟩, .regular ⟨.polynomial 14,[239, 199, 46, 215, 48, 42, 43],⟨areaIndex (1,7,8),true,(20033/125000)⟩⟩,
   .regular ⟨.polynomial 16,[238, 232, 3],⟨areaIndex (1,2,3),true,(158339/500000)⟩⟩, .regular ⟨.polynomial 17,[239, 7, 222],⟨areaIndex (1,2,5),true,(335039/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(335039/1000000)⟩, ⟨areaIndex (1,2,3),true,(158339/500000)⟩, ⟨areaIndex (1,7,8),true,(20033/125000)⟩,
   ⟨areaIndex (2,3,7),true,(176973/1000000)⟩, ⟨areaIndex (1,5,8),true,(9159/50000)⟩, ⟨areaIndex (2,3,6),true,(65339/500000)⟩,
   ⟨areaIndex (2,4,7),true,(1534/15625)⟩, ⟨areaIndex (1,7,9),true,(91623/500000)⟩, ⟨areaIndex (1,5,6),true,(149039/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(161757/1000000)⟩, ⟨areaIndex (0,1,4),true,(16753/100000)⟩, ⟨areaIndex (5,6,8),true,(18513/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[188, 233, 19],⟨areaIndex (1,5,7),false,(294841/500000)⟩⟩, .regular ⟨.polynomial 47,[14, 5, 207],⟨areaIndex (1,4,5),true,(81361/200000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 220, 47],⟨areaIndex (2,4,8),true,(76871/250000)⟩⟩, .regular ⟨.polynomial 49,[17, 47, 44],⟨areaIndex (3,6,8),true,(158547/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(878979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[201, 8, 252, 163, 250, 2, 219],⟨areaIndex (4,7,8),true,(58311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[200, 212, 250, 251, 253, 45, 25],⟨areaIndex (3,7,8),true,(30409/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[199, 180, 24, 247, 195, 162, 223],⟨areaIndex (3,5,6),false,(52789/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,8, true⟩,[199, 231, 16, 248, 39, 31, 218],⟨areaIndex (3,6,8),false,(74867/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[200, 232, 17, 249, 11, 227, 211],⟨areaIndex (6,7,8),true,(50531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,4, false⟩,[198, 29, 47, 243, 252, 163, 236],⟨areaIndex (2,4,7),true,(3077/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[195, 210, 18, 13, 35, 225, 224],⟨areaIndex (3,4,7),true,(58731/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58731/500000)⟩, ⟨areaIndex (2,4,7),true,(3077/31250)⟩, ⟨areaIndex (6,7,8),true,(50531/500000)⟩,
   ⟨areaIndex (3,6,8),false,(74867/125000)⟩, ⟨areaIndex (3,5,6),false,(52789/62500)⟩, ⟨areaIndex (3,7,8),true,(30409/250000)⟩,
   ⟨areaIndex (4,7,8),true,(58311/500000)⟩, ⟨areaIndex (2,4,5),false,(878979/1000000)⟩, ⟨areaIndex (3,6,8),true,(158547/500000)⟩,
   ⟨areaIndex (2,4,8),true,(76871/250000)⟩, ⟨areaIndex (1,4,5),true,(81361/200000)⟩, ⟨areaIndex (1,5,7),false,(294841/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[167, 31, 21, 15, 205, 203],⟨areaIndex (1,2,7),false,(249121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[36, 6, 231, 16, 13, 40, 17],⟨areaIndex (1,5,7),true,(290299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[37, 7, 232, 17, 167, 43],⟨areaIndex (3,4,7),false,(123881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[38, 8, 233, 18, 238, 41, 26],⟨areaIndex (5,6,7),true,(19159/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 222, 46, 13, 243, 229, 34],⟨areaIndex (3,8,9),true,(47731/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[9, 1, 31, 36, 42, 267, 266],⟨areaIndex (0,1,7),true,(73631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[10, 2, 32, 37, 10],⟨areaIndex (3,5,7),false,(558337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[11, 30, 15, 229, 207, 253],⟨areaIndex (1,3,8),false,(2179/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 222, 13, 230, 248, 29],⟨areaIndex (2,5,8),true,(7127/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[2, 223, 14, 231, 175, 6],⟨areaIndex (3,4,8),false,(245331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[13, 12, 15, 36, 249, 241, 42],⟨areaIndex (2,7,9),true,(12783/100000)⟩⟩, .regular ⟨.polynomial 25,[25, 225],⟨areaIndex (1,3,5),true,(380057/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(380057/500000)⟩, ⟨areaIndex (2,7,9),true,(12783/100000)⟩, ⟨areaIndex (3,4,8),false,(245331/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(7127/50000)⟩, ⟨areaIndex (1,3,8),false,(2179/3125)⟩, ⟨areaIndex (3,5,7),false,(558337/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(73631/500000)⟩, ⟨areaIndex (3,8,9),true,(47731/250000)⟩, ⟨areaIndex (5,6,7),true,(19159/100000)⟩,
   ⟨areaIndex (3,4,7),false,(123881/500000)⟩, ⟨areaIndex (1,5,7),true,(290299/1000000)⟩, ⟨areaIndex (1,2,7),false,(249121/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[226, 14],⟨areaIndex (3,5,6),true,(43807/62500)⟩⟩, .regular ⟨.polynomial 27,[7, 272, 258],⟨areaIndex (0,1,3),true,(166631/500000)⟩⟩,
   .regular ⟨.polynomial 28,[259, 257, 14],⟨areaIndex (1,3,4),true,(151731/500000)⟩⟩, .regular ⟨.polynomial 2,[182, 6, 237],⟨areaIndex (2,3,8),false,(33573/50000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 246, 22],⟨areaIndex (2,4,8),true,(154043/500000)⟩⟩, .regular ⟨.polynomial 30,[38, 6, 230],⟨areaIndex (2,5,9),true,(382587/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[248, 7, 229],⟨areaIndex (2,8,9),true,(31383/100000)⟩⟩, .regular ⟨.polynomial 32,[241, 24, 233],⟨areaIndex (3,5,7),true,(76909/250000)⟩⟩,
   .regular ⟨.polynomial 33,[242, 15, 232],⟨areaIndex (3,5,9),true,(94231/250000)⟩⟩, .regular ⟨.polynomial 4,[275, 263, 273, 264, 20],⟨areaIndex (1,4,6),true,(73449/500000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 4, 261, 260, 189],⟨areaIndex (2,4,9),true,(3819/31250)⟩⟩, .regular ⟨.polynomial 35,[36, 2, 11, 262, 190],⟨areaIndex (1,3,9),true,(209541/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(209541/1000000)⟩, ⟨areaIndex (2,4,9),true,(3819/31250)⟩, ⟨areaIndex (1,4,6),true,(73449/500000)⟩,
   ⟨areaIndex (3,5,9),true,(94231/250000)⟩, ⟨areaIndex (3,5,7),true,(76909/250000)⟩, ⟨areaIndex (2,8,9),true,(31383/100000)⟩,
   ⟨areaIndex (2,5,9),true,(382587/1000000)⟩, ⟨areaIndex (2,4,8),true,(154043/500000)⟩, ⟨areaIndex (2,3,8),false,(33573/50000)⟩,
   ⟨areaIndex (1,3,4),true,(151731/500000)⟩, ⟨areaIndex (0,1,3),true,(166631/500000)⟩, ⟨areaIndex (3,5,6),true,(43807/62500)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[270, 4, 269, 11, 224],⟨areaIndex (3,6,7),true,(47363/500000)⟩⟩, .regular ⟨.polynomial 37,[47, 8, 282, 279, 232],⟨areaIndex (1,4,8),true,(65879/500000)⟩⟩,
   .regular ⟨.polynomial 38,[280, 251, 11, 3, 224],⟨areaIndex (2,3,4),true,(121291/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 241, 249, 23, 20],⟨areaIndex (5,6,8),true,(7433/50000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 290, 266, 14, 194, 238, 195],⟨areaIndex (0,1,4),true,(84179/500000)⟩⟩, .regular ⟨.polynomial 40,[243, 42, 259, 17, 20, 274, 21],⟨areaIndex (2,5,7),true,(40657/250000)⟩⟩,
   .regular ⟨.polynomial 41,[268, 291, 288, 282, 198, 8, 237],⟨areaIndex (1,5,6),true,(74567/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 282, 13, 276, 270, 29, 198],⟨areaIndex (1,7,9),true,(184939/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 286, 277, 270, 43, 197, 232],⟨areaIndex (2,4,7),true,(98567/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 264, 12, 285, 9, 268, 230],⟨areaIndex (2,3,6),true,(65701/500000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 248, 277, 256, 279, 252, 31],⟨areaIndex (1,5,8),true,(45931/250000)⟩⟩, .regular ⟨.polynomial 45,[48, 248, 280, 17, 286, 14, 232],⟨areaIndex (2,3,7),true,(178579/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(178579/1000000)⟩, ⟨areaIndex (1,5,8),true,(45931/250000)⟩, ⟨areaIndex (2,3,6),true,(65701/500000)⟩,
   ⟨areaIndex (2,4,7),true,(98567/1000000)⟩, ⟨areaIndex (1,7,9),true,(184939/1000000)⟩, ⟨areaIndex (1,5,6),true,(74567/500000)⟩,
   ⟨areaIndex (2,5,7),true,(40657/250000)⟩, ⟨areaIndex (0,1,4),true,(84179/500000)⟩, ⟨areaIndex (5,6,8),true,(7433/50000)⟩,
   ⟨areaIndex (2,3,4),true,(121291/1000000)⟩, ⟨areaIndex (1,4,8),true,(65879/500000)⟩, ⟨areaIndex (3,6,7),true,(47363/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[290, 250, 46, 266, 48, 42, 43],⟨areaIndex (1,7,8),true,(80461/500000)⟩⟩, .regular ⟨.polynomial 16,[289, 283, 3],⟨areaIndex (1,2,3),true,(158701/500000)⟩⟩,
   .regular ⟨.polynomial 17,[290, 7, 273],⟨areaIndex (1,2,5),true,(167567/500000)⟩⟩, .regular ⟨.polynomial 46,[239, 284, 19],⟨areaIndex (1,5,7),false,(117907/200000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 5, 258],⟨areaIndex (1,4,5),true,(204241/500000)⟩⟩, .regular ⟨.polynomial 52,[8, 271, 47],⟨areaIndex (2,4,8),true,(308189/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 47, 44],⟨areaIndex (3,6,8),true,(19839/62500)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(878709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[252, 8, 303, 214, 301, 2, 270],⟨areaIndex (4,7,8),true,(116699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[251, 263, 301, 302, 304, 45, 25],⟨areaIndex (3,7,8),true,(60829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[250, 231, 24, 298, 246, 213, 274],⟨areaIndex (3,5,6),false,(52787/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,8, true⟩,[250, 282, 16, 299, 39, 31, 269],⟨areaIndex (3,6,8),false,(74699/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,6,8),false,(74699/125000)⟩, ⟨areaIndex (3,5,6),false,(52787/62500)⟩, ⟨areaIndex (3,7,8),true,(60829/500000)⟩,
   ⟨areaIndex (4,7,8),true,(116699/1000000)⟩, ⟨areaIndex (2,4,5),false,(878709/1000000)⟩, ⟨areaIndex (3,6,8),true,(19839/62500)⟩,
   ⟨areaIndex (2,4,8),true,(308189/1000000)⟩, ⟨areaIndex (1,4,5),true,(204241/500000)⟩, ⟨areaIndex (1,5,7),false,(117907/200000)⟩,
   ⟨areaIndex (1,2,5),true,(167567/500000)⟩, ⟨areaIndex (1,2,3),true,(158701/500000)⟩, ⟨areaIndex (1,7,8),true,(80461/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[251, 283, 17, 300, 11, 278, 262],⟨areaIndex (6,7,8),true,(101141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,4, false⟩,[249, 29, 47, 294, 303, 214, 287],⟨areaIndex (2,4,7),true,(98613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[246, 261, 18, 13, 35, 276, 275],⟨areaIndex (3,4,7),true,(58733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[218, 31, 21, 15, 256, 254],⟨areaIndex (1,2,7),false,(498037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[36, 6, 282, 16, 13, 40, 17],⟨areaIndex (1,5,7),true,(290989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[37, 7, 283, 17, 218, 43],⟨areaIndex (3,4,7),false,(247483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[38, 8, 284, 18, 289, 41, 26],⟨areaIndex (5,6,7),true,(192001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 273, 46, 13, 294, 280, 34],⟨areaIndex (3,8,9),true,(9629/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[9, 1, 31, 36, 42, 318, 317],⟨areaIndex (0,1,7),true,(73809/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[10, 2, 32, 37, 10],⟨areaIndex (3,5,7),false,(111573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[11, 30, 15, 280, 258, 304],⟨areaIndex (1,3,8),false,(696617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 273, 13, 281, 299, 29],⟨areaIndex (2,5,8),true,(28561/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28561/200000)⟩, ⟨areaIndex (1,3,8),false,(696617/1000000)⟩, ⟨areaIndex (3,5,7),false,(111573/200000)⟩,
   ⟨areaIndex (0,1,7),true,(73809/500000)⟩, ⟨areaIndex (3,8,9),true,(9629/50000)⟩, ⟨areaIndex (5,6,7),true,(192001/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(247483/1000000)⟩, ⟨areaIndex (1,5,7),true,(290989/1000000)⟩, ⟨areaIndex (1,2,7),false,(498037/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(58733/500000)⟩, ⟨areaIndex (2,4,7),true,(98613/1000000)⟩, ⟨areaIndex (6,7,8),true,(101141/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[2, 274, 14, 282, 226, 6],⟨areaIndex (3,4,8),false,(245233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[13, 12, 15, 36, 300, 292, 42],⟨areaIndex (2,7,9),true,(32001/250000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 276],⟨areaIndex (1,3,5),true,(190193/250000)⟩⟩, .regular ⟨.polynomial 26,[277, 14],⟨areaIndex (3,5,6),true,(700991/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 323, 309],⟨areaIndex (0,1,3),true,(166809/500000)⟩⟩, .regular ⟨.polynomial 28,[310, 308, 14],⟨areaIndex (1,3,4),true,(151733/500000)⟩⟩,
   .regular ⟨.polynomial 2,[233, 6, 288],⟨areaIndex (2,3,8),false,(134239/200000)⟩⟩, .regular ⟨.polynomial 29,[17, 297, 22],⟨areaIndex (2,4,8),true,(38539/125000)⟩⟩,
   .regular ⟨.polynomial 30,[38, 6, 281],⟨areaIndex (2,5,9),true,(23977/62500)⟩⟩, .regular ⟨.polynomial 31,[299, 7, 280],⟨areaIndex (2,8,9),true,(78501/250000)⟩⟩,
   .regular ⟨.polynomial 32,[292, 24, 284],⟨areaIndex (3,5,7),true,(153829/500000)⟩⟩, .regular ⟨.polynomial 33,[293, 15, 283],⟨areaIndex (3,5,9),true,(18929/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(18929/50000)⟩, ⟨areaIndex (3,5,7),true,(153829/500000)⟩, ⟨areaIndex (2,8,9),true,(78501/250000)⟩,
   ⟨areaIndex (2,5,9),true,(23977/62500)⟩, ⟨areaIndex (2,4,8),true,(38539/125000)⟩, ⟨areaIndex (2,3,8),false,(134239/200000)⟩,
   ⟨areaIndex (1,3,4),true,(151733/500000)⟩, ⟨areaIndex (0,1,3),true,(166809/500000)⟩, ⟨areaIndex (3,5,6),true,(700991/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(190193/250000)⟩, ⟨areaIndex (2,7,9),true,(32001/250000)⟩, ⟨areaIndex (3,4,8),false,(245233/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[326, 314, 324, 315, 20],⟨areaIndex (1,4,6),true,(73479/500000)⟩⟩, .regular ⟨.polynomial 34,[46, 4, 312, 311, 240],⟨areaIndex (2,4,9),true,(61231/500000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 2, 11, 313, 241],⟨areaIndex (1,3,9),true,(210489/1000000)⟩⟩, .regular ⟨.polynomial 36,[321, 4, 320, 11, 275],⟨areaIndex (3,6,7),true,(18947/200000)⟩⟩,
   .regular ⟨.polynomial 37,[47, 8, 333, 330, 283],⟨areaIndex (1,4,8),true,(132091/1000000)⟩⟩, .regular ⟨.polynomial 38,[331, 302, 11, 3, 275],⟨areaIndex (2,3,4),true,(15173/125000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 292, 300, 23, 20],⟨areaIndex (5,6,8),true,(37217/250000)⟩⟩, .regular ⟨.polynomial 50,[1, 341, 317, 14, 245, 289, 246],⟨areaIndex (0,1,4),true,(527/3125)⟩⟩,
   .regular ⟨.polynomial 40,[294, 42, 310, 17, 20, 325, 21],⟨areaIndex (2,5,7),true,(163003/1000000)⟩⟩, .regular ⟨.polynomial 41,[319, 342, 339, 333, 249, 8, 288],⟨areaIndex (1,5,6),true,(149153/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 333, 13, 327, 321, 29, 249],⟨areaIndex (1,7,9),true,(92813/500000)⟩⟩, .regular ⟨.polynomial 51,[12, 337, 328, 321, 43, 248, 283],⟨areaIndex (2,4,7),true,(24657/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(24657/250000)⟩, ⟨areaIndex (1,7,9),true,(92813/500000)⟩, ⟨areaIndex (1,5,6),true,(149153/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(163003/1000000)⟩, ⟨areaIndex (0,1,4),true,(527/3125)⟩, ⟨areaIndex (5,6,8),true,(37217/250000)⟩,
   ⟨areaIndex (2,3,4),true,(15173/125000)⟩, ⟨areaIndex (1,4,8),true,(132091/1000000)⟩, ⟨areaIndex (3,6,7),true,(18947/200000)⟩,
   ⟨areaIndex (1,3,9),true,(210489/1000000)⟩, ⟨areaIndex (2,4,9),true,(61231/500000)⟩, ⟨areaIndex (1,4,6),true,(73479/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[21, 315, 12, 336, 9, 319, 281],⟨areaIndex (2,3,6),true,(3293/25000)⟩⟩, .regular ⟨.polynomial 44,[19, 299, 328, 307, 330, 303, 31],⟨areaIndex (1,5,8),true,(183933/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 299, 331, 17, 337, 14, 283],⟨areaIndex (2,3,7),true,(44809/250000)⟩⟩, .regular ⟨.polynomial 14,[341, 301, 46, 317, 48, 42, 43],⟨areaIndex (1,7,8),true,(161191/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[340, 334, 3],⟨areaIndex (1,2,3),true,(7943/25000)⟩⟩, .regular ⟨.polynomial 17,[341, 7, 324],⟨areaIndex (1,2,5),true,(335153/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[290, 335, 19],⟨areaIndex (1,5,7),false,(589513/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 5, 309],⟨areaIndex (1,4,5),true,(6391/15625)⟩⟩,
   .regular ⟨.polynomial 52,[8, 322, 47],⟨areaIndex (2,4,8),true,(308327/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 47, 44],⟨areaIndex (3,6,8),true,(158767/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(109827/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[303, 8, 354, 265, 352, 2, 321],⟨areaIndex (4,7,8),true,(23343/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23343/200000)⟩, ⟨areaIndex (2,4,5),false,(109827/125000)⟩, ⟨areaIndex (3,6,8),true,(158767/500000)⟩,
   ⟨areaIndex (2,4,8),true,(308327/1000000)⟩, ⟨areaIndex (1,4,5),true,(6391/15625)⟩, ⟨areaIndex (1,5,7),false,(589513/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(335153/1000000)⟩, ⟨areaIndex (1,2,3),true,(7943/25000)⟩, ⟨areaIndex (1,7,8),true,(161191/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(44809/250000)⟩, ⟨areaIndex (1,5,8),true,(183933/1000000)⟩, ⟨areaIndex (2,3,6),true,(3293/25000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[302, 314, 352, 353, 355, 45, 25],⟨areaIndex (3,7,8),true,(121661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[301, 282, 24, 349, 297, 264, 325],⟨areaIndex (3,5,6),false,(168917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,8, true⟩,[301, 333, 16, 350, 39, 31, 320],⟨areaIndex (3,6,8),false,(149271/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[302, 334, 17, 351, 11, 329, 313],⟨areaIndex (6,7,8),true,(101173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,4, false⟩,[300, 29, 47, 345, 354, 265, 338],⟨areaIndex (2,4,7),true,(19727/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[297, 312, 18, 13, 35, 327, 326],⟨areaIndex (3,4,7),true,(117467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[269, 31, 21, 15, 307, 305],⟨areaIndex (1,2,7),false,(99597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[36, 6, 333, 16, 13, 40, 17],⟨areaIndex (1,5,7),true,(291269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[37, 7, 334, 17, 269, 43],⟨areaIndex (3,4,7),false,(123687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[38, 8, 335, 18, 340, 41, 26],⟨areaIndex (5,6,7),true,(192161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 324, 46, 13, 345, 331, 34],⟨areaIndex (3,8,9),true,(3019/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[9, 1, 31, 36, 42, 369, 368],⟨areaIndex (0,1,7),true,(29549/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(29549/200000)⟩, ⟨areaIndex (3,8,9),true,(3019/15625)⟩, ⟨areaIndex (5,6,7),true,(192161/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(123687/500000)⟩, ⟨areaIndex (1,5,7),true,(291269/1000000)⟩, ⟨areaIndex (1,2,7),false,(99597/200000)⟩,
   ⟨areaIndex (3,4,7),true,(117467/1000000)⟩, ⟨areaIndex (2,4,7),true,(19727/200000)⟩, ⟨areaIndex (6,7,8),true,(101173/1000000)⟩,
   ⟨areaIndex (3,6,8),false,(149271/250000)⟩, ⟨areaIndex (3,5,6),false,(168917/200000)⟩, ⟨areaIndex (3,7,8),true,(121661/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[10, 2, 32, 37, 10],⟨areaIndex (3,5,7),false,(557689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[11, 30, 15, 331, 309, 355],⟨areaIndex (1,3,8),false,(69637/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 324, 13, 332, 350, 29],⟨areaIndex (2,5,8),true,(142913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[2, 325, 14, 333, 277, 6],⟨areaIndex (3,4,8),false,(61299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[13, 12, 15, 36, 351, 343, 42],⟨areaIndex (2,7,9),true,(25613/200000)⟩⟩, .regular ⟨.polynomial 25,[25, 327],⟨areaIndex (1,3,5),true,(761041/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[328, 14],⟨areaIndex (3,5,6),true,(701023/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 374, 360],⟨areaIndex (0,1,3),true,(66749/200000)⟩⟩,
   .regular ⟨.polynomial 28,[361, 359, 14],⟨areaIndex (1,3,4),true,(303467/1000000)⟩⟩, .regular ⟨.polynomial 2,[284, 6, 339],⟨areaIndex (2,3,8),false,(671087/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 348, 22],⟨areaIndex (2,4,8),true,(6167/20000)⟩⟩, .regular ⟨.polynomial 30,[38, 6, 332],⟨areaIndex (2,5,9),true,(96017/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(96017/250000)⟩, ⟨areaIndex (2,4,8),true,(6167/20000)⟩, ⟨areaIndex (2,3,8),false,(671087/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(303467/1000000)⟩, ⟨areaIndex (0,1,3),true,(66749/200000)⟩, ⟨areaIndex (3,5,6),true,(701023/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(761041/1000000)⟩, ⟨areaIndex (2,7,9),true,(25613/200000)⟩, ⟨areaIndex (3,4,8),false,(61299/250000)⟩,
   ⟨areaIndex (2,5,8),true,(142913/1000000)⟩, ⟨areaIndex (1,3,8),false,(69637/100000)⟩, ⟨areaIndex (3,5,7),false,(557689/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[350, 7, 331],⟨areaIndex (2,8,9),true,(62813/200000)⟩⟩, .regular ⟨.polynomial 32,[343, 24, 335],⟨areaIndex (3,5,7),true,(307661/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[344, 15, 334],⟨areaIndex (3,5,9),true,(23701/62500)⟩⟩, .regular ⟨.polynomial 4,[377, 365, 375, 366, 20],⟨areaIndex (1,4,6),true,(73487/500000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 4, 363, 362, 291],⟨areaIndex (2,4,9),true,(122559/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 2, 11, 364, 292],⟨areaIndex (1,3,9),true,(26359/125000)⟩⟩,
   .regular ⟨.polynomial 36,[372, 4, 371, 11, 326],⟨areaIndex (3,6,7),true,(47369/500000)⟩⟩, .regular ⟨.polynomial 37,[47, 8, 384, 381, 334],⟨areaIndex (1,4,8),true,(132197/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[382, 353, 11, 3, 326],⟨areaIndex (2,3,4),true,(121419/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 343, 351, 23, 20],⟨areaIndex (5,6,8),true,(148947/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 392, 368, 14, 296, 340, 297],⟨areaIndex (0,1,4),true,(8437/50000)⟩⟩, .regular ⟨.polynomial 40,[345, 42, 361, 17, 20, 376, 21],⟨areaIndex (2,5,7),true,(81577/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(81577/500000)⟩, ⟨areaIndex (0,1,4),true,(8437/50000)⟩, ⟨areaIndex (5,6,8),true,(148947/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(121419/1000000)⟩, ⟨areaIndex (1,4,8),true,(132197/1000000)⟩, ⟨areaIndex (3,6,7),true,(47369/500000)⟩,
   ⟨areaIndex (1,3,9),true,(26359/125000)⟩, ⟨areaIndex (2,4,9),true,(122559/1000000)⟩, ⟨areaIndex (1,4,6),true,(73487/500000)⟩,
   ⟨areaIndex (3,5,9),true,(23701/62500)⟩, ⟨areaIndex (3,5,7),true,(307661/1000000)⟩, ⟨areaIndex (2,8,9),true,(62813/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[370, 393, 390, 384, 300, 8, 339],⟨areaIndex (1,5,6),true,(74579/500000)⟩⟩, .regular ⟨.polynomial 51,[11, 387, 378, 371, 42, 298, 333],⟨areaIndex (2,4,7),true,(98637/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 365, 11, 386, 8, 369, 331],⟨areaIndex (2,3,6),true,(65923/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 349, 378, 357, 380, 353, 30],⟨areaIndex (1,5,8),true,(92007/500000)⟩⟩,
   .regular ⟨.polynomial 45,[47, 349, 381, 16, 387, 13, 333],⟨areaIndex (2,3,7),true,(22437/125000)⟩⟩, .regular ⟨.polynomial 14,[391, 351, 45, 367, 47, 41, 42],⟨areaIndex (1,7,8),true,(80637/500000)⟩⟩,
   .regular ⟨.polynomial 16,[390, 384, 3],⟨areaIndex (1,2,3),true,(158923/500000)⟩⟩, .regular ⟨.polynomial 17,[391, 6, 374],⟨areaIndex (1,2,5),true,(167579/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 4, 358],⟨areaIndex (1,4,5),true,(409211/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 371, 45],⟨areaIndex (2,4,8),true,(4818/15625)⟩⟩,
   .regular ⟨.polynomial 49,[15, 45, 42],⟨areaIndex (3,6,8),true,(79393/250000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,4,5),false,(878581/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(878581/1000000)⟩, ⟨areaIndex (3,6,8),true,(79393/250000)⟩, ⟨areaIndex (2,4,8),true,(4818/15625)⟩,
   ⟨areaIndex (1,4,5),true,(409211/1000000)⟩, ⟨areaIndex (1,2,5),true,(167579/500000)⟩, ⟨areaIndex (1,2,3),true,(158923/500000)⟩,
   ⟨areaIndex (1,7,8),true,(80637/500000)⟩, ⟨areaIndex (2,3,7),true,(22437/125000)⟩, ⟨areaIndex (1,5,8),true,(92007/500000)⟩,
   ⟨areaIndex (2,3,6),true,(65923/500000)⟩, ⟨areaIndex (2,4,7),true,(98637/1000000)⟩, ⟨areaIndex (1,5,6),true,(74579/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[352, 7, 403, 314, 401, 2, 370],⟨areaIndex (4,7,8),true,(116717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[349, 330, 21, 397, 345, 312, 373],⟨areaIndex (3,5,6),false,(844583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,8, true⟩,[349, 381, 13, 398, 36, 28, 368],⟨areaIndex (3,6,8),false,(596893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[350, 382, 14, 399, 9, 377, 361],⟨areaIndex (6,7,8),true,(101183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,4, false⟩,[348, 26, 44, 393, 402, 313, 386],⟨areaIndex (2,4,7),true,(49319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[316, 27, 17, 12, 354, 352],⟨areaIndex (1,2,7),false,(31123/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[32, 53, 380, 13, 315, 38],⟨areaIndex (3,4,7),false,(247331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[33, 54, 381, 14, 386, 36, 21],⟨areaIndex (5,6,7),true,(6007/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 370, 41, 10, 391, 377, 29],⟨areaIndex (3,8,9),true,(48363/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[7, 1, 26, 31, 37, 415, 414],⟨areaIndex (0,1,7),true,(9237/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[8, 2, 27, 32, 8],⟨areaIndex (3,5,7),false,(557621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[9, 25, 12, 377, 355, 401],⟨areaIndex (1,3,8),false,(696277/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(696277/1000000)⟩, ⟨areaIndex (3,5,7),false,(557621/1000000)⟩, ⟨areaIndex (0,1,7),true,(9237/62500)⟩,
   ⟨areaIndex (3,8,9),true,(48363/250000)⟩, ⟨areaIndex (5,6,7),true,(6007/31250)⟩, ⟨areaIndex (3,4,7),false,(247331/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(31123/62500)⟩, ⟨areaIndex (2,4,7),true,(49319/500000)⟩, ⟨areaIndex (6,7,8),true,(101183/1000000)⟩,
   ⟨areaIndex (3,6,8),false,(596893/1000000)⟩, ⟨areaIndex (3,5,6),false,(844583/1000000)⟩, ⟨areaIndex (4,7,8),true,(116717/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 370, 59, 378, 396, 24],⟨areaIndex (2,5,8),true,(35739/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[2, 371, 60, 379, 323, 6],⟨areaIndex (3,4,8),false,(245181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[11, 10, 61, 31, 397, 389, 37],⟨areaIndex (2,7,9),true,(128087/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 373],⟨areaIndex (1,3,5),true,(190281/250000)⟩⟩,
   .regular ⟨.polynomial 26,[374, 12],⟨areaIndex (3,5,6),true,(701033/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 420, 406],⟨areaIndex (0,1,3),true,(10431/31250)⟩⟩,
   .regular ⟨.polynomial 2,[329, 5, 384],⟨areaIndex (2,3,8),false,(167761/250000)⟩⟩, .regular ⟨.polynomial 29,[14, 393, 18],⟨areaIndex (2,4,8),true,(61671/200000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 5, 377],⟨areaIndex (2,5,9),true,(384241/1000000)⟩⟩, .regular ⟨.polynomial 31,[395, 6, 376],⟨areaIndex (2,8,9),true,(314087/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[388, 13, 378],⟨areaIndex (3,5,9),true,(94863/250000)⟩⟩, .regular ⟨.polynomial 4,[421, 409, 419, 410, 17],⟨areaIndex (1,4,6),true,(146979/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(146979/1000000)⟩, ⟨areaIndex (3,5,9),true,(94863/250000)⟩, ⟨areaIndex (2,8,9),true,(314087/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(384241/1000000)⟩, ⟨areaIndex (2,4,8),true,(61671/200000)⟩, ⟨areaIndex (2,3,8),false,(167761/250000)⟩,
   ⟨areaIndex (0,1,3),true,(10431/31250)⟩, ⟨areaIndex (3,5,6),true,(701033/1000000)⟩, ⟨areaIndex (1,3,5),true,(190281/250000)⟩,
   ⟨areaIndex (2,7,9),true,(128087/1000000)⟩, ⟨areaIndex (3,4,8),false,(245181/1000000)⟩, ⟨areaIndex (2,5,8),true,(35739/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 34,[39, 3, 407, 406, 335],⟨areaIndex (2,4,9),true,(122597/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 2, 9, 408, 336],⟨areaIndex (1,3,9),true,(26377/125000)⟩⟩,
   .regular ⟨.polynomial 36,[416, 48, 415, 9, 370],⟨areaIndex (3,6,7),true,(94739/1000000)⟩⟩, .regular ⟨.polynomial 37,[40, 7, 428, 425, 378],⟨areaIndex (1,4,8),true,(132233/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[426, 397, 55, 3, 370],⟨areaIndex (2,3,4),true,(121433/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 387, 395, 21, 18],⟨areaIndex (5,6,8),true,(148977/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[388, 35, 404, 14, 17, 419, 18],⟨areaIndex (2,5,7),true,(163209/1000000)⟩⟩, .regular ⟨.polynomial 41,[413, 436, 433, 427, 343, 7, 382],⟨areaIndex (1,5,6),true,(3729/25000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 407, 9, 428, 6, 411, 373],⟨areaIndex (2,3,6),true,(131891/1000000)⟩⟩, .regular ⟨.polynomial 44,[60, 391, 420, 399, 422, 395, 26],⟨areaIndex (1,5,8),true,(92023/500000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 391, 423, 13, 429, 11, 375],⟨areaIndex (2,3,7),true,(89797/500000)⟩⟩, .regular ⟨.polynomial 14,[433, 393, 38, 409, 39, 34, 35],⟨areaIndex (1,7,8),true,(80651/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(80651/500000)⟩, ⟨areaIndex (2,3,7),true,(89797/500000)⟩, ⟨areaIndex (1,5,8),true,(92023/500000)⟩,
   ⟨areaIndex (2,3,6),true,(131891/1000000)⟩, ⟨areaIndex (1,5,6),true,(3729/25000)⟩, ⟨areaIndex (2,5,7),true,(163209/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(148977/1000000)⟩, ⟨areaIndex (2,3,4),true,(121433/1000000)⟩, ⟨areaIndex (1,4,8),true,(132233/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(94739/1000000)⟩, ⟨areaIndex (1,3,9),true,(26377/125000)⟩, ⟨areaIndex (2,4,9),true,(122597/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 16,[432, 426, 3],⟨areaIndex (1,2,3),true,(317891/1000000)⟩⟩, .regular ⟨.polynomial 17,[433, 5, 416],⟨areaIndex (1,2,5),true,(8379/25000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 4, 400],⟨areaIndex (1,4,5),true,(409279/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 86, 35],⟨areaIndex (3,6,8),true,(317583/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (2,4,5),false,(878567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[393, 6, 444, 355, 442, 21, 411],⟨areaIndex (4,7,8),true,(58359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,5, true⟩,[390, 371, 18, 438, 448, 354, 444],⟨areaIndex (0,5,6),true,(150529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, true⟩,[391, 38, 430, 438, 386, 2],⟨areaIndex (4,5,7),false,(56421/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,8, true⟩,[391, 423, 12, 440, 32, 25, 410],⟨areaIndex (3,6,8),false,(596821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,5, true⟩,[392, 424, 13, 441, 388, 4],⟨areaIndex (4,5,6),false,(77533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[393, 425, 14, 442, 10, 420, 404],⟨areaIndex (6,7,8),true,(50593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[28, 94, 421, 12, 356, 33],⟨areaIndex (3,4,7),false,(49463/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(49463/200000)⟩, ⟨areaIndex (6,7,8),true,(50593/500000)⟩, ⟨areaIndex (4,5,6),false,(77533/100000)⟩,
   ⟨areaIndex (3,6,8),false,(596821/1000000)⟩, ⟨areaIndex (4,5,7),false,(56421/100000)⟩, ⟨areaIndex (0,5,6),true,(150529/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(58359/500000)⟩, ⟨areaIndex (2,4,5),false,(878567/1000000)⟩, ⟨areaIndex (3,6,8),true,(317583/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(409279/1000000)⟩, ⟨areaIndex (1,2,5),true,(8379/25000)⟩, ⟨areaIndex (1,2,3),true,(317891/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[29, 95, 422, 13, 427, 31, 18],⟨areaIndex (5,6,7),true,(24031/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 411, 36, 29, 432, 418, 26],⟨areaIndex (3,8,9),true,(193537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[48, 1, 23, 72, 32, 456, 455],⟨areaIndex (0,1,7),true,(14781/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[49, 2, 24, 73, 49],⟨areaIndex (3,5,7),false,(139399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[50, 22, 12, 418, 396, 442],⟨areaIndex (1,3,8),false,(348121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 411, 100, 419, 437, 22],⟨areaIndex (2,5,8),true,(142971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[2, 412, 101, 420, 364, 6],⟨areaIndex (3,4,8),false,(30647/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[3, 413, 102, 421, 38, 6],⟨areaIndex (5,6,8),true,(37247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[11, 9, 103, 29, 439, 431, 34],⟨areaIndex (2,7,9),true,(25619/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[13, 415, 15, 419, 455, 19, 452],⟨areaIndex (1,2,8),true,(359023/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 416],⟨areaIndex (1,3,5),true,(11893/15625)⟩⟩, .regular ⟨.polynomial 26,[417, 12],⟨areaIndex (3,5,6),true,(175259/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(175259/250000)⟩, ⟨areaIndex (1,3,5),true,(11893/15625)⟩, ⟨areaIndex (1,2,8),true,(359023/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25619/200000)⟩, ⟨areaIndex (5,6,8),true,(37247/250000)⟩, ⟨areaIndex (3,4,8),false,(30647/125000)⟩,
   ⟨areaIndex (2,5,8),true,(142971/1000000)⟩, ⟨areaIndex (1,3,8),false,(348121/500000)⟩, ⟨areaIndex (3,5,7),false,(139399/250000)⟩,
   ⟨areaIndex (0,1,7),true,(14781/100000)⟩, ⟨areaIndex (3,8,9),true,(193537/1000000)⟩, ⟨areaIndex (5,6,7),true,(24031/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 27,[9, 463, 449],⟨areaIndex (0,1,3),true,(33381/100000)⟩⟩, .regular ⟨.polynomial 2,[372, 7, 427],⟨areaIndex (2,3,8),false,(671029/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[57, 436, 20],⟨areaIndex (2,4,8),true,(77089/250000)⟩⟩, .regular ⟨.polynomial 30,[32, 6, 420],⟨areaIndex (2,5,9),true,(24019/62500)⟩⟩,
   .regular ⟨.polynomial 31,[438, 7, 419],⟨areaIndex (2,8,9),true,(62819/200000)⟩⟩, .regular ⟨.polynomial 33,[431, 15, 421],⟨areaIndex (3,5,9),true,(379537/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[428, 24, 424],⟨areaIndex (4,5,7),true,(151359/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 3, 450, 449, 378],⟨areaIndex (2,4,9),true,(30653/250000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 2, 9, 451, 379],⟨areaIndex (1,3,9),true,(211067/1000000)⟩⟩, .regular ⟨.polynomial 36,[459, 91, 458, 9, 413],⟨areaIndex (3,6,7),true,(4737/50000)⟩⟩,
   .regular ⟨.polynomial 38,[468, 439, 97, 2, 412],⟨areaIndex (2,3,4),true,(60719/500000)⟩⟩, .regular ⟨.polynomial 40,[429, 34, 445, 12, 17, 460, 18],⟨areaIndex (2,5,7),true,(163229/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(163229/1000000)⟩, ⟨areaIndex (2,3,4),true,(60719/500000)⟩, ⟨areaIndex (3,6,7),true,(4737/50000)⟩,
   ⟨areaIndex (1,3,9),true,(211067/1000000)⟩, ⟨areaIndex (2,4,9),true,(30653/250000)⟩, ⟨areaIndex (4,5,7),true,(151359/500000)⟩,
   ⟨areaIndex (3,5,9),true,(379537/1000000)⟩, ⟨areaIndex (2,8,9),true,(62819/200000)⟩, ⟨areaIndex (2,5,9),true,(24019/62500)⟩,
   ⟨areaIndex (2,4,8),true,(77089/250000)⟩, ⟨areaIndex (2,3,8),false,(671029/1000000)⟩, ⟨areaIndex (0,1,3),true,(33381/100000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[13, 447, 6, 468, 3, 451, 413],⟨areaIndex (2,3,6),true,(131907/1000000)⟩⟩, .regular ⟨.polynomial 54,[477, 17, 443, 30, 474, 13, 27],⟨areaIndex (0,3,8),true,(132041/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 431, 463, 10, 469, 8, 415],⟨areaIndex (2,3,7),true,(179629/1000000)⟩⟩, .regular ⟨.polynomial 14,[473, 433, 36, 449, 37, 33, 34],⟨areaIndex (1,7,8),true,(5041/31250)⟩⟩,
   .regular ⟨.polynomial 55,[2, 476, 442],⟨areaIndex (0,3,5),true,(318041/1000000)⟩⟩, .regular ⟨.polynomial 16,[473, 467, 4],⟨areaIndex (1,2,3),true,(317907/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 125, 31],⟨areaIndex (3,6,8),true,(317587/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(439281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,8, true⟩,[427, 459, 48, 476, 27, 18, 446],⟨areaIndex (3,6,8),false,(298397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[428, 460, 49, 477, 5, 455, 439],⟨areaIndex (6,7,8),true,(25297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[393, 104, 10, 7, 431, 429],⟨areaIndex (1,2,7),false,(248981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[21, 130, 457, 8, 392, 28],⟨areaIndex (3,4,7),false,(247309/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(247309/1000000)⟩, ⟨areaIndex (1,2,7),false,(248981/500000)⟩, ⟨areaIndex (6,7,8),true,(25297/250000)⟩,
   ⟨areaIndex (3,6,8),false,(298397/500000)⟩, ⟨areaIndex (2,4,5),false,(439281/500000)⟩, ⟨areaIndex (3,6,8),true,(317587/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(317907/1000000)⟩, ⟨areaIndex (0,3,5),true,(318041/1000000)⟩, ⟨areaIndex (1,7,8),true,(5041/31250)⟩,
   ⟨areaIndex (2,3,7),true,(179629/1000000)⟩, ⟨areaIndex (0,3,8),true,(132041/1000000)⟩, ⟨areaIndex (2,3,6),true,(131907/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[22, 131, 458, 9, 463, 24, 28],⟨areaIndex (5,6,7),true,(192257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 447, 31, 22, 468, 454, 19],⟨areaIndex (3,8,9),true,(6049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,0,1, false⟩,[84, 1, 16, 108, 25, 492, 491],⟨areaIndex (0,1,7),true,(18477/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[85, 2, 17, 109, 85],⟨areaIndex (3,5,7),false,(278793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, true⟩,[86, 32, 9, 454, 432, 478],⟨areaIndex (1,3,8),false,(696229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 447, 136, 455, 473, 17],⟨areaIndex (2,5,8),true,(142977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,2,9, false⟩,[9, 8, 137, 20, 473, 465, 25],⟨areaIndex (2,7,9),true,(64049/500000)⟩⟩, .regular ⟨.polynomial 25,[15, 449],⟨areaIndex (1,3,5),true,(380581/500000)⟩⟩,
   .regular ⟨.polynomial 26,[450, 10],⟨areaIndex (3,5,6),true,(350519/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 496, 482],⟨areaIndex (0,1,3),true,(41727/125000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 480, 470],⟨areaIndex (1,2,6),false,(155981/500000)⟩⟩, .regular ⟨.polynomial 2,[406, 5, 461],⟨areaIndex (2,3,8),false,(671023/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(671023/1000000)⟩, ⟨areaIndex (1,2,6),false,(155981/500000)⟩, ⟨areaIndex (0,1,3),true,(41727/125000)⟩,
   ⟨areaIndex (3,5,6),true,(350519/500000)⟩, ⟨areaIndex (1,3,5),true,(380581/500000)⟩, ⟨areaIndex (2,7,9),true,(64049/500000)⟩,
   ⟨areaIndex (2,5,8),true,(142977/1000000)⟩, ⟨areaIndex (1,3,8),false,(696229/1000000)⟩, ⟨areaIndex (3,5,7),false,(278793/500000)⟩,
   ⟨areaIndex (0,1,7),true,(18477/125000)⟩, ⟨areaIndex (3,8,9),true,(6049/31250)⟩, ⟨areaIndex (5,6,7),true,(192257/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 30,[24, 5, 453],⟨areaIndex (2,5,9),true,(384327/1000000)⟩⟩, .regular ⟨.polynomial 31,[471, 6, 452],⟨areaIndex (2,8,9),true,(157049/500000)⟩⟩,
   .regular ⟨.polynomial 33,[464, 12, 454],⟨areaIndex (3,5,9),true,(23723/62500)⟩⟩, .regular ⟨.polynomial 40,[457, 21, 473, 7, 9, 488, 10],⟨areaIndex (2,5,7),true,(40809/250000)⟩⟩,
   .regular ⟨.polynomial 44,[127, 458, 487, 466, 489, 462, 16],⟨areaIndex (1,5,8),true,(92031/500000)⟩⟩, .regular ⟨.polynomial 45,[23, 458, 490, 4, 496, 2, 442],⟨areaIndex (2,3,7),true,(89821/500000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 17, 25, 488, 508, 32, 446],⟨areaIndex (0,6,7),true,(20717/200000)⟩⟩, .regular ⟨.polynomial 58,[417, 506, 1],⟨areaIndex (0,2,3),true,(9431/20000)⟩⟩,
   .regular ⟨.polynomial 59,[507, 1, 34],⟨areaIndex (0,3,6),true,(11653/40000)⟩⟩, .regular ⟨.polynomial 60,[5, 14, 462],⟨areaIndex (2,5,9),true,(192167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 153, 480, 4, 68, 14, 5],⟨areaIndex (1,5,7),true,(291439/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(291439/1000000)⟩, ⟨areaIndex (2,5,9),true,(192167/500000)⟩, ⟨areaIndex (0,3,6),true,(11653/40000)⟩,
   ⟨areaIndex (0,2,3),true,(9431/20000)⟩, ⟨areaIndex (0,6,7),true,(20717/200000)⟩, ⟨areaIndex (2,3,7),true,(89821/500000)⟩,
   ⟨areaIndex (1,5,8),true,(92031/500000)⟩, ⟨areaIndex (2,5,7),true,(40809/250000)⟩, ⟨areaIndex (3,5,9),true,(23723/62500)⟩,
   ⟨areaIndex (2,8,9),true,(157049/500000)⟩, ⟨areaIndex (2,5,9),true,(384327/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(41727/125000)⟩, ⟨areaIndex (0,1,4),false,(15039/31250)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(9431/20000)⟩, ⟨areaIndex (0,3,6),true,(11653/40000)⟩, ⟨areaIndex (0,5,6),true,(150529/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,6),false,(155981/500000)⟩,
   ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(359023/1000000)⟩, ⟨areaIndex (1,3,5),true,(380581/500000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(291439/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(92031/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,7),true,(89821/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(40809/250000)⟩, ⟨areaIndex (2,5,9),true,(192167/500000)⟩,
   ⟨areaIndex (2,8,9),true,(157049/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(350519/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(151359/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlmStage0
