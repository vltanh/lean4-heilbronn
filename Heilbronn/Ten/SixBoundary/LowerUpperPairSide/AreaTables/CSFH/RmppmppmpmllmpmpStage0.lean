module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((619403/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((619403/1000000),(881577/1000000)), ((178867/250000),(1)), ((2529/20000),(299641/500000)), ((71937/500000),(341761/500000)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((1914/15625),(679461/2000000)), ((634133/1000000),(223627/250000)), ((193059/250000),(1)), ((119863/1000000),(512337/1000000))]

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
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,9) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(202079763/250000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(942395521/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(797949158677/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(598018766157/2000000000000)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(289492250103/500000000000)⟩, ⟨areaIndex (0,2,8),false,(1447260664173/2000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(116820352777/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(806975927791/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(210507749897/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(41817395501/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202079763/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (942395521/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (797949158677/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (598018766157/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (289492250103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1447260664173/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844492432641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (116820352777/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (806975927791/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (210507749897/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (41817395501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 2 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 0 3 4 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 3 6 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 4 6 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 7 0 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 8 9 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,6)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,6,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,6,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,6,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,6,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (4,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-21609/15625),[(0,3,4)]), ((21609/15625),[(1,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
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
      have he2 := box_seed hbox hs (2,3,4) true true
          [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((43/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (43/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(0,6,7)]), ((1),[(2,6,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,2,8) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,7) 6

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,7,8) 6

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,5) 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 3 2 4 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 4 3 6 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 1 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 7 0 3 4 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,2,3,4)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (4,5,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 7 0 2 3 4

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 7 2 3 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,5,7) 6

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hbox hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 34, 24],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 26, 21],⟨areaIndex (3,8,9),false,(7779/12500)⟩⟩,
   .regular ⟨.polynomial 2,[75, 51, 69, 65, 16],⟨areaIndex (0,1,9),true,(12643/125000)⟩⟩, .regular ⟨.polynomial 3,[69, 61, 68, 63, 16],⟨areaIndex (0,2,6),true,(1791/10000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 62, 64, 63, 17],⟨areaIndex (0,5,6),true,(156289/1000000)⟩⟩, .regular ⟨.polynomial 5,[66, 54, 16, 12, 11],⟨areaIndex (0,3,8),true,(279813/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 37, 70, 42, 5],⟨areaIndex (0,2,7),true,(130091/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 40, 45, 44, 9],⟨areaIndex (2,4,9),true,(51773/500000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 28, 62, 33, 8],⟨areaIndex (0,5,8),true,(79847/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 29, 42, 34, 9],⟨areaIndex (2,5,8),true,(111947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 32, 61, 35, 17],⟨areaIndex (3,7,8),true,(34761/200000)⟩⟩, .regular ⟨.polynomial 11,[5, 31, 60, 36, 18],⟨areaIndex (3,8,9),true,(151441/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(151441/500000)⟩, ⟨areaIndex (3,7,8),true,(34761/200000)⟩, ⟨areaIndex (2,5,8),true,(111947/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(79847/500000)⟩, ⟨areaIndex (2,4,9),true,(51773/500000)⟩, ⟨areaIndex (0,2,7),true,(130091/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(279813/1000000)⟩, ⟨areaIndex (0,5,6),true,(156289/1000000)⟩, ⟨areaIndex (0,2,6),true,(1791/10000)⟩,
   ⟨areaIndex (0,1,9),true,(12643/125000)⟩, ⟨areaIndex (3,8,9),false,(7779/12500)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[19, 10, 6, 32, 61],⟨areaIndex (3,5,8),false,(23063/100000)⟩⟩, .regular ⟨.polynomial 12,[69, 35, 64, 37, 20],⟨areaIndex (4,7,8),true,(57851/500000)⟩⟩,
   .regular ⟨.polynomial 13,[70, 34, 63, 38, 21],⟨areaIndex (4,8,9),true,(122389/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 44, 64, 61, 18],⟨areaIndex (0,2,9),true,(116249/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 35, 66, 1, 21],⟨areaIndex (4,7,9),true,(1761/15625)⟩⟩, .regular ⟨.polynomial 16,[39, 1, 48, 71, 7, 67, 22],⟨areaIndex (2,5,7),true,(55357/500000)⟩⟩,
   .regular ⟨.polynomial 17,[80, 61, 44, 86, 73, 63, 29],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 18,[81, 54, 77, 60, 79, 56, 34],⟨areaIndex (3,4,6),true,(39961/200000)⟩⟩,
   .regular ⟨.polynomial 19,[80, 10, 72, 61, 14, 55, 35],⟨areaIndex (3,6,8),true,(65069/500000)⟩⟩, .regular ⟨.polynomial 20,[79, 3, 74, 58, 78, 56, 36],⟨areaIndex (4,6,7),true,(129893/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 52, 42, 15, 76, 53, 27],⟨areaIndex (2,5,7),true,(29527/250000)⟩⟩, .regular ⟨.polynomial 22,[95, 42, 68, 72, 91, 11, 26],⟨areaIndex (0,3,7),true,(8509/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(8509/62500)⟩, ⟨areaIndex (2,5,7),true,(29527/250000)⟩, ⟨areaIndex (4,6,7),true,(129893/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(65069/500000)⟩, ⟨areaIndex (3,4,6),true,(39961/200000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55357/500000)⟩, ⟨areaIndex (4,7,9),true,(1761/15625)⟩, ⟨areaIndex (0,2,9),true,(116249/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(122389/500000)⟩, ⟨areaIndex (4,7,8),true,(57851/500000)⟩, ⟨areaIndex (3,5,8),false,(23063/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[84, 82, 4],⟨areaIndex (0,3,4),true,(77161/200000)⟩⟩, .regular ⟨.polynomial 24,[37, 16, 50],⟨areaIndex (0,3,8),false,(627443/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 78, 5],⟨areaIndex (0,3,8),true,(158069/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 76, 15],⟨areaIndex (0,3,9),true,(369439/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[84, 19, 52],⟨areaIndex (0,4,5),true,(172847/500000)⟩⟩, .regular ⟨.polynomial 28,[87, 82, 7],⟨areaIndex (0,4,7),true,(315893/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[77, 11, 66],⟨areaIndex (1,2,4),true,(311947/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 67, 8],⟨areaIndex (4,5,7),false,(670469/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[68, 64, 10],⟨areaIndex (2,4,6),true,(315893/1000000)⟩⟩, .regular ⟨.polynomial 32,[69, 64, 19],⟨areaIndex (2,4,8),true,(150851/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 64, 55],⟨areaIndex (2,5,9),true,(76027/250000)⟩⟩, .regular ⟨.polynomial 34,[60, 14, 58],⟨areaIndex (3,5,6),true,(158069/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(158069/500000)⟩, ⟨areaIndex (2,5,9),true,(76027/250000)⟩, ⟨areaIndex (2,4,8),true,(150851/500000)⟩,
   ⟨areaIndex (2,4,6),true,(315893/1000000)⟩, ⟨areaIndex (4,5,7),false,(670469/1000000)⟩, ⟨areaIndex (1,2,4),true,(311947/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(315893/1000000)⟩, ⟨areaIndex (0,4,5),true,(172847/500000)⟩, ⟨areaIndex (0,3,9),true,(369439/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(158069/500000)⟩, ⟨areaIndex (0,3,8),false,(627443/1000000)⟩, ⟨areaIndex (0,3,4),true,(77161/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[61, 24, 56],⟨areaIndex (3,5,9),true,(244441/500000)⟩⟩, .regular ⟨.polynomial 36,[61, 23, 59],⟨areaIndex (4,5,7),true,(150851/500000)⟩⟩,
   .regular ⟨.polynomial 37,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 38,[76],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[57, 80, 16, 33, 96, 6, 67],⟨areaIndex (4,7,8),true,(25329/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,9, true⟩,[56, 76, 36, 37, 13, 79, 4],⟨areaIndex (3,6,9),true,(217513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[57, 77, 37, 38, 93, 73, 64],⟨areaIndex (6,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[58, 78, 38, 39, 92, 72, 63],⟨areaIndex (6,8,9),true,(81/400)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[57, 24, 102, 104, 105, 15],⟨areaIndex (0,5,6),true,(167001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[58, 25, 103, 105, 118, 93, 14],⟨areaIndex (1,2,6),true,(31609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,4, true⟩,[59, 26, 104, 106, 62, 88],⟨areaIndex (2,4,6),false,(579347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[60, 27, 105, 107, 59, 75],⟨areaIndex (3,5,6),false,(582453/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(582453/1000000)⟩, ⟨areaIndex (2,4,6),false,(579347/1000000)⟩, ⟨areaIndex (1,2,6),true,(31609/200000)⟩,
   ⟨areaIndex (0,5,6),true,(167001/1000000)⟩, ⟨areaIndex (6,8,9),true,(81/400)⟩, ⟨areaIndex (6,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(217513/1000000)⟩, ⟨areaIndex (4,7,8),true,(25329/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,7),true,(150851/500000)⟩, ⟨areaIndex (3,5,9),true,(244441/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[60, 73, 39, 21, 59, 54],⟨areaIndex (0,8,9),false,(770263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[58, 32, 99, 19, 122, 18, 95],⟨areaIndex (1,2,7),true,(23227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 69, 100, 101, 25, 77, 76],⟨areaIndex (3,4,7),true,(4011/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[55, 91, 96, 1, 120, 47, 111],⟨areaIndex (0,6,7),true,(104537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[13, 77, 42, 91, 36, 63, 58],⟨areaIndex (0,8,9),false,(383247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 78, 43, 92, 14],⟨areaIndex (2,3,8),false,(702053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[15, 79, 44, 93, 96, 55],⟨areaIndex (2,4,8),false,(667759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[1, 44, 86, 95, 90, 19, 78],⟨areaIndex (5,6,7),true,(61279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[57, 18, 33, 92, 94, 82, 19],⟨areaIndex (3,7,9),true,(67381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[10, 35, 89, 93, 130, 128, 126],⟨areaIndex (0,1,7),true,(52461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[3, 17, 89, 94, 19, 86, 45],⟨areaIndex (3,5,7),false,(673529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[11, 82, 38, 84, 131, 129, 128],⟨areaIndex (0,1,8),true,(52747/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(52747/500000)⟩, ⟨areaIndex (3,5,7),false,(673529/1000000)⟩, ⟨areaIndex (0,1,7),true,(52461/500000)⟩,
   ⟨areaIndex (3,7,9),true,(67381/500000)⟩, ⟨areaIndex (5,6,7),true,(61279/500000)⟩, ⟨areaIndex (2,4,8),false,(667759/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(702053/1000000)⟩, ⟨areaIndex (0,8,9),false,(383247/500000)⟩, ⟨areaIndex (0,6,7),true,(104537/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4011/31250)⟩, ⟨areaIndex (1,2,7),true,(23227/200000)⟩, ⟨areaIndex (0,8,9),false,(770263/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 82, 49, 85, 72, 36],⟨areaIndex (0,3,8),false,(618283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[61, 81, 49, 86, 22, 99],⟨areaIndex (2,3,8),false,(687593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[62, 82, 50, 87, 104, 63, 54],⟨areaIndex (2,4,8),false,(326591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[63, 83, 51, 88, 104, 28],⟨areaIndex (2,5,8),true,(22967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[32, 86, 23, 88, 31, 99, 96],⟨areaIndex (2,6,8),true,(123917/1000000)⟩⟩, .support 39 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (21609/15625)⟩ [40, 83] ⟨areaIndex (1,3,4),true,(222859/1000000)⟩,
   .regular ⟨.polynomial 40,[14, 98],⟨areaIndex (0,2,4),true,(704387/1000000)⟩⟩, .regular ⟨.polynomial 41,[63, 119, 2],⟨areaIndex (0,2,8),true,(396017/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[126, 16, 46],⟨areaIndex (0,4,7),true,(32743/100000)⟩⟩, .regular ⟨.polynomial 43,[17, 121, 26],⟨areaIndex (0,7,8),true,(31283/100000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 114, 105],⟨areaIndex (1,2,5),true,(68809/200000)⟩⟩, .regular ⟨.polynomial 45,[107, 102, 30],⟨areaIndex (2,4,8),true,(62529/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(62529/200000)⟩, ⟨areaIndex (1,2,5),true,(68809/200000)⟩, ⟨areaIndex (0,7,8),true,(31283/100000)⟩,
   ⟨areaIndex (0,4,7),true,(32743/100000)⟩, ⟨areaIndex (0,2,8),true,(396017/1000000)⟩, ⟨areaIndex (0,2,4),true,(704387/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(222859/1000000)⟩, ⟨areaIndex (2,6,8),true,(123917/1000000)⟩, ⟨areaIndex (2,5,8),true,(22967/200000)⟩,
   ⟨areaIndex (2,4,8),false,(326591/500000)⟩, ⟨areaIndex (2,3,8),false,(687593/1000000)⟩, ⟨areaIndex (0,3,8),false,(618283/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[145, 121, 12, 56, 86],⟨areaIndex (0,1,9),true,(106139/1000000)⟩⟩, .regular ⟨.polynomial 3,[139, 131, 6, 133, 86],⟨areaIndex (0,2,6),true,(5649/31250)⟩⟩,
   .regular ⟨.polynomial 46,[49, 123, 46, 130, 83],⟨areaIndex (0,3,8),true,(343249/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 106, 7, 111, 12],⟨areaIndex (0,2,7),true,(6267/40000)⟩⟩,
   .regular ⟨.polynomial 7,[118, 41, 114, 113, 37],⟨areaIndex (2,4,9),true,(22173/200000)⟩⟩, .regular ⟨.polynomial 47,[10, 103, 52, 0, 86],⟨areaIndex (2,3,4),true,(61513/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 100, 8, 103, 85],⟨areaIndex (3,7,8),true,(102029/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 99, 128, 104, 86],⟨areaIndex (3,8,9),true,(80653/250000)⟩⟩,
   .regular ⟨.polynomial 11,[87, 78, 5, 100, 129],⟨areaIndex (3,5,8),false,(222129/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 110, 130, 127, 84],⟨areaIndex (0,2,9),true,(23599/200000)⟩⟩,
   .regular ⟨.polynomial 48,[118, 7, 113, 57, 10, 58, 99],⟨areaIndex (4,7,8),true,(13069/100000)⟩⟩, .regular ⟨.polynomial 49,[39, 58, 3, 141, 41, 139, 92],⟨areaIndex (3,6,8),true,(145837/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(145837/1000000)⟩, ⟨areaIndex (4,7,8),true,(13069/100000)⟩, ⟨areaIndex (0,2,9),true,(23599/200000)⟩,
   ⟨areaIndex (3,5,8),false,(222129/1000000)⟩, ⟨areaIndex (3,8,9),true,(80653/250000)⟩, ⟨areaIndex (3,7,8),true,(102029/500000)⟩,
   ⟨areaIndex (2,3,4),true,(61513/500000)⟩, ⟨areaIndex (2,4,9),true,(22173/200000)⟩, ⟨areaIndex (0,2,7),true,(6267/40000)⟩,
   ⟨areaIndex (0,3,8),true,(343249/1000000)⟩, ⟨areaIndex (0,2,6),true,(5649/31250)⟩, ⟨areaIndex (0,1,9),true,(106139/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[59, 119, 142, 125, 144, 121, 99],⟨areaIndex (3,4,6),true,(212607/1000000)⟩⟩, .regular ⟨.polynomial 20,[143, 62, 33, 122, 16, 120, 100],⟨areaIndex (4,6,7),true,(146903/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 63, 35, 15, 131, 123, 47],⟨areaIndex (1,4,7),true,(74433/500000)⟩⟩, .regular ⟨.polynomial 51,[62, 117, 113, 11, 59, 123, 96],⟨areaIndex (2,3,7),true,(48179/500000)⟩⟩,
   .regular ⟨.polynomial 21,[79, 118, 108, 12, 142, 119, 35],⟨areaIndex (2,5,7),true,(122589/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 110, 117, 119, 126, 32, 50],⟨areaIndex (4,7,9),true,(7829/62500)⟩⟩,
   .regular ⟨.polynomial 22,[162, 109, 135, 139, 32, 10, 93],⟨areaIndex (0,3,7),true,(4477/31250)⟩⟩, .regular ⟨.polynomial 53,[107, 66, 51],⟨areaIndex (0,2,3),false,(200443/250000)⟩⟩,
   .regular ⟨.polynomial 23,[152, 150, 7],⟨areaIndex (0,3,4),true,(398607/1000000)⟩⟩, .regular ⟨.polynomial 26,[32, 142, 13],⟨areaIndex (0,3,9),true,(398329/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[152, 42, 8],⟨areaIndex (0,4,7),true,(8611/25000)⟩⟩, .regular ⟨.polynomial 29,[45, 8, 131],⟨areaIndex (1,2,4),true,(358001/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(358001/1000000)⟩, ⟨areaIndex (0,4,7),true,(8611/25000)⟩, ⟨areaIndex (0,3,9),true,(398329/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(398607/1000000)⟩, ⟨areaIndex (0,2,3),false,(200443/250000)⟩, ⟨areaIndex (0,3,7),true,(4477/31250)⟩,
   ⟨areaIndex (4,7,9),true,(7829/62500)⟩, ⟨areaIndex (2,5,7),true,(122589/1000000)⟩, ⟨areaIndex (2,3,7),true,(48179/500000)⟩,
   ⟨areaIndex (1,4,7),true,(74433/500000)⟩, ⟨areaIndex (4,6,7),true,(146903/1000000)⟩, ⟨areaIndex (3,4,6),true,(212607/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[132, 128, 10],⟨areaIndex (2,4,6),true,(332903/1000000)⟩⟩, .regular ⟨.polynomial 32,[133, 128, 14],⟨areaIndex (2,4,8),true,(31669/100000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 128, 119],⟨areaIndex (2,5,9),true,(308589/1000000)⟩⟩, .regular ⟨.polynomial 34,[124, 15, 122],⟨areaIndex (3,5,6),true,(331837/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[125, 20, 120],⟨areaIndex (3,5,9),true,(127153/250000)⟩⟩, .regular ⟨.polynomial 36,[125, 18, 123],⟨areaIndex (4,5,7),true,(31669/100000)⟩⟩,
   .regular ⟨.polynomial 38,[24],⟨areaIndex (2,4,5),false,(438487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,8, false⟩,[119, 139, 8, 27, 159, 5],⟨areaIndex (4,7,8),true,(16693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[119, 139, 59, 30, 34, 135, 126],⟨areaIndex (6,7,8),true,(29837/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[120, 140, 60, 31, 154, 134, 125],⟨areaIndex (6,8,9),true,(51267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[118, 131, 97, 31, 14, 121],⟨areaIndex (0,2,8),false,(353483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[116, 17, 157, 12, 180, 11, 153],⟨areaIndex (1,2,7),true,(121001/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121001/1000000)⟩, ⟨areaIndex (0,2,8),false,(353483/500000)⟩, ⟨areaIndex (6,8,9),true,(51267/250000)⟩,
   ⟨areaIndex (6,7,8),true,(29837/250000)⟩, ⟨areaIndex (4,7,8),true,(16693/125000)⟩, ⟨areaIndex (2,4,5),false,(438487/500000)⟩,
   ⟨areaIndex (4,5,7),true,(31669/100000)⟩, ⟨areaIndex (3,5,9),true,(127153/250000)⟩, ⟨areaIndex (3,5,6),true,(331837/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(308589/1000000)⟩, ⟨areaIndex (2,4,8),true,(31669/100000)⟩, ⟨areaIndex (2,4,6),true,(332903/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[116, 52, 56, 63, 14, 7, 51],⟨areaIndex (3,6,9),true,(237611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[56, 128, 159, 39, 16, 136, 135],⟨areaIndex (3,4,7),true,(130079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[114, 22, 155, 2, 179, 36, 170],⟨areaIndex (0,6,7),true,(104761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[72, 136, 47, 150, 29, 122, 117],⟨areaIndex (0,8,9),false,(766019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[50, 33, 143, 24, 147, 12, 135],⟨areaIndex (5,6,7),true,(125303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[10, 11, 24, 149, 128, 123],⟨areaIndex (0,5,7),false,(693627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 12, 25, 150, 152, 140, 13],⟨areaIndex (3,7,9),true,(68537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 13, 26, 151, 12],⟨areaIndex (4,5,7),false,(132277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[53, 12, 147, 152, 189, 187, 56],⟨areaIndex (0,1,7),true,(105353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[54, 13, 148, 153, 78, 145, 36],⟨areaIndex (3,5,7),false,(667109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 140, 39, 143, 190, 188, 1],⟨areaIndex (0,1,8),true,(10563/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 141, 40, 144, 131, 28],⟨areaIndex (0,3,8),false,(61477/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(61477/100000)⟩, ⟨areaIndex (0,1,8),true,(10563/100000)⟩, ⟨areaIndex (3,5,7),false,(667109/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(105353/1000000)⟩, ⟨areaIndex (4,5,7),false,(132277/200000)⟩, ⟨areaIndex (3,7,9),true,(68537/500000)⟩,
   ⟨areaIndex (0,5,7),false,(693627/1000000)⟩, ⟨areaIndex (5,6,7),true,(125303/1000000)⟩, ⟨areaIndex (0,8,9),false,(766019/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(104761/1000000)⟩, ⟨areaIndex (3,4,7),true,(130079/1000000)⟩, ⟨areaIndex (3,6,9),true,(237611/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[120, 140, 40, 145, 42, 17, 43],⟨areaIndex (2,4,8),false,(648267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[121, 141, 41, 146, 162, 22],⟨areaIndex (2,5,8),true,(115351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[6, 144, 18, 146, 25, 157, 154],⟨areaIndex (2,6,8),true,(126733/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 155],⟨areaIndex (0,2,4),true,(704611/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[50, 176, 1],⟨areaIndex (0,2,8),true,(400501/1000000)⟩⟩, .regular ⟨.polynomial 42,[183, 14, 39],⟨areaIndex (0,4,7),true,(43083/125000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 178, 21],⟨areaIndex (0,7,8),true,(317109/1000000)⟩⟩, .regular ⟨.polynomial 45,[163, 158, 23],⟨areaIndex (2,4,8),true,(39943/125000)⟩⟩,
   .regular ⟨.polynomial 54,[152, 24, 150],⟨areaIndex (4,5,7),true,(39943/125000)⟩⟩, .regular ⟨.polynomial 2,[202, 178, 10, 47, 22],⟨areaIndex (0,1,9),true,(27231/250000)⟩⟩,
   .regular ⟨.polynomial 3,[196, 188, 6, 190, 143],⟨areaIndex (0,2,6),true,(45201/250000)⟩⟩, .regular ⟨.polynomial 46,[38, 180, 37, 187, 140],⟨areaIndex (0,3,8),true,(89099/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(89099/250000)⟩, ⟨areaIndex (0,2,6),true,(45201/250000)⟩, ⟨areaIndex (0,1,9),true,(27231/250000)⟩,
   ⟨areaIndex (4,5,7),true,(39943/125000)⟩, ⟨areaIndex (2,4,8),true,(39943/125000)⟩, ⟨areaIndex (0,7,8),true,(317109/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(43083/125000)⟩, ⟨areaIndex (0,2,8),true,(400501/1000000)⟩, ⟨areaIndex (0,2,4),true,(704611/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(126733/1000000)⟩, ⟨areaIndex (2,5,8),true,(115351/1000000)⟩, ⟨areaIndex (2,4,8),false,(648267/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[8, 163, 7, 168, 11],⟨areaIndex (0,2,7),true,(79269/500000)⟩⟩, .regular ⟨.polynomial 7,[55, 34, 171, 170, 94],⟨areaIndex (2,4,9),true,(113017/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 160, 41, 0, 143],⟨areaIndex (2,3,4),true,(125637/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 157, 8, 160, 142],⟨areaIndex (3,7,8),true,(104739/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 156, 185, 161, 143],⟨areaIndex (3,8,9),true,(326701/1000000)⟩⟩, .regular ⟨.polynomial 11,[144, 135, 5, 157, 186],⟨areaIndex (3,5,8),false,(220367/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 167, 187, 184, 141],⟨areaIndex (0,2,9),true,(118969/1000000)⟩⟩, .regular ⟨.polynomial 48,[175, 7, 170, 46, 11, 48, 47],⟨areaIndex (4,7,8),true,(4521/31250)⟩⟩,
   .regular ⟨.polynomial 49,[34, 47, 3, 198, 31, 196, 149],⟨areaIndex (3,6,8),true,(152501/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 24, 48, 33, 17, 186, 49],⟨areaIndex (1,4,7),true,(31679/200000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 177, 200, 183, 202, 179, 157],⟨areaIndex (3,4,6),true,(214141/1000000)⟩⟩, .regular ⟨.polynomial 20,[201, 54, 32, 180, 17, 178, 158],⟨areaIndex (4,6,7),true,(74853/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(74853/500000)⟩, ⟨areaIndex (3,4,6),true,(214141/1000000)⟩, ⟨areaIndex (1,4,7),true,(31679/200000)⟩,
   ⟨areaIndex (3,6,8),true,(152501/1000000)⟩, ⟨areaIndex (4,7,8),true,(4521/31250)⟩, ⟨areaIndex (0,2,9),true,(118969/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(220367/1000000)⟩, ⟨areaIndex (3,8,9),true,(326701/1000000)⟩, ⟨areaIndex (3,7,8),true,(104739/500000)⟩,
   ⟨areaIndex (2,3,4),true,(125637/1000000)⟩, ⟨areaIndex (2,4,9),true,(113017/1000000)⟩, ⟨areaIndex (0,2,7),true,(79269/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[51, 174, 170, 11, 50, 180, 153],⟨areaIndex (2,3,7),true,(631/6250)⟩⟩, .regular ⟨.polynomial 21,[136, 175, 165, 12, 199, 176, 33],⟨areaIndex (2,5,7),true,(122891/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[45, 182, 47, 36, 184, 17, 107],⟨areaIndex (4,7,9),true,(32293/250000)⟩⟩, .regular ⟨.polynomial 22,[219, 166, 192, 196, 30, 10, 150],⟨areaIndex (0,3,7),true,(71989/500000)⟩⟩,
   .regular ⟨.polynomial 53,[164, 55, 108],⟨areaIndex (0,2,3),false,(78897/100000)⟩⟩, .regular ⟨.polynomial 23,[209, 207, 6],⟨areaIndex (0,3,4),true,(400141/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 199, 13],⟨areaIndex (0,3,9),true,(405931/1000000)⟩⟩, .regular ⟨.polynomial 28,[209, 40, 7],⟨areaIndex (0,4,7),true,(347467/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[44, 10, 188],⟨areaIndex (1,2,4),true,(93099/250000)⟩⟩, .regular ⟨.polynomial 31,[189, 185, 9],⟨areaIndex (2,4,6),true,(167853/500000)⟩⟩,
   .regular ⟨.polynomial 32,[190, 185, 14],⟨areaIndex (2,4,8),true,(20667/62500)⟩⟩, .regular ⟨.polynomial 33,[9, 185, 176],⟨areaIndex (2,5,9),true,(308891/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(308891/1000000)⟩, ⟨areaIndex (2,4,8),true,(20667/62500)⟩, ⟨areaIndex (2,4,6),true,(167853/500000)⟩,
   ⟨areaIndex (1,2,4),true,(93099/250000)⟩, ⟨areaIndex (0,4,7),true,(347467/1000000)⟩, ⟨areaIndex (0,3,9),true,(405931/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(400141/1000000)⟩, ⟨areaIndex (0,2,3),false,(78897/100000)⟩, ⟨areaIndex (0,3,7),true,(71989/500000)⟩,
   ⟨areaIndex (4,7,9),true,(32293/250000)⟩, ⟨areaIndex (2,5,7),true,(122891/1000000)⟩, ⟨areaIndex (2,3,7),true,(631/6250)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[181, 15, 179],⟨areaIndex (3,5,6),true,(338501/1000000)⟩⟩, .regular ⟨.polynomial 35,[182, 20, 177],⟨areaIndex (3,5,9),true,(512701/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[182, 18, 180],⟨areaIndex (4,5,7),true,(20667/62500)⟩⟩, .regular ⟨.polynomial 38,[24],⟨areaIndex (2,4,5),false,(874363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[175, 195, 115, 29, 33, 191, 182],⟨areaIndex (6,7,8),true,(119861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[173, 186, 152, 29, 12, 176],⟨areaIndex (0,2,8),false,(140063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[171, 15, 212, 10, 235, 9, 208],⟨areaIndex (1,2,7),true,(61261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[49, 50, 52, 118, 12, 5, 48],⟨areaIndex (3,6,9),true,(1939/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[52, 183, 214, 37, 14, 191, 190],⟨areaIndex (3,4,7),true,(130289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[169, 20, 210, 2, 234, 34, 225],⟨areaIndex (0,6,7),true,(52383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[127, 191, 44, 205, 27, 177, 172],⟨areaIndex (0,8,9),false,(382933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[105, 31, 198, 22, 202, 10, 190],⟨areaIndex (5,6,7),true,(25241/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(25241/200000)⟩, ⟨areaIndex (0,8,9),false,(382933/500000)⟩, ⟨areaIndex (0,6,7),true,(52383/500000)⟩,
   ⟨areaIndex (3,4,7),true,(130289/1000000)⟩, ⟨areaIndex (3,6,9),true,(1939/8000)⟩, ⟨areaIndex (1,2,7),true,(61261/500000)⟩,
   ⟨areaIndex (0,2,8),false,(140063/200000)⟩, ⟨areaIndex (6,7,8),true,(119861/1000000)⟩, ⟨areaIndex (2,4,5),false,(874363/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(20667/62500)⟩, ⟨areaIndex (3,5,9),true,(512701/1000000)⟩, ⟨areaIndex (3,5,6),true,(338501/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[8, 9, 22, 204, 183, 178],⟨areaIndex (0,5,7),false,(693381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 10, 23, 205, 207, 195, 11],⟨areaIndex (3,7,9),true,(3441/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 24, 206, 10],⟨areaIndex (4,5,7),false,(82309/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[50, 31, 202, 207, 244, 242, 52],⟨areaIndex (0,1,7),true,(52733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[51, 32, 203, 208, 133, 200, 34],⟨areaIndex (3,5,7),false,(665037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 195, 37, 198, 245, 243, 1],⟨areaIndex (0,1,8),true,(52843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 196, 38, 199, 186, 26],⟨areaIndex (0,3,8),false,(613843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[175, 195, 38, 200, 40, 15, 41],⟨areaIndex (2,4,8),false,(161427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[176, 196, 39, 201, 217, 20],⟨areaIndex (2,5,8),true,(57693/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[6, 199, 37, 201, 23, 212, 209],⟨areaIndex (2,6,8),true,(63639/500000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 210],⟨areaIndex (0,2,4),true,(88077/125000)⟩⟩, .regular ⟨.polynomial 41,[48, 231, 1],⟨areaIndex (0,2,8),true,(200541/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(200541/500000)⟩, ⟨areaIndex (0,2,4),true,(88077/125000)⟩, ⟨areaIndex (2,6,8),true,(63639/500000)⟩,
   ⟨areaIndex (2,5,8),true,(57693/500000)⟩, ⟨areaIndex (2,4,8),false,(161427/250000)⟩, ⟨areaIndex (0,3,8),false,(613843/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(52843/500000)⟩, ⟨areaIndex (3,5,7),false,(665037/1000000)⟩, ⟨areaIndex (0,1,7),true,(52733/500000)⟩,
   ⟨areaIndex (4,5,7),false,(82309/125000)⟩, ⟨areaIndex (3,7,9),true,(3441/25000)⟩, ⟨areaIndex (0,5,7),false,(693381/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[238, 14, 36],⟨areaIndex (0,4,7),true,(21717/62500)⟩⟩, .regular ⟨.polynomial 43,[15, 233, 20],⟨areaIndex (0,7,8),true,(317627/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[255, 231, 8, 43, 20],⟨areaIndex (0,1,9),true,(22023/200000)⟩⟩, .regular ⟨.polynomial 3,[249, 241, 4, 243, 196],⟨areaIndex (0,2,6),true,(36161/200000)⟩⟩,
   .regular ⟨.polynomial 46,[34, 233, 33, 240, 193],⟨areaIndex (0,3,8),true,(358409/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 216, 5, 221, 9],⟨areaIndex (0,2,7),true,(159251/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 30, 224, 223, 147],⟨areaIndex (2,4,9),true,(113947/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 213, 37, 0, 196],⟨areaIndex (2,3,4),true,(126257/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 210, 6, 213, 195],⟨areaIndex (3,7,8),true,(42053/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 209, 238, 214, 196],⟨areaIndex (3,8,9),true,(327327/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[197, 188, 5, 210, 239],⟨areaIndex (3,5,8),false,(110049/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 220, 240, 237, 194],⟨areaIndex (0,2,9),true,(59693/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(59693/500000)⟩, ⟨areaIndex (3,5,8),false,(110049/500000)⟩, ⟨areaIndex (3,8,9),true,(327327/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(42053/200000)⟩, ⟨areaIndex (2,3,4),true,(126257/1000000)⟩, ⟨areaIndex (2,4,9),true,(113947/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(159251/1000000)⟩, ⟨areaIndex (0,3,8),true,(358409/1000000)⟩, ⟨areaIndex (0,2,6),true,(36161/200000)⟩,
   ⟨areaIndex (0,1,9),true,(22023/200000)⟩, ⟨areaIndex (0,7,8),true,(317627/1000000)⟩, ⟨areaIndex (0,4,7),true,(21717/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[228, 7, 223, 42, 37, 44, 43],⟨areaIndex (4,7,8),true,(74879/500000)⟩⟩, .regular ⟨.polynomial 49,[87, 43, 3, 251, 29, 249, 202],⟨areaIndex (3,6,8),true,(38357/250000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 22, 44, 31, 15, 239, 45],⟨areaIndex (1,4,7),true,(162073/1000000)⟩⟩, .regular ⟨.polynomial 18,[45, 230, 253, 236, 255, 232, 210],⟨areaIndex (3,4,6),true,(8573/40000)⟩⟩,
   .regular ⟨.polynomial 20,[254, 50, 30, 233, 15, 231, 211],⟨areaIndex (4,6,7),true,(150083/1000000)⟩⟩, .regular ⟨.polynomial 51,[47, 227, 223, 11, 46, 233, 206],⟨areaIndex (2,3,7),true,(102001/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[189, 228, 218, 12, 252, 229, 31],⟨areaIndex (2,5,7),true,(123003/1000000)⟩⟩, .regular ⟨.polynomial 56,[41, 235, 43, 34, 237, 40, 160],⟨areaIndex (4,7,9),true,(130847/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[272, 219, 245, 249, 28, 10, 203],⟨areaIndex (0,3,7),true,(144107/1000000)⟩⟩, .regular ⟨.polynomial 53,[217, 51, 161],⟨areaIndex (0,2,3),false,(196859/250000)⟩⟩,
   .regular ⟨.polynomial 23,[262, 260, 6],⟨areaIndex (0,3,4),true,(16013/40000)⟩⟩, .regular ⟨.polynomial 26,[28, 252, 13],⟨areaIndex (0,3,9),true,(101871/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(101871/250000)⟩, ⟨areaIndex (0,3,4),true,(16013/40000)⟩, ⟨areaIndex (0,2,3),false,(196859/250000)⟩,
   ⟨areaIndex (0,3,7),true,(144107/1000000)⟩, ⟨areaIndex (4,7,9),true,(130847/1000000)⟩, ⟨areaIndex (2,5,7),true,(123003/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(102001/1000000)⟩, ⟨areaIndex (4,6,7),true,(150083/1000000)⟩, ⟨areaIndex (3,4,6),true,(8573/40000)⟩,
   ⟨areaIndex (1,4,7),true,(162073/1000000)⟩, ⟨areaIndex (3,6,8),true,(38357/250000)⟩, ⟨areaIndex (4,7,8),true,(74879/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[262, 38, 7],⟨areaIndex (0,4,7),true,(347849/1000000)⟩⟩, .regular ⟨.polynomial 29,[42, 10, 241],⟨areaIndex (1,2,4),true,(75519/200000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 237, 17],⟨areaIndex (2,3,8),true,(202633/500000)⟩⟩, .regular ⟨.polynomial 31,[243, 239, 10],⟨areaIndex (2,4,6),true,(336083/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[244, 239, 15],⟨areaIndex (2,4,8),true,(167879/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 239, 230],⟨areaIndex (2,5,9),true,(309003/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[235, 16, 233],⟨areaIndex (3,5,6),true,(84857/250000)⟩⟩, .regular ⟨.polynomial 35,[236, 21, 231],⟨areaIndex (3,5,9),true,(513327/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[236, 19, 234],⟨areaIndex (4,5,7),true,(167879/500000)⟩⟩, .regular ⟨.polynomial 38,[25],⟨areaIndex (2,4,5),false,(873743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[229, 249, 169, 30, 32, 245, 236],⟨areaIndex (6,7,8),true,(119923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[227, 240, 206, 30, 13, 230],⟨areaIndex (0,2,8),false,(349769/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(349769/500000)⟩, ⟨areaIndex (6,7,8),true,(119923/1000000)⟩, ⟨areaIndex (2,4,5),false,(873743/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(167879/500000)⟩, ⟨areaIndex (3,5,9),true,(513327/1000000)⟩, ⟨areaIndex (3,5,6),true,(84857/250000)⟩,
   ⟨areaIndex (2,5,9),true,(309003/1000000)⟩, ⟨areaIndex (2,4,8),true,(167879/500000)⟩, ⟨areaIndex (2,4,6),true,(336083/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(202633/500000)⟩, ⟨areaIndex (1,2,4),true,(75519/200000)⟩, ⟨areaIndex (0,4,7),true,(347849/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[225, 16, 266, 11, 289, 10, 262],⟨areaIndex (1,2,7),true,(123071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[48, 49, 51, 172, 13, 5, 47],⟨areaIndex (3,6,9),true,(243519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[51, 237, 268, 36, 15, 245, 244],⟨areaIndex (3,4,7),true,(65159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[180, 244, 42, 12, 27, 230, 225],⟨areaIndex (0,8,9),false,(765819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[158, 31, 251, 22, 255, 9, 243],⟨areaIndex (5,6,7),true,(12633/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[7, 8, 22, 257, 236, 231],⟨areaIndex (0,5,7),false,(346661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 9, 23, 258, 260, 248, 10],⟨areaIndex (3,7,9),true,(137739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 10, 24, 259, 9],⟨areaIndex (4,5,7),false,(32887/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[48, 31, 255, 260, 297, 295, 50],⟨areaIndex (0,1,7),true,(26381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[49, 32, 256, 261, 186, 253, 34],⟨areaIndex (3,5,7),false,(664039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 248, 37, 251, 298, 296, 1],⟨areaIndex (0,1,8),true,(105713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 249, 38, 252, 239, 26],⟨areaIndex (0,3,8),false,(24537/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(24537/40000)⟩, ⟨areaIndex (0,1,8),true,(105713/1000000)⟩, ⟨areaIndex (3,5,7),false,(664039/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(26381/250000)⟩, ⟨areaIndex (4,5,7),false,(32887/50000)⟩, ⟨areaIndex (3,7,9),true,(137739/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(346661/500000)⟩, ⟨areaIndex (5,6,7),true,(12633/100000)⟩, ⟨areaIndex (0,8,9),false,(765819/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65159/500000)⟩, ⟨areaIndex (3,6,9),true,(243519/1000000)⟩, ⟨areaIndex (1,2,7),true,(123071/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[228, 248, 38, 253, 40, 14, 41],⟨areaIndex (2,4,8),false,(645053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[5, 251, 36, 253, 266, 30],⟨areaIndex (2,5,8),true,(57759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[6, 252, 37, 254, 22, 265, 262],⟨areaIndex (2,6,8),true,(12737/100000)⟩⟩, .regular ⟨.polynomial 41,[47, 283, 0],⟨areaIndex (0,2,8),true,(16047/40000)⟩⟩,
   .regular ⟨.polynomial 43,[66, 284, 17],⟨areaIndex (0,7,8),true,(317689/1000000)⟩⟩, .regular ⟨.polynomial 2,[306, 282, 6, 41, 17],⟨areaIndex (0,1,9),true,(22061/200000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 283, 30, 290, 243],⟨areaIndex (0,3,8),true,(179359/500000)⟩⟩, .regular ⟨.polynomial 6,[56, 266, 3, 271, 6],⟨areaIndex (0,2,7),true,(79713/500000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 26, 274, 273, 197],⟨areaIndex (2,4,9),true,(114173/1000000)⟩⟩, .regular ⟨.polynomial 47,[58, 263, 34, 0, 246],⟨areaIndex (2,3,4),true,(7899/62500)⟩⟩,
   .regular ⟨.polynomial 10,[3, 260, 5, 263, 245],⟨areaIndex (3,7,8),true,(10519/50000)⟩⟩, .regular ⟨.polynomial 11,[4, 259, 288, 264, 246],⟨areaIndex (3,8,9),true,(327423/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(327423/1000000)⟩, ⟨areaIndex (3,7,8),true,(10519/50000)⟩, ⟨areaIndex (2,3,4),true,(7899/62500)⟩,
   ⟨areaIndex (2,4,9),true,(114173/1000000)⟩, ⟨areaIndex (0,2,7),true,(79713/500000)⟩, ⟨areaIndex (0,3,8),true,(179359/500000)⟩,
   ⟨areaIndex (0,1,9),true,(22061/200000)⟩, ⟨areaIndex (0,7,8),true,(317689/1000000)⟩, ⟨areaIndex (0,2,8),true,(16047/40000)⟩,
   ⟨areaIndex (2,6,8),true,(12737/100000)⟩, ⟨areaIndex (2,5,8),true,(57759/500000)⟩, ⟨areaIndex (2,4,8),false,(645053/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 11,[247, 238, 5, 260, 289],⟨areaIndex (3,5,8),false,(27507/125000)⟩⟩, .regular ⟨.polynomial 14,[7, 270, 290, 287, 244],⟨areaIndex (0,2,9),true,(29863/250000)⟩⟩,
   .regular ⟨.polynomial 48,[278, 7, 273, 39, 33, 41, 40],⟨areaIndex (4,7,8),true,(151093/1000000)⟩⟩, .regular ⟨.polynomial 49,[137, 40, 3, 301, 25, 299, 252],⟨areaIndex (3,6,8),true,(76801/500000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 19, 41, 27, 65, 289, 42],⟨areaIndex (1,4,7),true,(162723/1000000)⟩⟩, .regular ⟨.polynomial 18,[42, 280, 303, 286, 305, 282, 260],⟨areaIndex (3,4,6),true,(214347/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[304, 47, 80, 283, 41, 281, 261],⟨areaIndex (4,6,7),true,(75071/500000)⟩⟩, .regular ⟨.polynomial 51,[44, 277, 273, 11, 43, 283, 256],⟨areaIndex (2,3,7),true,(102203/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[239, 278, 268, 12, 302, 279, 28],⟨areaIndex (2,5,7),true,(123031/1000000)⟩⟩, .regular ⟨.polynomial 56,[37, 285, 39, 30, 287, 36, 210],⟨areaIndex (4,7,9),true,(131459/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[322, 269, 295, 299, 25, 10, 253],⟨areaIndex (0,3,7),true,(144143/1000000)⟩⟩, .regular ⟨.polynomial 53,[267, 48, 211],⟨areaIndex (0,2,3),false,(196813/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(196813/250000)⟩, ⟨areaIndex (0,3,7),true,(144143/1000000)⟩, ⟨areaIndex (4,7,9),true,(131459/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(123031/1000000)⟩, ⟨areaIndex (2,3,7),true,(102203/1000000)⟩, ⟨areaIndex (4,6,7),true,(75071/500000)⟩,
   ⟨areaIndex (3,4,6),true,(214347/1000000)⟩, ⟨areaIndex (1,4,7),true,(162723/1000000)⟩, ⟨areaIndex (3,6,8),true,(76801/500000)⟩,
   ⟨areaIndex (4,7,8),true,(151093/1000000)⟩, ⟨areaIndex (0,2,9),true,(29863/250000)⟩, ⟨areaIndex (3,5,8),false,(27507/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[312, 310, 6],⟨areaIndex (0,3,4),true,(400347/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 302, 13],⟨areaIndex (0,3,9),true,(203999/500000)⟩⟩,
   .regular ⟨.polynomial 28,[312, 88, 7],⟨areaIndex (0,4,7),true,(86977/250000)⟩⟩, .regular ⟨.polynomial 29,[38, 10, 291],⟨areaIndex (1,2,4),true,(189397/500000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 287, 17],⟨areaIndex (2,3,8),true,(405583/1000000)⟩⟩, .regular ⟨.polynomial 31,[293, 289, 10],⟨areaIndex (2,4,6),true,(168071/500000)⟩⟩,
   .regular ⟨.polynomial 32,[294, 289, 15],⟨areaIndex (2,4,8),true,(337093/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 289, 280],⟨areaIndex (2,5,9),true,(309031/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[285, 16, 283],⟨areaIndex (3,5,6),true,(169801/500000)⟩⟩, .regular ⟨.polynomial 35,[286, 21, 281],⟨areaIndex (3,5,9),true,(513423/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[286, 19, 284],⟨areaIndex (4,5,7),true,(337093/1000000)⟩⟩, .regular ⟨.polynomial 38,[25],⟨areaIndex (2,4,5),false,(54601/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(54601/62500)⟩, ⟨areaIndex (4,5,7),true,(337093/1000000)⟩, ⟨areaIndex (3,5,9),true,(513423/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(169801/500000)⟩, ⟨areaIndex (2,5,9),true,(309031/1000000)⟩, ⟨areaIndex (2,4,8),true,(337093/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(168071/500000)⟩, ⟨areaIndex (2,3,8),true,(405583/1000000)⟩, ⟨areaIndex (1,2,4),true,(189397/500000)⟩,
   ⟨areaIndex (0,4,7),true,(86977/250000)⟩, ⟨areaIndex (0,3,9),true,(203999/500000)⟩, ⟨areaIndex (0,3,4),true,(400347/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[279, 299, 219, 80, 31, 295, 286],⟨areaIndex (6,7,8),true,(119931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[277, 290, 256, 30, 13, 280],⟨areaIndex (0,2,8),false,(174861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[275, 16, 316, 11, 339, 10, 312],⟨areaIndex (1,2,7),true,(61599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[45, 46, 101, 222, 13, 5, 44],⟨areaIndex (3,6,9),true,(243751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[48, 287, 318, 35, 15, 295, 294],⟨areaIndex (3,4,7),true,(130323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[230, 294, 39, 12, 27, 280, 275],⟨areaIndex (0,8,9),false,(765799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[208, 31, 301, 22, 305, 9, 293],⟨areaIndex (5,6,7),true,(63177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[7, 8, 22, 307, 286, 281],⟨areaIndex (0,5,7),false,(69331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 9, 23, 308, 310, 298, 10],⟨areaIndex (3,7,9),true,(27551/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 10, 24, 309, 9],⟨areaIndex (4,5,7),false,(131517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[45, 31, 305, 310, 347, 345, 47],⟨areaIndex (0,1,7),true,(5277/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[46, 32, 306, 311, 236, 303, 34],⟨areaIndex (3,5,7),false,(663787/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(663787/1000000)⟩, ⟨areaIndex (0,1,7),true,(5277/50000)⟩, ⟨areaIndex (4,5,7),false,(131517/200000)⟩,
   ⟨areaIndex (3,7,9),true,(27551/200000)⟩, ⟨areaIndex (0,5,7),false,(69331/100000)⟩, ⟨areaIndex (5,6,7),true,(63177/500000)⟩,
   ⟨areaIndex (0,8,9),false,(765799/1000000)⟩, ⟨areaIndex (3,4,7),true,(130323/1000000)⟩, ⟨areaIndex (3,6,9),true,(243751/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(61599/500000)⟩, ⟨areaIndex (0,2,8),false,(174861/250000)⟩, ⟨areaIndex (6,7,8),true,(119931/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 298, 37, 301, 348, 346, 1],⟨areaIndex (0,1,8),true,(2643/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 299, 38, 302, 289, 26],⟨areaIndex (0,3,8),false,(613319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[278, 298, 38, 303, 40, 14, 41],⟨areaIndex (2,4,8),false,(322457/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[5, 301, 36, 303, 316, 30],⟨areaIndex (2,5,8),true,(115549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[6, 302, 37, 304, 22, 315, 312],⟨areaIndex (2,6,8),true,(63693/500000)⟩⟩, .regular ⟨.polynomial 41,[97, 333, 0],⟨areaIndex (0,2,8),true,(401191/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[116, 334, 17],⟨areaIndex (0,7,8),true,(317697/1000000)⟩⟩, .regular ⟨.polynomial 2,[356, 332, 6, 41, 17],⟨areaIndex (0,1,9),true,(110331/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 333, 30, 340, 293],⟨areaIndex (0,3,8),true,(35879/100000)⟩⟩, .regular ⟨.polynomial 6,[106, 316, 3, 321, 6],⟨areaIndex (0,2,7),true,(159463/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 26, 324, 323, 247],⟨areaIndex (2,4,9),true,(114221/1000000)⟩⟩, .regular ⟨.polynomial 47,[108, 313, 34, 0, 296],⟨areaIndex (2,3,4),true,(126409/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(126409/1000000)⟩, ⟨areaIndex (2,4,9),true,(114221/1000000)⟩, ⟨areaIndex (0,2,7),true,(159463/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(35879/100000)⟩, ⟨areaIndex (0,1,9),true,(110331/1000000)⟩, ⟨areaIndex (0,7,8),true,(317697/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(401191/1000000)⟩, ⟨areaIndex (2,6,8),true,(63693/500000)⟩, ⟨areaIndex (2,5,8),true,(115549/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(322457/500000)⟩, ⟨areaIndex (0,3,8),false,(613319/1000000)⟩, ⟨areaIndex (0,1,8),true,(2643/25000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[3, 310, 5, 313, 295],⟨areaIndex (3,7,8),true,(42081/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 309, 338, 314, 296],⟨areaIndex (3,8,9),true,(163723/500000)⟩⟩,
   .regular ⟨.polynomial 11,[297, 288, 5, 310, 339],⟨areaIndex (3,5,8),false,(220047/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 320, 340, 337, 294],⟨areaIndex (0,2,9),true,(119461/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[328, 7, 323, 39, 33, 41, 40],⟨areaIndex (4,7,8),true,(151399/1000000)⟩⟩, .regular ⟨.polynomial 49,[187, 40, 3, 351, 25, 349, 302],⟨areaIndex (3,6,8),true,(76817/500000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 19, 41, 27, 115, 339, 42],⟨areaIndex (1,4,7),true,(32567/200000)⟩⟩, .regular ⟨.polynomial 18,[42, 330, 353, 336, 355, 332, 310],⟨areaIndex (3,4,6),true,(4287/20000)⟩⟩,
   .regular ⟨.polynomial 20,[354, 47, 130, 333, 41, 331, 311],⟨areaIndex (4,6,7),true,(18769/125000)⟩⟩, .regular ⟨.polynomial 51,[44, 327, 323, 11, 43, 333, 306],⟨areaIndex (2,3,7),true,(102263/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[289, 328, 318, 12, 352, 329, 28],⟨areaIndex (2,5,7),true,(123039/1000000)⟩⟩, .regular ⟨.polynomial 56,[37, 335, 39, 30, 337, 36, 260],⟨areaIndex (4,7,9),true,(131611/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(131611/1000000)⟩, ⟨areaIndex (2,5,7),true,(123039/1000000)⟩, ⟨areaIndex (2,3,7),true,(102263/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(18769/125000)⟩, ⟨areaIndex (3,4,6),true,(4287/20000)⟩, ⟨areaIndex (1,4,7),true,(32567/200000)⟩,
   ⟨areaIndex (3,6,8),true,(76817/500000)⟩, ⟨areaIndex (4,7,8),true,(151399/1000000)⟩, ⟨areaIndex (0,2,9),true,(119461/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(220047/1000000)⟩, ⟨areaIndex (3,8,9),true,(163723/500000)⟩, ⟨areaIndex (3,7,8),true,(42081/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[372, 319, 345, 349, 25, 10, 303],⟨areaIndex (0,3,7),true,(144153/1000000)⟩⟩, .regular ⟨.polynomial 53,[317, 48, 261],⟨areaIndex (0,2,3),false,(78723/100000)⟩⟩,
   .regular ⟨.polynomial 23,[362, 360, 6],⟨areaIndex (0,3,4),true,(8007/20000)⟩⟩, .regular ⟨.polynomial 26,[25, 352, 13],⟨areaIndex (0,3,9),true,(408127/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[362, 138, 7],⟨areaIndex (0,4,7),true,(173959/500000)⟩⟩, .regular ⟨.polynomial 29,[38, 10, 341],⟨areaIndex (1,2,4),true,(379033/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 337, 17],⟨areaIndex (2,3,8),true,(101417/250000)⟩⟩, .regular ⟨.polynomial 31,[343, 339, 10],⟨areaIndex (2,4,6),true,(42019/125000)⟩⟩,
   .regular ⟨.polynomial 32,[344, 339, 15],⟨areaIndex (2,4,8),true,(337399/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 339, 330],⟨areaIndex (2,5,9),true,(309039/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[335, 16, 333],⟨areaIndex (3,5,6),true,(169817/500000)⟩⟩, .regular ⟨.polynomial 35,[336, 21, 331],⟨areaIndex (3,5,9),true,(256723/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(256723/500000)⟩, ⟨areaIndex (3,5,6),true,(169817/500000)⟩, ⟨areaIndex (2,5,9),true,(309039/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(337399/1000000)⟩, ⟨areaIndex (2,4,6),true,(42019/125000)⟩, ⟨areaIndex (2,3,8),true,(101417/250000)⟩,
   ⟨areaIndex (1,2,4),true,(379033/1000000)⟩, ⟨areaIndex (0,4,7),true,(173959/500000)⟩, ⟨areaIndex (0,3,9),true,(408127/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(8007/20000)⟩, ⟨areaIndex (0,2,3),false,(78723/100000)⟩, ⟨areaIndex (0,3,7),true,(144153/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[336, 19, 334],⟨areaIndex (4,5,7),true,(337399/1000000)⟩⟩, .regular ⟨.polynomial 38,[25],⟨areaIndex (2,4,5),false,(873591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[329, 349, 269, 130, 31, 345, 336],⟨areaIndex (6,7,8),true,(29983/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[324, 15, 365, 10, 388, 9, 361],⟨areaIndex (1,2,7),true,(123223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[44, 45, 150, 271, 12, 4, 43],⟨areaIndex (3,6,9),true,(1219/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[47, 336, 367, 34, 14, 344, 343],⟨areaIndex (3,4,7),true,(5213/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[279, 343, 38, 11, 26, 329, 324],⟨areaIndex (0,8,9),false,(153159/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[257, 30, 350, 21, 354, 8, 342],⟨areaIndex (5,6,7),true,(63179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[6, 7, 21, 356, 335, 330],⟨areaIndex (0,5,7),false,(173327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 8, 22, 357, 359, 347, 9],⟨areaIndex (3,7,9),true,(137759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 9, 23, 358, 8],⟨areaIndex (4,5,7),false,(41097/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[44, 30, 354, 359, 396, 394, 46],⟨areaIndex (0,1,7),true,(13193/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(13193/125000)⟩, ⟨areaIndex (4,5,7),false,(41097/62500)⟩, ⟨areaIndex (3,7,9),true,(137759/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(173327/250000)⟩, ⟨areaIndex (5,6,7),true,(63179/500000)⟩, ⟨areaIndex (0,8,9),false,(153159/200000)⟩,
   ⟨areaIndex (3,4,7),true,(5213/40000)⟩, ⟨areaIndex (3,6,9),true,(1219/5000)⟩, ⟨areaIndex (1,2,7),true,(123223/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(29983/250000)⟩, ⟨areaIndex (2,4,5),false,(873591/1000000)⟩, ⟨areaIndex (4,5,7),true,(337399/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[45, 31, 355, 360, 285, 352, 33],⟨areaIndex (3,5,7),false,(663733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 347, 36, 350, 397, 395, 1],⟨areaIndex (0,1,8),true,(105721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 348, 37, 351, 338, 25],⟨areaIndex (0,3,8),false,(38331/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[327, 347, 37, 352, 39, 13, 40],⟨areaIndex (2,4,8),false,(644887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[5, 350, 35, 352, 20, 363, 360],⟨areaIndex (2,6,8),true,(127389/1000000)⟩⟩, .regular ⟨.polynomial 41,[145, 381, 0],⟨areaIndex (0,2,8),true,(200597/500000)⟩⟩,
   .regular ⟨.polynomial 43,[164, 382, 15],⟨areaIndex (0,7,8),true,(158849/500000)⟩⟩, .regular ⟨.polynomial 46,[28, 380, 27, 387, 340],⟨areaIndex (0,3,8),true,(179403/500000)⟩⟩,
   .regular ⟨.polynomial 6,[153, 363, 2, 368, 4],⟨areaIndex (0,2,7),true,(15947/100000)⟩⟩, .regular ⟨.polynomial 7,[45, 23, 371, 370, 294],⟨areaIndex (2,4,9),true,(11423/100000)⟩⟩,
   .regular ⟨.polynomial 47,[155, 360, 31, 0, 343],⟨areaIndex (2,3,4),true,(126413/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 357, 4, 360, 342],⟨areaIndex (3,7,8),true,(210411/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(210411/1000000)⟩, ⟨areaIndex (2,3,4),true,(126413/1000000)⟩, ⟨areaIndex (2,4,9),true,(11423/100000)⟩,
   ⟨areaIndex (0,2,7),true,(15947/100000)⟩, ⟨areaIndex (0,3,8),true,(179403/500000)⟩, ⟨areaIndex (0,7,8),true,(158849/500000)⟩,
   ⟨areaIndex (0,2,8),true,(200597/500000)⟩, ⟨areaIndex (2,6,8),true,(127389/1000000)⟩, ⟨areaIndex (2,4,8),false,(644887/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(38331/62500)⟩, ⟨areaIndex (0,1,8),true,(105721/1000000)⟩, ⟨areaIndex (3,5,7),false,(663733/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[4, 356, 385, 361, 343],⟨areaIndex (3,8,9),true,(327451/1000000)⟩⟩, .regular ⟨.polynomial 48,[373, 5, 368, 34, 28, 36, 35],⟨areaIndex (4,7,8),true,(75733/500000)⟩⟩,
   .regular ⟨.polynomial 49,[232, 35, 1, 396, 21, 394, 347],⟨areaIndex (3,6,8),true,(153641/1000000)⟩⟩, .regular ⟨.polynomial 55,[4, 15, 36, 23, 160, 384, 37],⟨areaIndex (1,4,7),true,(81427/500000)⟩⟩,
   .regular ⟨.polynomial 20,[398, 41, 174, 377, 35, 375, 355],⟨areaIndex (4,6,7),true,(30031/200000)⟩⟩, .regular ⟨.polynomial 51,[38, 371, 367, 8, 37, 377, 350],⟨areaIndex (2,3,7),true,(51139/500000)⟩⟩,
   .regular ⟨.polynomial 21,[333, 372, 362, 9, 396, 373, 23],⟨areaIndex (2,5,7),true,(123041/1000000)⟩⟩, .regular ⟨.polynomial 56,[31, 379, 33, 25, 381, 30, 304],⟨areaIndex (4,7,9),true,(131647/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[416, 363, 389, 393, 20, 7, 347],⟨areaIndex (0,3,7),true,(28831/200000)⟩⟩, .regular ⟨.polynomial 53,[361, 42, 305],⟨areaIndex (0,2,3),false,(787227/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 395, 9],⟨areaIndex (0,3,9),true,(81631/200000)⟩⟩, .regular ⟨.polynomial 28,[405, 181, 6],⟨areaIndex (0,4,7),true,(347921/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(347921/1000000)⟩, ⟨areaIndex (0,3,9),true,(81631/200000)⟩, ⟨areaIndex (0,2,3),false,(787227/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(28831/200000)⟩, ⟨areaIndex (4,7,9),true,(131647/1000000)⟩, ⟨areaIndex (2,5,7),true,(123041/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(51139/500000)⟩, ⟨areaIndex (4,6,7),true,(30031/200000)⟩, ⟨areaIndex (1,4,7),true,(81427/500000)⟩,
   ⟨areaIndex (3,6,8),true,(153641/1000000)⟩, ⟨areaIndex (4,7,8),true,(75733/500000)⟩, ⟨areaIndex (3,8,9),true,(327451/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 29,[32, 8, 384],⟨areaIndex (1,2,4),true,(379077/1000000)⟩⟩, .regular ⟨.polynomial 31,[385, 381, 8],⟨areaIndex (2,4,6),true,(67231/200000)⟩⟩,
   .regular ⟨.polynomial 32,[386, 381, 12],⟨areaIndex (2,4,8),true,(168733/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 381, 372],⟨areaIndex (2,5,9),true,(309041/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[377, 13, 375],⟨areaIndex (3,5,6),true,(339641/1000000)⟩⟩, .regular ⟨.polynomial 35,[378, 16, 373],⟨areaIndex (3,5,9),true,(513451/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[378, 16, 376],⟨areaIndex (4,5,7),true,(168733/500000)⟩⟩, .regular ⟨.polynomial 38,[20],⟨areaIndex (2,4,5),false,(873587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[365, 12, 406, 8, 429, 7, 402],⟨areaIndex (1,2,7),true,(30807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[36, 37, 191, 312, 10, 3, 35],⟨areaIndex (3,6,9),true,(24381/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[296, 22, 389, 16, 393, 5, 381],⟨areaIndex (5,6,7),true,(126359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[3, 4, 16, 395, 3],⟨areaIndex (4,5,7),false,(328773/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(328773/500000)⟩, ⟨areaIndex (5,6,7),true,(126359/1000000)⟩, ⟨areaIndex (3,6,9),true,(24381/100000)⟩,
   ⟨areaIndex (1,2,7),true,(30807/250000)⟩, ⟨areaIndex (2,4,5),false,(873587/1000000)⟩, ⟨areaIndex (4,5,7),true,(168733/500000)⟩,
   ⟨areaIndex (3,5,9),true,(513451/1000000)⟩, ⟨areaIndex (3,5,6),true,(339641/1000000)⟩, ⟨areaIndex (2,5,9),true,(309041/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(168733/500000)⟩, ⟨areaIndex (2,4,6),true,(67231/200000)⟩, ⟨areaIndex (1,2,4),true,(379077/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[32, 22, 391, 396, 433, 431, 34],⟨areaIndex (0,1,7),true,(21109/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[361, 381, 24, 386, 26, 5, 27],⟨areaIndex (2,4,8),false,(322441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 384, 24, 386, 12, 397, 394],⟨areaIndex (2,6,8),true,(12739/100000)⟩⟩, .regular ⟨.polynomial 41,[179, 415, 0],⟨areaIndex (0,2,8),true,(80239/200000)⟩⟩,
   .regular ⟨.polynomial 58,[319, 198, 5],⟨areaIndex (0,5,7),true,(199063/500000)⟩⟩, .regular ⟨.polynomial 46,[62, 414, 18, 421, 374],⟨areaIndex (0,3,8),true,(358809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[187, 397, 2, 402, 4],⟨areaIndex (0,2,7),true,(159471/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 15, 405, 404, 328],⟨areaIndex (2,4,9),true,(14279/125000)⟩⟩,
   .regular ⟨.polynomial 47,[189, 394, 65, 0, 377],⟨areaIndex (2,3,4),true,(63207/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 389, 418, 394, 376],⟨areaIndex (3,8,9),true,(81863/250000)⟩⟩,
   .regular ⟨.polynomial 11,[377, 368, 4, 390, 419],⟨areaIndex (3,5,8),false,(55011/250000)⟩⟩, .regular ⟨.polynomial 48,[407, 5, 402, 68, 20, 26, 25],⟨areaIndex (4,7,8),true,(3787/25000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3787/25000)⟩, ⟨areaIndex (3,5,8),false,(55011/250000)⟩, ⟨areaIndex (3,8,9),true,(81863/250000)⟩,
   ⟨areaIndex (2,3,4),true,(63207/500000)⟩, ⟨areaIndex (2,4,9),true,(14279/125000)⟩, ⟨areaIndex (0,2,7),true,(159471/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(358809/1000000)⟩, ⟨areaIndex (0,5,7),true,(199063/500000)⟩, ⟨areaIndex (0,2,8),true,(80239/200000)⟩,
   ⟨areaIndex (2,6,8),true,(12739/100000)⟩, ⟨areaIndex (2,4,8),false,(322441/500000)⟩, ⟨areaIndex (0,1,7),true,(21109/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 49,[266, 69, 2, 430, 14, 428, 381],⟨areaIndex (3,6,8),true,(76821/500000)⟩⟩, .regular ⟨.polynomial 55,[4, 12, 70, 16, 194, 418, 27],⟨areaIndex (1,4,7),true,(162857/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[71, 404, 400, 7, 27, 410, 383],⟨areaIndex (2,3,7),true,(102281/1000000)⟩⟩, .regular ⟨.polynomial 22,[447, 394, 420, 424, 14, 5, 378],⟨areaIndex (0,3,7),true,(36039/250000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 421, 1],⟨areaIndex (1,2,3),true,(318509/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 3, 413],⟨areaIndex (1,2,4),true,(75817/200000)⟩⟩,
   .regular ⟨.polynomial 34,[403, 5, 401],⟨areaIndex (3,5,6),true,(169821/500000)⟩⟩, .regular ⟨.polynomial 35,[404, 9, 399],⟨areaIndex (3,5,9),true,(128363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[393, 84, 438, 440, 453, 3, 2],⟨areaIndex (1,2,6),true,(7007/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[19, 9, 412, 417, 342, 409, 10],⟨areaIndex (3,5,7),false,(16593/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[0, 404, 46, 407, 394, 6],⟨areaIndex (0,3,8),false,(61329/100000)⟩⟩, .regular ⟨.polynomial 26,[0, 432, 13],⟨areaIndex (0,3,9),true,(204081/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(204081/500000)⟩, ⟨areaIndex (0,3,8),false,(61329/100000)⟩, ⟨areaIndex (3,5,7),false,(16593/25000)⟩,
   ⟨areaIndex (1,2,6),true,(7007/40000)⟩, ⟨areaIndex (3,5,9),true,(128363/250000)⟩, ⟨areaIndex (3,5,6),true,(169821/500000)⟩,
   ⟨areaIndex (1,2,4),true,(75817/200000)⟩, ⟨areaIndex (1,2,3),true,(318509/1000000)⟩, ⟨areaIndex (0,3,7),true,(36039/250000)⟩,
   ⟨areaIndex (2,3,7),true,(102281/1000000)⟩, ⟨areaIndex (1,4,7),true,(162857/1000000)⟩, ⟨areaIndex (3,6,8),true,(76821/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 46,[81, 433, 0, 440, 393],⟨areaIndex (0,3,8),true,(35881/100000)⟩⟩, .regular ⟨.polynomial 10,[0, 407, 54, 410, 392],⟨areaIndex (3,7,8),true,(52603/250000)⟩⟩,
   .regular ⟨.polynomial 60,[411, 0, 408],⟨areaIndex (3,5,7),true,(99103/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(99103/250000)⟩, ⟨areaIndex (3,7,8),true,(52603/250000)⟩, ⟨areaIndex (0,3,8),true,(35881/100000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(88077/125000)⟩,
   ⟨areaIndex (0,2,6),true,(36161/200000)⟩, ⟨areaIndex (0,3,4),true,(8007/20000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(204081/500000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(167001/1000000)⟩, ⟨areaIndex (0,5,7),true,(199063/500000)⟩, ⟨areaIndex (0,5,8),true,(79847/500000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,2,6),true,(7007/40000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(67231/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(169821/500000)⟩, ⟨areaIndex (3,5,7),true,(99103/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(128363/250000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmpStage0
