module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((579439/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(299641/500000)), ((71937/500000),(341761/500000)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((21133/200000),(679461/2000000)), ((619991/1000000),(223627/250000)), ((737553/1000000),(1)), ((119863/1000000),(537743/1000000))]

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
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (1,4,6) true, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,8) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(811544571/1000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(946112173/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(79997910923/100000000000)⟩, ⟨areaIndex (1,5,8),false,(16429026153/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(299927031579/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(704910614223/2000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,4),false,(116820352777/200000000000)⟩, ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(803626451659/2000000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(47654184199/500000000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(6174034091/15625000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(68438170551/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (811544571/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946112173/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79997910923/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (16429026153/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (299927031579/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (704910614223/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (76655357151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (295789305763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (803626451659/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47654184199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (6174034091/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (68438170551/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation4 : Relation := .fan (0,8,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,5,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (2,4,5) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,1,2,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨0,1,4,5,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨1,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨6,0,1,4,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨6,0,1,5,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 2 1 3 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 2 1 3 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 3 2 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 7 0 1 2 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 8 0 1 2 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 6 8 0 1 2 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,4,6)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,5,6)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,6,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,6,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,5,6)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,6,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (4,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[(0,1,5),(0,1,8)]), ((-2697/5000),[(0,1,5)]), ((-2697/5000),[(0,5,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 1) (c := 8) (d := 5) (sg := true) (ps := [6]) (i := 0) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,9)]), ((-93/125),[])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,5)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-1),[(0,5,6)]), ((1),[(4,5,6)]), ((-449/1000),[])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,6,4,5)) (ps := [8]) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[(0,1,8),(0,7,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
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

def terms52 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-21609/15625),[(0,1,4)]), ((21609/15625),[(0,1,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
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
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((1),[(2,4,5),(1,2,4)]), ((-1156/625),[(2,4,5)]), ((1156/625),[(1,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 1) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (0,2,8) 6

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,2,3) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,2,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,4,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,5,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (4,5,7) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,0,3,5,6⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨1,0,4,5,6⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 5 0 2 6 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 5 1 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 8 0 1 3 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 7 8 1 2 3 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 9 2 3 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (1,3,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def terms69 : SignedPoly := [((-1),[(1,2,5),(1,5,8)]), ((-1023/1000),[(1,2,5)]), ((1023/1000),[(1,2,8)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .affine (2,4,5,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 6 0 1 2 4

def clause71 : Clause := [(relation71.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hbox hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 72, 65],⟨areaIndex (1,4,6),false,(199051/500000)⟩⟩, .regular ⟨.polynomial 1,[19, 73, 52],⟨areaIndex (0,5,6),false,(168187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 74, 65],⟨areaIndex (1,6,8),false,(20807/125000)⟩⟩, .regular ⟨.polynomial 3,[17, 71, 68],⟨areaIndex (2,4,6),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 66, 25],⟨areaIndex (0,7,8),false,(117729/200000)⟩⟩, .regular ⟨.polynomial 5,[55, 54, 28],⟨areaIndex (1,5,9),true,(70327/250000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 45, 33],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 7,[81, 73, 80, 76, 26],⟨areaIndex (0,2,5),true,(75183/200000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 72, 78, 77, 27],⟨areaIndex (0,2,8),true,(3463/10000)⟩⟩, .regular ⟨.polynomial 9,[82, 74, 81, 75, 7],⟨areaIndex (0,1,4),true,(308549/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[84, 66, 83, 71, 30],⟨areaIndex (1,2,5),true,(1423/6250)⟩⟩, .regular ⟨.polynomial 11,[85, 65, 81, 72, 31],⟨areaIndex (1,2,8),true,(5793/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(5793/31250)⟩, ⟨areaIndex (1,2,5),true,(1423/6250)⟩, ⟨areaIndex (0,1,4),true,(308549/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3463/10000)⟩, ⟨areaIndex (0,2,5),true,(75183/200000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(70327/250000)⟩, ⟨areaIndex (0,7,8),false,(117729/200000)⟩, ⟨areaIndex (2,4,6),false,(695577/1000000)⟩,
   ⟨areaIndex (1,6,8),false,(20807/125000)⟩, ⟨areaIndex (0,5,6),false,(168187/1000000)⟩, ⟨areaIndex (1,4,6),false,(199051/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[83, 66, 82, 67, 32],⟨areaIndex (1,7,8),true,(19531/200000)⟩⟩, .regular ⟨.polynomial 13,[82, 50, 4, 54, 6],⟨areaIndex (0,2,7),true,(13909/100000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 52, 57, 56, 16],⟨areaIndex (2,4,9),true,(5157/50000)⟩⟩, .regular ⟨.polynomial 15,[57, 52, 56, 54, 8],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 38, 10, 46, 16],⟨areaIndex (1,5,8),true,(6393/62500)⟩⟩, .regular ⟨.polynomial 17,[63, 39, 55, 47, 17],⟨areaIndex (2,5,8),true,(55751/500000)⟩⟩,
   .regular ⟨.polynomial 18,[90, 46, 83, 69, 16],⟨areaIndex (1,4,6),true,(205699/1000000)⟩⟩, .regular ⟨.polynomial 18,[17, 18, 84, 70, 91],⟨areaIndex (4,5,6),false,(626953/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[92, 45, 83, 71, 17],⟨areaIndex (0,5,6),true,(103919/1000000)⟩⟩, .regular ⟨.polynomial 19,[93, 46, 84, 72, 19],⟨areaIndex (1,6,8),true,(102849/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 19, 85, 73, 94],⟨areaIndex (5,6,8),false,(20803/100000)⟩⟩, .regular ⟨.polynomial 20,[77, 47, 10, 53, 27],⟨areaIndex (3,7,8),true,(31123/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(31123/250000)⟩, ⟨areaIndex (5,6,8),false,(20803/100000)⟩, ⟨areaIndex (1,6,8),true,(102849/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(103919/1000000)⟩, ⟨areaIndex (4,5,6),false,(626953/1000000)⟩, ⟨areaIndex (1,4,6),true,(205699/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55751/500000)⟩, ⟨areaIndex (1,5,8),true,(6393/62500)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(5157/50000)⟩, ⟨areaIndex (0,2,7),true,(13909/100000)⟩, ⟨areaIndex (1,7,8),true,(19531/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[78, 46, 72, 54, 28],⟨areaIndex (3,8,9),true,(175819/1000000)⟩⟩, .regular ⟨.polynomial 22,[82, 11, 59, 99, 80, 94, 40],⟨areaIndex (1,4,7),true,(14189/125000)⟩⟩,
   .regular ⟨.polynomial 23,[82, 12, 57, 100, 81, 18, 41],⟨areaIndex (1,5,7),true,(172803/1000000)⟩⟩, .regular ⟨.polynomial 24,[68, 81, 64, 84, 67, 82, 34],⟨areaIndex (4,7,8),true,(26271/250000)⟩⟩,
   .regular ⟨.polynomial 25,[102, 62, 97, 83, 18, 73, 34],⟨areaIndex (0,3,7),true,(32829/250000)⟩⟩, .regular ⟨.polynomial 26,[103, 56, 18, 93, 102, 69, 42],⟨areaIndex (1,4,8),true,(69379/500000)⟩⟩,
   .regular ⟨.polynomial 27,[104, 56, 90, 93, 99, 8, 49],⟨areaIndex (2,6,8),true,(181429/1000000)⟩⟩, .regular ⟨.polynomial 28,[103, 96, 12],⟨areaIndex (0,1,4),true,(391699/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 11, 83],⟨areaIndex (0,1,5),true,(289919/1000000)⟩⟩, .regular ⟨.polynomial 30,[105, 96, 11],⟨areaIndex (0,1,8),true,(288849/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[102, 97, 3],⟨areaIndex (0,2,8),true,(367429/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 97, 64],⟨areaIndex (0,3,9),true,(79329/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(79329/250000)⟩, ⟨areaIndex (0,2,8),true,(367429/1000000)⟩, ⟨areaIndex (0,1,8),true,(288849/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(289919/1000000)⟩, ⟨areaIndex (0,1,4),true,(391699/1000000)⟩, ⟨areaIndex (2,6,8),true,(181429/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(69379/500000)⟩, ⟨areaIndex (0,3,7),true,(32829/250000)⟩, ⟨areaIndex (4,7,8),true,(26271/250000)⟩,
   ⟨areaIndex (1,5,7),true,(172803/1000000)⟩, ⟨areaIndex (1,4,7),true,(14189/125000)⟩, ⟨areaIndex (3,8,9),true,(175819/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[101, 34, 16],⟨areaIndex (0,4,5),false,(35107/50000)⟩⟩, .regular ⟨.polynomial 34,[96, 11, 78],⟨areaIndex (1,2,4),true,(37439/125000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 35, 15],⟨areaIndex (1,5,8),false,(140743/500000)⟩⟩, .regular ⟨.polynomial 36,[80, 76, 11],⟨areaIndex (2,4,8),true,(72771/250000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 76, 63],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 38,[71, 17, 65],⟨areaIndex (3,5,7),true,(77623/250000)⟩⟩,
   .regular ⟨.polynomial 39,[72, 17, 64],⟨areaIndex (3,5,9),true,(361819/1000000)⟩⟩, .regular ⟨.polynomial 40,[70, 15, 67],⟨areaIndex (4,5,7),true,(72771/250000)⟩⟩,
   .support 41 ⟨areaIndex (0,1,5), areaIndex (0,1,8), areaIndex (0,5,8), (2697/5000)⟩ [11, 60] ⟨areaIndex (0,5,8),true,(100479/1000000)⟩, .regular ⟨.polynomial 42,[63],⟨areaIndex (1,5,9),true,(389813/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[62],⟨areaIndex (1,8,9),true,(48943/125000)⟩⟩, .regular ⟨.polynomial 44,[45],⟨areaIndex (4,5,6),true,(280813/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(280813/1000000)⟩, ⟨areaIndex (1,8,9),true,(48943/125000)⟩, ⟨areaIndex (1,5,9),true,(389813/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(100479/1000000)⟩, ⟨areaIndex (4,5,7),true,(72771/250000)⟩, ⟨areaIndex (3,5,9),true,(361819/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(77623/250000)⟩, ⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (2,4,8),true,(72771/250000)⟩,
   ⟨areaIndex (1,5,8),false,(140743/500000)⟩, ⟨areaIndex (1,2,4),true,(37439/125000)⟩, ⟨areaIndex (0,4,5),false,(35107/50000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 45 ⟨areaIndex (0,1,8), areaIndex (0,7,8), areaIndex (0,1,7), (1023/1000)⟩ [14, 43] ⟨areaIndex (0,1,7),true,(61321/500000)⟩, .support 46 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [17, 66] ⟨areaIndex (0,4,7),true,(48989/200000)⟩,
   .support 47 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [16, 67] ⟨areaIndex (0,7,8),true,(45157/250000)⟩, .regular ⟨.polynomial 48,[112],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 49,[19],⟨areaIndex (0,4,5),true,(289919/1000000)⟩⟩, .regular ⟨.polynomial 50,[88],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 51,[96],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[73, 106, 34, 127, 129, 3],⟨areaIndex (1,2,6),true,(97677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[74, 107, 35, 128, 24, 108],⟨areaIndex (1,4,6),true,(103301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[75, 108, 36, 129, 126, 19, 99],⟨areaIndex (2,4,6),true,(126669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[76, 109, 37, 130, 44, 117, 42],⟨areaIndex (2,6,7),true,(108311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[77, 110, 38, 131, 24, 47, 41],⟨areaIndex (2,6,8),true,(25047/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(25047/125000)⟩, ⟨areaIndex (2,6,7),true,(108311/1000000)⟩, ⟨areaIndex (2,4,6),true,(126669/250000)⟩,
   ⟨areaIndex (1,4,6),true,(103301/500000)⟩, ⟨areaIndex (1,2,6),true,(97677/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,5),true,(289919/1000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(45157/250000)⟩, ⟨areaIndex (0,4,7),true,(48989/200000)⟩, ⟨areaIndex (0,1,7),true,(61321/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[78, 111, 39, 132, 31, 115, 18],⟨areaIndex (3,6,7),true,(20021/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[79, 112, 40, 133, 25, 114, 18],⟨areaIndex (3,6,9),true,(155403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[80, 113, 41, 134, 12, 36, 18],⟨areaIndex (4,6,7),true,(24331/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[77, 5, 128, 131, 78, 8],⟨areaIndex (2,3,6),false,(349299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[78, 105, 14, 50, 28, 107, 96],⟨areaIndex (3,7,9),true,(116663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[76, 0, 127, 36, 139, 126, 123],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[29, 93, 21, 130, 76, 75],⟨areaIndex (0,8,9),false,(763561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[30, 94, 22, 131, 18, 41, 40],⟨areaIndex (1,7,8),true,(61287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 89, 130, 17, 135, 101, 100],⟨areaIndex (3,4,7),true,(100613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[76, 114, 124, 3, 37, 138, 136],⟨areaIndex (0,4,7),true,(259319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[75, 97, 53, 40, 125, 1, 28],⟨areaIndex (3,7,8),true,(32029/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[74, 92, 120, 3, 128, 104, 103],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20227/200000)⟩, ⟨areaIndex (3,7,8),true,(32029/250000)⟩, ⟨areaIndex (0,4,7),true,(259319/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(100613/1000000)⟩, ⟨areaIndex (1,7,8),true,(61287/500000)⟩, ⟨areaIndex (0,8,9),false,(763561/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(116663/1000000)⟩, ⟨areaIndex (2,3,6),false,(349299/500000)⟩,
   ⟨areaIndex (4,6,7),true,(24331/125000)⟩, ⟨areaIndex (3,6,9),true,(155403/500000)⟩, ⟨areaIndex (3,6,7),true,(20021/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[18, 102, 54, 116, 18],⟨areaIndex (2,3,8),false,(351249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[19, 103, 55, 117, 120, 74],⟨areaIndex (2,4,8),false,(668249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 13, 15, 119, 34, 107, 100],⟨areaIndex (4,7,8),true,(69207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 4, 112, 120, 121, 57],⟨areaIndex (2,5,7),true,(26659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[77, 32, 0, 117, 77],⟨areaIndex (4,5,7),false,(681941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,6, true⟩,[78, 104, 59, 37, 21, 20, 128],⟨areaIndex (1,6,8),true,(107861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[79, 105, 60, 38, 121, 110, 35],⟨areaIndex (3,8,9),true,(568/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[75, 16, 20, 120, 122, 111, 17],⟨areaIndex (3,7,9),true,(122121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[6, 5, 117, 121, 154, 48, 46],⟨areaIndex (0,1,7),true,(80913/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[7, 6, 118, 122, 25, 24, 3],⟨areaIndex (1,6,7),true,(114253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 7, 119, 123, 124, 64],⟨areaIndex (2,5,7),true,(112101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[83, 105, 4, 113, 139, 37],⟨areaIndex (1,5,8),true,(57361/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(57361/500000)⟩, ⟨areaIndex (2,5,7),true,(112101/1000000)⟩, ⟨areaIndex (1,6,7),true,(114253/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(80913/500000)⟩, ⟨areaIndex (3,7,9),true,(122121/1000000)⟩, ⟨areaIndex (3,8,9),true,(568/3125)⟩,
   ⟨areaIndex (1,6,8),true,(107861/1000000)⟩, ⟨areaIndex (4,5,7),false,(681941/1000000)⟩, ⟨areaIndex (2,5,7),true,(26659/250000)⟩,
   ⟨areaIndex (4,7,8),true,(69207/500000)⟩, ⟨areaIndex (2,4,8),false,(668249/1000000)⟩, ⟨areaIndex (2,3,8),false,(351249/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[84, 106, 5, 114, 30, 127],⟨areaIndex (2,3,8),false,(137693/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[85, 107, 6, 115, 132, 86, 70],⟨areaIndex (2,4,8),false,(81767/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[86, 108, 7, 116, 132, 45],⟨areaIndex (2,5,8),true,(56451/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[10, 111, 12, 114, 30, 138, 5],⟨areaIndex (1,6,8),true,(11139/100000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [56, 100] ⟨areaIndex (0,1,3),true,(110901/500000)⟩, .support 53 ⟨areaIndex (2,4,5), areaIndex (1,2,4), areaIndex (1,4,5), (1156/625)⟩ [131, 95] ⟨areaIndex (1,4,5),true,(100719/250000)⟩,
   .regular ⟨.polynomial 0,[162, 155, 33],⟨areaIndex (0,1,4),true,(196301/500000)⟩⟩, .regular ⟨.polynomial 2,[163, 154, 3],⟨areaIndex (0,1,8),true,(29739/100000)⟩⟩,
   .regular ⟨.polynomial 54,[160, 155, 32],⟨areaIndex (0,2,8),true,(48297/125000)⟩⟩, .regular ⟨.polynomial 55,[27, 148, 138],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 68, 135],⟨areaIndex (1,2,4),true,(321487/1000000)⟩⟩, .regular ⟨.polynomial 57,[136, 132, 20],⟨areaIndex (2,4,8),true,(162207/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(162207/500000)⟩, ⟨areaIndex (1,2,4),true,(321487/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩,
   ⟨areaIndex (0,2,8),true,(48297/125000)⟩, ⟨areaIndex (0,1,8),true,(29739/100000)⟩, ⟨areaIndex (0,1,4),true,(196301/500000)⟩,
   ⟨areaIndex (1,4,5),true,(100719/250000)⟩, ⟨areaIndex (0,1,3),true,(110901/500000)⟩, ⟨areaIndex (1,6,8),true,(11139/100000)⟩,
   ⟨areaIndex (2,5,8),true,(56451/500000)⟩, ⟨areaIndex (2,4,8),false,(81767/125000)⟩, ⟨areaIndex (2,3,8),false,(137693/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[13, 132, 119],⟨areaIndex (2,5,9),true,(298101/1000000)⟩⟩, .regular ⟨.polynomial 59,[124, 22, 121],⟨areaIndex (4,5,7),true,(162207/500000)⟩⟩,
   .regular ⟨.polynomial 11,[172, 152, 6, 4, 118],⟨areaIndex (1,2,8),true,(25637/125000)⟩⟩, .regular ⟨.polynomial 60,[10, 150, 171, 155, 117],⟨areaIndex (1,3,6),true,(218747/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 154, 8, 155, 120],⟨areaIndex (1,7,8),true,(140357/1000000)⟩⟩, .regular ⟨.polynomial 61,[10, 152, 173, 11, 119],⟨areaIndex (1,4,6),true,(208871/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[171, 139, 9, 143, 16],⟨areaIndex (0,2,7),true,(153599/1000000)⟩⟩, .regular ⟨.polynomial 14,[150, 6, 146, 145, 49],⟨areaIndex (2,4,9),true,(110081/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[146, 141, 145, 17, 18],⟨areaIndex (2,5,7),true,(114719/1000000)⟩⟩, .regular ⟨.polynomial 62,[14, 147, 52, 10, 119],⟨areaIndex (1,4,5),true,(414791/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[152, 128, 9, 136, 106],⟨areaIndex (2,5,8),true,(113691/1000000)⟩⟩, .regular ⟨.polynomial 20,[161, 131, 6, 137, 68],⟨areaIndex (3,7,8),true,(39857/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(39857/250000)⟩, ⟨areaIndex (2,5,8),true,(113691/1000000)⟩, ⟨areaIndex (1,4,5),true,(414791/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(114719/1000000)⟩, ⟨areaIndex (2,4,9),true,(110081/1000000)⟩, ⟨areaIndex (0,2,7),true,(153599/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(208871/1000000)⟩, ⟨areaIndex (1,7,8),true,(140357/1000000)⟩, ⟨areaIndex (1,3,6),true,(218747/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(25637/125000)⟩, ⟨areaIndex (4,5,7),true,(162207/500000)⟩, ⟨areaIndex (2,5,9),true,(298101/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[162, 130, 61, 138, 69],⟨areaIndex (3,8,9),true,(121209/500000)⟩⟩, .regular ⟨.polynomial 63,[177, 25, 172, 57, 16, 160, 127],⟨areaIndex (2,6,8),true,(204833/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[167, 5, 38, 58, 165, 152, 56],⟨areaIndex (1,4,7),true,(30721/250000)⟩⟩, .regular ⟨.polynomial 65,[22, 135, 166, 66, 30, 141, 72],⟨areaIndex (0,3,7),true,(159943/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 136, 168, 149, 60, 4, 58],⟨areaIndex (1,7,8),true,(142581/1000000)⟩⟩, .regular ⟨.polynomial 67,[160, 136, 148, 149, 155, 33, 59],⟨areaIndex (4,7,9),true,(1439/12500)⟩⟩,
   .regular ⟨.polynomial 28,[186, 179, 12],⟨areaIndex (0,1,4),true,(394871/1000000)⟩⟩, .regular ⟨.polynomial 31,[183, 178, 5],⟨areaIndex (0,2,8),true,(390833/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[50, 5, 157],⟨areaIndex (1,2,4),true,(330859/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 153, 140],⟨areaIndex (2,5,9),true,(300719/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[148, 10, 142],⟨areaIndex (3,5,7),true,(86357/250000)⟩⟩, .regular ⟨.polynomial 39,[149, 10, 141],⟨areaIndex (3,5,9),true,(214209/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(214209/500000)⟩, ⟨areaIndex (3,5,7),true,(86357/250000)⟩, ⟨areaIndex (2,5,9),true,(300719/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(330859/1000000)⟩, ⟨areaIndex (0,2,8),true,(390833/1000000)⟩, ⟨areaIndex (0,1,4),true,(394871/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(1439/12500)⟩, ⟨areaIndex (1,7,8),true,(142581/1000000)⟩, ⟨areaIndex (0,3,7),true,(159943/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(30721/250000)⟩, ⟨areaIndex (2,6,8),true,(204833/1000000)⟩, ⟨areaIndex (3,8,9),true,(121209/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[26],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[139, 172, 100, 193, 195, 0],⟨areaIndex (1,2,6),true,(103447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[140, 173, 101, 194, 7, 16],⟨areaIndex (1,4,6),true,(42519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[141, 174, 102, 195, 192, 6, 165],⟨areaIndex (2,4,6),true,(521561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[142, 175, 103, 196, 21, 58, 19],⟨areaIndex (2,6,7),true,(62501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[143, 176, 104, 197, 9, 26, 18],⟨areaIndex (2,6,8),true,(213279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[144, 177, 105, 198, 14, 181, 7],⟨areaIndex (3,6,7),true,(88429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[137, 13, 189, 57, 201, 10, 185],⟨areaIndex (1,2,7),true,(118133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[135, 173, 183, 0, 13, 197, 195],⟨areaIndex (0,4,7),true,(8117/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[65, 2, 4, 174, 33, 162, 155],⟨areaIndex (4,7,8),true,(30317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[45, 22, 167, 175, 9, 186, 46],⟨areaIndex (1,5,7),true,(22493/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,6, true⟩,[46, 23, 168, 176, 9, 31, 43],⟨areaIndex (1,6,7),true,(24019/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(24019/200000)⟩, ⟨areaIndex (1,5,7),true,(22493/100000)⟩, ⟨areaIndex (4,7,8),true,(30317/200000)⟩,
   ⟨areaIndex (0,4,7),true,(8117/31250)⟩, ⟨areaIndex (1,2,7),true,(118133/1000000)⟩, ⟨areaIndex (3,6,7),true,(88429/500000)⟩,
   ⟨areaIndex (2,6,8),true,(213279/1000000)⟩, ⟨areaIndex (2,6,7),true,(62501/500000)⟩, ⟨areaIndex (2,4,6),true,(521561/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(42519/200000)⟩, ⟨areaIndex (1,2,6),true,(103447/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[133, 34, 27, 173, 78, 167],⟨areaIndex (3,5,7),false,(681189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[134, 35, 28, 174, 176, 165, 13],⟨areaIndex (3,7,9),true,(2006/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[48, 4, 171, 175, 208, 19, 42],⟨areaIndex (0,1,7),true,(10311/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[49, 5, 172, 176, 177, 28],⟨areaIndex (2,5,7),true,(114831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,6, true⟩,[3, 160, 28, 166, 36, 187, 4],⟨areaIndex (1,6,8),true,(56933/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[137, 159, 28, 167, 184, 138, 33],⟨areaIndex (2,4,8),false,(653341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[138, 160, 29, 168, 184, 20],⟨areaIndex (2,5,8),true,(113991/1000000)⟩⟩, .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [24, 151] ⟨areaIndex (0,1,3),true,(223599/1000000)⟩,
   .regular ⟨.polynomial 0,[212, 205, 17],⟨areaIndex (0,1,4),true,(79719/200000)⟩⟩, .regular ⟨.polynomial 2,[213, 204, 4],⟨areaIndex (0,1,8),true,(149933/500000)⟩⟩,
   .regular ⟨.polynomial 3,[210, 207, 18],⟨areaIndex (0,2,4),true,(707561/1000000)⟩⟩, .regular ⟨.polynomial 54,[211, 206, 17],⟨areaIndex (0,2,8),true,(399279/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(399279/1000000)⟩, ⟨areaIndex (0,2,4),true,(707561/1000000)⟩, ⟨areaIndex (0,1,8),true,(149933/500000)⟩,
   ⟨areaIndex (0,1,4),true,(79719/200000)⟩, ⟨areaIndex (0,1,3),true,(223599/1000000)⟩, ⟨areaIndex (2,5,8),true,(113991/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(653341/1000000)⟩, ⟨areaIndex (1,6,8),true,(56933/500000)⟩, ⟨areaIndex (2,5,7),true,(114831/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10311/62500)⟩, ⟨areaIndex (3,7,9),true,(2006/15625)⟩, ⟨areaIndex (3,5,7),false,(681189/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[16, 199, 189],⟨areaIndex (1,2,3),true,(304133/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 34, 186],⟨areaIndex (1,2,4),true,(334017/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[201, 195, 12],⟨areaIndex (1,3,9),true,(19649/62500)⟩⟩, .regular ⟨.polynomial 5,[16, 196, 170],⟨areaIndex (1,5,9),true,(41093/100000)⟩⟩,
   .regular ⟨.polynomial 57,[189, 185, 18],⟨areaIndex (2,4,8),true,(67517/200000)⟩⟩, .regular ⟨.polynomial 58,[13, 185, 172],⟨areaIndex (2,5,9),true,(300831/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[177, 20, 174],⟨areaIndex (4,5,7),true,(67517/200000)⟩⟩, .regular ⟨.polynomial 60,[11, 202, 223, 207, 169],⟨areaIndex (1,3,6),true,(219219/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 203, 224, 46, 170],⟨areaIndex (1,4,6),true,(213573/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 190, 9, 194, 15],⟨areaIndex (0,2,7),true,(157553/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[201, 4, 197, 196, 100],⟨areaIndex (2,4,9),true,(55219/500000)⟩⟩, .regular ⟨.polynomial 15,[197, 192, 196, 16, 17],⟨areaIndex (2,5,7),true,(115013/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(115013/1000000)⟩, ⟨areaIndex (2,4,9),true,(55219/500000)⟩, ⟨areaIndex (0,2,7),true,(157553/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(213573/1000000)⟩, ⟨areaIndex (1,3,6),true,(219219/1000000)⟩, ⟨areaIndex (4,5,7),true,(67517/200000)⟩,
   ⟨areaIndex (2,5,9),true,(300831/1000000)⟩, ⟨areaIndex (2,4,8),true,(67517/200000)⟩, ⟨areaIndex (1,5,9),true,(41093/100000)⟩,
   ⟨areaIndex (1,3,9),true,(19649/62500)⟩, ⟨areaIndex (1,2,4),true,(334017/1000000)⟩, ⟨areaIndex (1,2,3),true,(304133/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[15, 198, 103, 10, 170],⟨areaIndex (1,4,5),true,(42363/100000)⟩⟩, .regular ⟨.polynomial 16,[213, 179, 9, 187, 157],⟨areaIndex (1,5,8),true,(58571/500000)⟩⟩,
   .regular ⟨.polynomial 17,[204, 180, 8, 188, 158],⟨areaIndex (2,5,8),true,(114003/1000000)⟩⟩, .regular ⟨.polynomial 20,[213, 183, 46, 189, 120],⟨areaIndex (3,7,8),true,(160163/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[228, 2, 223, 39, 16, 211, 178],⟨areaIndex (2,6,8),true,(107313/500000)⟩⟩, .regular ⟨.polynomial 64,[218, 5, 89, 40, 216, 203, 107],⟨areaIndex (1,4,7),true,(125387/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 186, 217, 117, 27, 192, 123],⟨areaIndex (0,3,7),true,(80789/500000)⟩⟩, .regular ⟨.polynomial 66,[18, 187, 219, 200, 42, 3, 109],⟨areaIndex (1,7,8),true,(147011/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[211, 187, 199, 200, 206, 30, 110],⟨areaIndex (4,7,9),true,(14989/125000)⟩⟩, .regular ⟨.polynomial 28,[237, 230, 12],⟨areaIndex (0,1,4),true,(399573/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[234, 229, 5],⟨areaIndex (0,2,8),true,(200313/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 229, 33],⟨areaIndex (0,3,9),true,(191481/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(191481/500000)⟩, ⟨areaIndex (0,2,8),true,(200313/500000)⟩, ⟨areaIndex (0,1,4),true,(399573/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14989/125000)⟩, ⟨areaIndex (1,7,8),true,(147011/1000000)⟩, ⟨areaIndex (0,3,7),true,(80789/500000)⟩,
   ⟨areaIndex (1,4,7),true,(125387/1000000)⟩, ⟨areaIndex (2,6,8),true,(107313/500000)⟩, ⟨areaIndex (3,7,8),true,(160163/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(114003/1000000)⟩, ⟨areaIndex (1,5,8),true,(58571/500000)⟩, ⟨areaIndex (1,4,5),true,(42363/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[40, 6, 209],⟨areaIndex (1,2,4),true,(8413/25000)⟩⟩, .regular ⟨.polynomial 37,[13, 205, 192],⟨areaIndex (2,5,9),true,(301013/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[200, 10, 194],⟨areaIndex (3,5,7),true,(346163/1000000)⟩⟩, .support 69 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [50, 132] ⟨areaIndex (1,2,8),true,(218159/1000000)⟩,
   .regular ⟨.polynomial 48,[27],⟨areaIndex (1,2,5),true,(304133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[191, 224, 152, 245, 247, 0],⟨areaIndex (1,2,6),true,(26069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[192, 225, 153, 246, 8, 17],⟨areaIndex (1,4,6),true,(216151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[193, 226, 154, 247, 32, 6, 217],⟨areaIndex (2,4,6),true,(52781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[194, 227, 155, 248, 22, 48, 20],⟨areaIndex (2,6,7),true,(63549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[195, 228, 156, 249, 10, 5, 18],⟨areaIndex (2,6,8),true,(109911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[196, 229, 157, 250, 15, 233, 7],⟨areaIndex (3,6,7),true,(4437/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[197, 230, 158, 251, 11, 32, 59],⟨areaIndex (3,6,9),true,(362333/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(362333/1000000)⟩, ⟨areaIndex (3,6,7),true,(4437/25000)⟩, ⟨areaIndex (2,6,8),true,(109911/500000)⟩,
   ⟨areaIndex (2,6,7),true,(63549/500000)⟩, ⟨areaIndex (2,4,6),true,(52781/100000)⟩, ⟨areaIndex (1,4,6),true,(216151/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(26069/250000)⟩, ⟨areaIndex (1,2,5),true,(304133/1000000)⟩, ⟨areaIndex (1,2,8),true,(218159/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(346163/1000000)⟩, ⟨areaIndex (2,5,9),true,(301013/1000000)⟩, ⟨areaIndex (1,2,4),true,(8413/25000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[198, 231, 159, 252, 51, 18, 29],⟨areaIndex (4,6,7),true,(216383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[191, 16, 243, 52, 255, 12, 239],⟨areaIndex (1,2,7),true,(118731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[189, 227, 237, 0, 16, 39, 249],⟨areaIndex (0,4,7),true,(16387/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[119, 4, 6, 228, 34, 216, 209],⟨areaIndex (4,7,8),true,(155137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[185, 33, 28, 225, 130, 219],⟨areaIndex (3,5,7),false,(85107/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[181, 4, 8, 226, 228, 217, 5],⟨areaIndex (3,7,9),true,(12901/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[48, 2, 223, 227, 260, 20, 44],⟨areaIndex (0,1,7),true,(33217/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[49, 3, 224, 228, 13, 12, 50],⟨areaIndex (1,6,7),true,(24313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[50, 4, 225, 229, 230, 29],⟨areaIndex (2,5,7),true,(23003/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,6, true⟩,[4, 213, 29, 219, 37, 240, 1],⟨areaIndex (1,6,8),true,(57071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[190, 212, 81, 220, 237, 191, 35],⟨areaIndex (2,4,8),false,(6533/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[191, 213, 82, 221, 237, 21],⟨areaIndex (2,5,8),true,(14253/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(14253/125000)⟩, ⟨areaIndex (2,4,8),false,(6533/10000)⟩, ⟨areaIndex (1,6,8),true,(57071/500000)⟩,
   ⟨areaIndex (2,5,7),true,(23003/200000)⟩, ⟨areaIndex (1,6,7),true,(24313/200000)⟩, ⟨areaIndex (0,1,7),true,(33217/200000)⟩,
   ⟨areaIndex (3,7,9),true,(12901/100000)⟩, ⟨areaIndex (3,5,7),false,(85107/125000)⟩, ⟨areaIndex (4,7,8),true,(155137/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(16387/62500)⟩, ⟨areaIndex (1,2,7),true,(118731/1000000)⟩, ⟨areaIndex (4,6,7),true,(216383/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [26, 204] ⟨areaIndex (0,1,3),true,(226261/1000000)⟩, .regular ⟨.polynomial 0,[265, 258, 18],⟨areaIndex (0,1,4),true,(402151/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[266, 257, 4],⟨areaIndex (0,1,8),true,(150071/500000)⟩⟩, .regular ⟨.polynomial 3,[263, 260, 19],⟨areaIndex (0,2,4),true,(71381/100000)⟩⟩,
   .regular ⟨.polynomial 54,[264, 259, 18],⟨areaIndex (0,2,8),true,(202911/500000)⟩⟩, .regular ⟨.polynomial 55,[15, 252, 242],⟨areaIndex (1,2,3),true,(304731/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 36, 239],⟨areaIndex (1,2,4),true,(168559/500000)⟩⟩, .regular ⟨.polynomial 68,[254, 248, 13],⟨areaIndex (1,3,9),true,(31501/100000)⟩⟩,
   .regular ⟨.polynomial 57,[241, 237, 16],⟨areaIndex (2,4,8),true,(341137/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 237, 224],⟨areaIndex (2,5,9),true,(60203/200000)⟩⟩,
   .regular ⟨.polynomial 59,[229, 18, 226],⟨areaIndex (4,5,7),true,(341137/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 254, 275, 259, 221],⟨areaIndex (1,3,6),true,(109959/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(109959/500000)⟩, ⟨areaIndex (4,5,7),true,(341137/1000000)⟩, ⟨areaIndex (2,5,9),true,(60203/200000)⟩,
   ⟨areaIndex (2,4,8),true,(341137/1000000)⟩, ⟨areaIndex (1,3,9),true,(31501/100000)⟩, ⟨areaIndex (1,2,4),true,(168559/500000)⟩,
   ⟨areaIndex (1,2,3),true,(304731/1000000)⟩, ⟨areaIndex (0,2,8),true,(202911/500000)⟩, ⟨areaIndex (0,2,4),true,(71381/100000)⟩,
   ⟨areaIndex (0,1,8),true,(150071/500000)⟩, ⟨areaIndex (0,1,4),true,(402151/1000000)⟩, ⟨areaIndex (0,1,3),true,(226261/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 61,[10, 255, 276, 47, 222],⟨areaIndex (1,4,6),true,(54207/250000)⟩⟩, .regular ⟨.polynomial 13,[9, 242, 8, 246, 14],⟨areaIndex (0,2,7),true,(19923/125000)⟩⟩,
   .regular ⟨.polynomial 14,[253, 4, 249, 248, 152],⟨areaIndex (2,4,9),true,(55231/500000)⟩⟩, .regular ⟨.polynomial 15,[249, 244, 248, 15, 16],⟨areaIndex (2,5,7),true,(4601/40000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 250, 155, 9, 222],⟨areaIndex (1,4,5),true,(427449/1000000)⟩⟩, .regular ⟨.polynomial 17,[255, 231, 7, 239, 209],⟨areaIndex (2,5,8),true,(4561/40000)⟩⟩,
   .regular ⟨.polynomial 20,[264, 234, 46, 240, 171],⟨areaIndex (3,7,8),true,(161627/1000000)⟩⟩, .regular ⟨.polynomial 64,[268, 3, 139, 38, 266, 253, 157],⟨areaIndex (1,4,7),true,(125741/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 236, 267, 167, 25, 242, 173],⟨areaIndex (0,3,7),true,(20353/125000)⟩⟩, .regular ⟨.polynomial 66,[15, 237, 269, 250, 40, 2, 159],⟨areaIndex (1,7,8),true,(148121/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[261, 237, 249, 250, 256, 28, 160],⟨areaIndex (4,7,9),true,(120391/1000000)⟩⟩, .regular ⟨.polynomial 28,[287, 280, 10],⟨areaIndex (0,1,4),true,(100707/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(100707/250000)⟩, ⟨areaIndex (4,7,9),true,(120391/1000000)⟩, ⟨areaIndex (1,7,8),true,(148121/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(20353/125000)⟩, ⟨areaIndex (1,4,7),true,(125741/1000000)⟩, ⟨areaIndex (3,7,8),true,(161627/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4561/40000)⟩, ⟨areaIndex (1,4,5),true,(427449/1000000)⟩, ⟨areaIndex (2,5,7),true,(4601/40000)⟩,
   ⟨areaIndex (2,4,9),true,(55231/500000)⟩, ⟨areaIndex (0,2,7),true,(19923/125000)⟩, ⟨areaIndex (1,4,6),true,(54207/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[3, 278, 30],⟨areaIndex (0,3,9),true,(192417/500000)⟩⟩, .regular ⟨.polynomial 34,[35, 5, 258],⟨areaIndex (1,2,4),true,(5273/15625)⟩⟩,
   .regular ⟨.polynomial 37,[10, 254, 241],⟨areaIndex (2,5,9),true,(12041/40000)⟩⟩, .regular ⟨.polynomial 38,[249, 8, 243],⟨areaIndex (3,5,7),true,(347627/1000000)⟩⟩,
   .support 69 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [47, 181] ⟨areaIndex (1,2,8),true,(6889/31250)⟩, .regular ⟨.polynomial 48,[23],⟨areaIndex (1,2,5),true,(304731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[240, 273, 201, 294, 296, 0],⟨areaIndex (1,2,6),true,(104433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[241, 274, 202, 295, 7, 14],⟨areaIndex (1,4,6),true,(27251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[242, 275, 203, 296, 28, 6, 266],⟨areaIndex (2,4,6),true,(529903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[243, 276, 204, 297, 19, 43, 17],⟨areaIndex (2,6,7),true,(127759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[244, 277, 205, 298, 29, 5, 16],⟨areaIndex (2,6,8),true,(221867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[245, 278, 206, 299, 14, 282, 7],⟨areaIndex (3,6,7),true,(11137/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(11137/62500)⟩, ⟨areaIndex (2,6,8),true,(221867/1000000)⟩, ⟨areaIndex (2,6,7),true,(127759/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(529903/1000000)⟩, ⟨areaIndex (1,4,6),true,(27251/125000)⟩, ⟨areaIndex (1,2,6),true,(104433/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(304731/1000000)⟩, ⟨areaIndex (1,2,8),true,(6889/31250)⟩, ⟨areaIndex (3,5,7),true,(347627/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(12041/40000)⟩, ⟨areaIndex (1,2,4),true,(5273/15625)⟩, ⟨areaIndex (0,3,9),true,(192417/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[246, 279, 207, 300, 11, 28, 108],⟨areaIndex (3,6,9),true,(363121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[247, 280, 208, 301, 46, 17, 26],⟨areaIndex (4,6,7),true,(109063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[240, 15, 292, 47, 304, 12, 288],⟨areaIndex (1,2,7),true,(7427/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[238, 276, 286, 0, 15, 35, 298],⟨areaIndex (0,4,7),true,(52693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[168, 4, 6, 277, 31, 265, 258],⟨areaIndex (4,7,8),true,(39073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[234, 30, 25, 274, 179, 268],⟨areaIndex (3,5,7),false,(340421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[230, 4, 8, 275, 277, 266, 5],⟨areaIndex (3,7,9),true,(25823/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[44, 2, 272, 276, 309, 19, 40],⟨areaIndex (0,1,7),true,(2603/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[45, 3, 273, 277, 13, 12, 46],⟨areaIndex (1,6,7),true,(60991/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,6, true⟩,[3, 261, 26, 267, 33, 288, 0],⟨areaIndex (1,6,8),true,(22859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[238, 260, 129, 268, 285, 239, 31],⟨areaIndex (2,4,8),false,(653297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[239, 261, 130, 269, 285, 20],⟨areaIndex (2,5,8),true,(57013/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(57013/500000)⟩, ⟨areaIndex (2,4,8),false,(653297/1000000)⟩, ⟨areaIndex (1,6,8),true,(22859/200000)⟩,
   ⟨areaIndex (1,6,7),true,(60991/500000)⟩, ⟨areaIndex (0,1,7),true,(2603/15625)⟩, ⟨areaIndex (3,7,9),true,(25823/200000)⟩,
   ⟨areaIndex (3,5,7),false,(340421/500000)⟩, ⟨areaIndex (4,7,8),true,(39073/250000)⟩, ⟨areaIndex (0,4,7),true,(52693/200000)⟩,
   ⟨areaIndex (1,2,7),true,(7427/62500)⟩, ⟨areaIndex (4,6,7),true,(109063/500000)⟩, ⟨areaIndex (3,6,9),true,(363121/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [24, 252] ⟨areaIndex (0,1,3),true,(28513/125000)⟩, .regular ⟨.polynomial 0,[313, 306, 17],⟨areaIndex (0,1,4),true,(50501/125000)⟩⟩,
   .regular ⟨.polynomial 2,[314, 305, 4],⟨areaIndex (0,1,8),true,(60059/200000)⟩⟩, .regular ⟨.polynomial 3,[311, 308, 18],⟨areaIndex (0,2,4),true,(715903/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[312, 307, 17],⟨areaIndex (0,2,8),true,(407867/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 300, 290],⟨areaIndex (1,2,3),true,(4763/15625)⟩⟩,
   .regular ⟨.polynomial 56,[15, 34, 287],⟨areaIndex (1,2,4),true,(337573/1000000)⟩⟩, .regular ⟨.polynomial 68,[302, 296, 12],⟨areaIndex (1,3,9),true,(63023/200000)⟩⟩,
   .regular ⟨.polynomial 57,[289, 285, 15],⟨areaIndex (2,4,8),true,(85573/250000)⟩⟩, .regular ⟨.polynomial 59,[276, 16, 273],⟨areaIndex (4,5,7),true,(85573/250000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 301, 322, 41, 268],⟨areaIndex (1,4,6),true,(109159/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 288, 6, 292, 12],⟨areaIndex (0,2,7),true,(79987/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(79987/500000)⟩, ⟨areaIndex (1,4,6),true,(109159/500000)⟩, ⟨areaIndex (4,5,7),true,(85573/250000)⟩,
   ⟨areaIndex (2,4,8),true,(85573/250000)⟩, ⟨areaIndex (1,3,9),true,(63023/200000)⟩, ⟨areaIndex (1,2,4),true,(337573/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4763/15625)⟩, ⟨areaIndex (0,2,8),true,(407867/1000000)⟩, ⟨areaIndex (0,2,4),true,(715903/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(60059/200000)⟩, ⟨areaIndex (0,1,4),true,(50501/125000)⟩, ⟨areaIndex (0,1,3),true,(28513/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[294, 289, 293, 12, 13],⟨areaIndex (2,5,7),true,(57513/500000)⟩⟩, .regular ⟨.polynomial 62,[11, 295, 200, 6, 267],⟨areaIndex (1,4,5),true,(429061/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[308, 278, 40, 284, 215],⟨areaIndex (3,7,8),true,(161993/1000000)⟩⟩, .regular ⟨.polynomial 64,[312, 2, 183, 33, 310, 297, 201],⟨areaIndex (1,4,7),true,(7863/62500)⟩⟩,
   .regular ⟨.polynomial 65,[15, 280, 311, 211, 20, 286, 217],⟨areaIndex (0,3,7),true,(409/2500)⟩⟩, .regular ⟨.polynomial 66,[11, 281, 313, 294, 35, 2, 203],⟨areaIndex (1,7,8),true,(148361/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[305, 281, 293, 294, 300, 23, 204],⟨areaIndex (4,7,9),true,(15059/125000)⟩⟩, .regular ⟨.polynomial 28,[331, 324, 8],⟨areaIndex (0,1,4),true,(202159/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 322, 25],⟨areaIndex (0,3,9),true,(77143/200000)⟩⟩, .regular ⟨.polynomial 34,[30, 5, 302],⟨areaIndex (1,2,4),true,(8441/25000)⟩⟩,
   .regular ⟨.polynomial 70,[263, 303, 9],⟨areaIndex (4,5,7),false,(673551/1000000)⟩⟩, .regular ⟨.polynomial 38,[293, 8, 287],⟨areaIndex (3,5,7),true,(347993/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(347993/1000000)⟩, ⟨areaIndex (4,5,7),false,(673551/1000000)⟩, ⟨areaIndex (1,2,4),true,(8441/25000)⟩,
   ⟨areaIndex (0,3,9),true,(77143/200000)⟩, ⟨areaIndex (0,1,4),true,(202159/500000)⟩, ⟨areaIndex (4,7,9),true,(15059/125000)⟩,
   ⟨areaIndex (1,7,8),true,(148361/1000000)⟩, ⟨areaIndex (0,3,7),true,(409/2500)⟩, ⟨areaIndex (1,4,7),true,(7863/62500)⟩,
   ⟨areaIndex (3,7,8),true,(161993/1000000)⟩, ⟨areaIndex (1,4,5),true,(429061/1000000)⟩, ⟨areaIndex (2,5,7),true,(57513/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 69 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [42, 225] ⟨areaIndex (1,2,8),true,(110441/500000)⟩, .regular ⟨.polynomial 48,[19],⟨areaIndex (1,2,5),true,(4763/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[284, 317, 245, 338, 340, 0],⟨areaIndex (1,2,6),true,(5223/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[285, 318, 246, 339, 7, 13],⟨areaIndex (1,4,6),true,(218823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[286, 319, 247, 340, 24, 6, 310],⟨areaIndex (2,4,6),true,(132633/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[287, 320, 248, 341, 17, 38, 16],⟨areaIndex (2,6,7),true,(15993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[288, 321, 249, 342, 25, 5, 30],⟨areaIndex (2,6,8),true,(55633/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[289, 322, 250, 343, 14, 326, 7],⟨areaIndex (3,6,7),true,(44623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[290, 323, 251, 344, 11, 24, 152],⟨areaIndex (3,6,9),true,(363403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[291, 324, 252, 345, 41, 17, 23],⟨areaIndex (4,6,7),true,(54699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[284, 15, 336, 42, 348, 12, 332],⟨areaIndex (1,2,7),true,(118849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[282, 320, 330, 0, 15, 31, 342],⟨areaIndex (0,4,7),true,(52789/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(52789/200000)⟩, ⟨areaIndex (1,2,7),true,(118849/1000000)⟩, ⟨areaIndex (4,6,7),true,(54699/250000)⟩,
   ⟨areaIndex (3,6,9),true,(363403/1000000)⟩, ⟨areaIndex (3,6,7),true,(44623/250000)⟩, ⟨areaIndex (2,6,8),true,(55633/250000)⟩,
   ⟨areaIndex (2,6,7),true,(15993/125000)⟩, ⟨areaIndex (2,4,6),true,(132633/250000)⟩, ⟨areaIndex (1,4,6),true,(218823/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(5223/50000)⟩, ⟨areaIndex (1,2,5),true,(4763/15625)⟩, ⟨areaIndex (1,2,8),true,(110441/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[212, 4, 6, 321, 27, 309, 302],⟨areaIndex (4,7,8),true,(78347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[273, 3, 7, 318, 320, 309, 4],⟨areaIndex (3,7,9),true,(129153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[39, 1, 315, 319, 352, 18, 35],⟨areaIndex (0,1,7),true,(166827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[40, 2, 316, 320, 12, 11, 41],⟨areaIndex (1,6,7),true,(6107/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[17, 304, 3, 307, 12, 331, 0],⟨areaIndex (1,6,8),true,(28599/250000)⟩⟩, .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [21, 293] ⟨areaIndex (0,1,3),true,(57237/250000)⟩,
   .regular ⟨.polynomial 0,[354, 347, 14],⟨areaIndex (0,1,4),true,(404823/1000000)⟩⟩, .regular ⟨.polynomial 2,[355, 346, 2],⟨areaIndex (0,1,8),true,(75099/250000)⟩⟩,
   .regular ⟨.polynomial 3,[352, 349, 15],⟨areaIndex (0,2,4),true,(179133/250000)⟩⟩, .regular ⟨.polynomial 54,[353, 348, 14],⟨areaIndex (0,2,8),true,(102133/250000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 341, 331],⟨areaIndex (1,2,3),true,(304849/1000000)⟩⟩, .regular ⟨.polynomial 56,[12, 31, 328],⟨areaIndex (1,2,4),true,(337657/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(337657/1000000)⟩, ⟨areaIndex (1,2,3),true,(304849/1000000)⟩, ⟨areaIndex (0,2,8),true,(102133/250000)⟩,
   ⟨areaIndex (0,2,4),true,(179133/250000)⟩, ⟨areaIndex (0,1,8),true,(75099/250000)⟩, ⟨areaIndex (0,1,4),true,(404823/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(57237/250000)⟩, ⟨areaIndex (1,6,8),true,(28599/250000)⟩, ⟨areaIndex (1,6,7),true,(6107/50000)⟩,
   ⟨areaIndex (0,1,7),true,(166827/1000000)⟩, ⟨areaIndex (3,7,9),true,(129153/1000000)⟩, ⟨areaIndex (4,7,8),true,(78347/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 68,[343, 337, 10],⟨areaIndex (1,3,9),true,(315153/1000000)⟩⟩, .regular ⟨.polynomial 57,[330, 326, 12],⟨areaIndex (2,4,8),true,(171347/500000)⟩⟩,
   .regular ⟨.polynomial 59,[317, 13, 314],⟨areaIndex (4,5,7),true,(171347/500000)⟩⟩, .regular ⟨.polynomial 61,[8, 342, 363, 37, 309],⟨areaIndex (1,4,6),true,(43791/200000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 329, 6, 333, 53],⟨areaIndex (0,2,7),true,(80079/500000)⟩⟩, .regular ⟨.polynomial 62,[10, 335, 240, 5, 307],⟨areaIndex (1,4,5),true,(42973/100000)⟩⟩,
   .regular ⟨.polynomial 20,[348, 318, 36, 324, 255],⟨areaIndex (3,7,8),true,(162073/1000000)⟩⟩, .regular ⟨.polynomial 64,[352, 42, 223, 29, 350, 337, 241],⟨areaIndex (1,4,7),true,(125819/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 320, 351, 251, 17, 326, 257],⟨areaIndex (0,3,7),true,(163957/1000000)⟩⟩, .regular ⟨.polynomial 66,[10, 321, 353, 334, 31, 2, 243],⟨areaIndex (1,7,8),true,(148407/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[345, 321, 333, 334, 340, 20, 244],⟨areaIndex (4,7,9),true,(120501/1000000)⟩⟩, .regular ⟨.polynomial 28,[371, 364, 7],⟨areaIndex (0,1,4),true,(80991/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(80991/200000)⟩, ⟨areaIndex (4,7,9),true,(120501/1000000)⟩, ⟨areaIndex (1,7,8),true,(148407/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(163957/1000000)⟩, ⟨areaIndex (1,4,7),true,(125819/1000000)⟩, ⟨areaIndex (3,7,8),true,(162073/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(42973/100000)⟩, ⟨areaIndex (0,2,7),true,(80079/500000)⟩, ⟨areaIndex (1,4,6),true,(43791/200000)⟩,
   ⟨areaIndex (4,5,7),true,(171347/500000)⟩, ⟨areaIndex (2,4,8),true,(171347/500000)⟩, ⟨areaIndex (1,3,9),true,(315153/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[3, 362, 22],⟨areaIndex (0,3,9),true,(38611/100000)⟩⟩, .regular ⟨.polynomial 34,[26, 5, 342],⟨areaIndex (1,2,4),true,(84417/250000)⟩⟩,
   .regular ⟨.polynomial 38,[332, 7, 326],⟨areaIndex (3,5,7),true,(348073/1000000)⟩⟩, .support 69 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [37, 264] ⟨areaIndex (1,2,8),true,(44191/200000)⟩,
   .regular ⟨.polynomial 48,[17],⟨areaIndex (1,2,5),true,(304849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[323, 356, 284, 377, 379, 0],⟨areaIndex (1,2,6),true,(6529/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[324, 357, 285, 378, 6, 12],⟨areaIndex (1,4,6),true,(109583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[325, 358, 286, 379, 22, 5, 349],⟨areaIndex (2,4,6),true,(530711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[326, 359, 287, 380, 15, 33, 55],⟨areaIndex (2,6,7),true,(63999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[327, 360, 288, 381, 23, 5, 69],⟨areaIndex (2,6,8),true,(27841/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[328, 361, 289, 382, 13, 365, 7],⟨areaIndex (3,6,7),true,(89303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[329, 362, 290, 383, 10, 22, 191],⟨areaIndex (3,6,9),true,(90881/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(90881/250000)⟩, ⟨areaIndex (3,6,7),true,(89303/500000)⟩, ⟨areaIndex (2,6,8),true,(27841/125000)⟩,
   ⟨areaIndex (2,6,7),true,(63999/500000)⟩, ⟨areaIndex (2,4,6),true,(530711/1000000)⟩, ⟨areaIndex (1,4,6),true,(109583/500000)⟩,
   ⟨areaIndex (1,2,6),true,(6529/62500)⟩, ⟨areaIndex (1,2,5),true,(304849/1000000)⟩, ⟨areaIndex (1,2,8),true,(44191/200000)⟩,
   ⟨areaIndex (3,5,7),true,(348073/1000000)⟩, ⟨areaIndex (1,2,4),true,(84417/250000)⟩, ⟨areaIndex (0,3,9),true,(38611/100000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[330, 363, 291, 384, 36, 16, 21],⟨areaIndex (4,6,7),true,(27379/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[323, 14, 375, 37, 387, 11, 371],⟨areaIndex (1,2,7),true,(29713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[321, 359, 369, 0, 14, 29, 381],⟨areaIndex (0,4,7),true,(52823/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[251, 4, 6, 360, 25, 348, 341],⟨areaIndex (4,7,8),true,(156837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[312, 3, 7, 357, 359, 348, 4],⟨areaIndex (3,7,9),true,(129169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[78, 1, 354, 358, 391, 17, 33],⟨areaIndex (0,1,7),true,(41733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[79, 2, 355, 359, 12, 11, 37],⟨areaIndex (1,6,7),true,(61103/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[56, 343, 3, 346, 12, 370, 0],⟨areaIndex (1,6,8),true,(28613/250000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [20, 332] ⟨areaIndex (0,1,3),true,(229309/1000000)⟩, .regular ⟨.polynomial 0,[393, 386, 14],⟨areaIndex (0,1,4),true,(202583/500000)⟩⟩,
   .regular ⟨.polynomial 2,[394, 385, 2],⟨areaIndex (0,1,8),true,(75113/250000)⟩⟩, .regular ⟨.polynomial 3,[391, 388, 15],⟨areaIndex (0,2,4),true,(716711/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(716711/1000000)⟩, ⟨areaIndex (0,1,8),true,(75113/250000)⟩, ⟨areaIndex (0,1,4),true,(202583/500000)⟩,
   ⟨areaIndex (0,1,3),true,(229309/1000000)⟩, ⟨areaIndex (1,6,8),true,(28613/250000)⟩, ⟨areaIndex (1,6,7),true,(61103/500000)⟩,
   ⟨areaIndex (0,1,7),true,(41733/250000)⟩, ⟨areaIndex (3,7,9),true,(129169/1000000)⟩, ⟨areaIndex (4,7,8),true,(156837/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(52823/200000)⟩, ⟨areaIndex (1,2,7),true,(29713/250000)⟩, ⟨areaIndex (4,6,7),true,(27379/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[392, 387, 14],⟨areaIndex (0,2,8),true,(51091/125000)⟩⟩, .regular ⟨.polynomial 55,[11, 380, 370],⟨areaIndex (1,2,3),true,(76213/250000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 30, 367],⟨areaIndex (1,2,4),true,(337671/1000000)⟩⟩, .regular ⟨.polynomial 68,[382, 376, 10],⟨areaIndex (1,3,9),true,(315169/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[369, 365, 12],⟨areaIndex (2,4,8),true,(342837/1000000)⟩⟩, .regular ⟨.polynomial 59,[356, 13, 353],⟨areaIndex (4,5,7),true,(342837/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 381, 402, 36, 348],⟨areaIndex (1,4,6),true,(219221/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 368, 6, 372, 92],⟨areaIndex (0,2,7),true,(160211/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 374, 279, 5, 346],⟨areaIndex (1,4,5),true,(107501/250000)⟩⟩, .regular ⟨.polynomial 20,[387, 357, 35, 363, 294],⟨areaIndex (3,7,8),true,(20261/125000)⟩⟩,
   .regular ⟨.polynomial 64,[391, 81, 262, 29, 389, 376, 280],⟨areaIndex (1,4,7),true,(125821/1000000)⟩⟩, .regular ⟨.polynomial 65,[14, 359, 390, 290, 17, 365, 296],⟨areaIndex (0,3,7),true,(164111/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(164111/1000000)⟩, ⟨areaIndex (1,4,7),true,(125821/1000000)⟩, ⟨areaIndex (3,7,8),true,(20261/125000)⟩,
   ⟨areaIndex (1,4,5),true,(107501/250000)⟩, ⟨areaIndex (0,2,7),true,(160211/1000000)⟩, ⟨areaIndex (1,4,6),true,(219221/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(342837/1000000)⟩, ⟨areaIndex (2,4,8),true,(342837/1000000)⟩, ⟨areaIndex (1,3,9),true,(315169/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(337671/1000000)⟩, ⟨areaIndex (1,2,3),true,(76213/250000)⟩, ⟨areaIndex (0,2,8),true,(51091/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 66,[10, 360, 392, 373, 31, 2, 282],⟨areaIndex (1,7,8),true,(2319/15625)⟩⟩, .regular ⟨.polynomial 67,[384, 360, 372, 373, 379, 20, 283],⟨areaIndex (4,7,9),true,(120513/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[410, 403, 7],⟨areaIndex (0,1,4),true,(405221/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 401, 22],⟨areaIndex (0,3,9),true,(9657/25000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 5, 381],⟨areaIndex (1,2,4),true,(337673/1000000)⟩⟩, .regular ⟨.polynomial 38,[371, 7, 365],⟨areaIndex (3,5,7),true,(43511/125000)⟩⟩,
   .support 69 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [37, 303] ⟨areaIndex (1,2,8),true,(220967/1000000)⟩, .regular ⟨.polynomial 48,[17],⟨areaIndex (1,2,5),true,(76213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[362, 395, 323, 416, 418, 0],⟨areaIndex (1,2,6),true,(20893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[363, 396, 324, 417, 6, 12],⟨areaIndex (1,4,6),true,(219307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[364, 397, 325, 418, 22, 5, 388],⟨areaIndex (2,4,6),true,(13269/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[365, 398, 326, 419, 15, 33, 94],⟨areaIndex (2,6,7),true,(32003/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(32003/250000)⟩, ⟨areaIndex (2,4,6),true,(13269/25000)⟩, ⟨areaIndex (1,4,6),true,(219307/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(20893/200000)⟩, ⟨areaIndex (1,2,5),true,(76213/250000)⟩, ⟨areaIndex (1,2,8),true,(220967/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(43511/125000)⟩, ⟨areaIndex (1,2,4),true,(337673/1000000)⟩, ⟨areaIndex (0,3,9),true,(9657/25000)⟩,
   ⟨areaIndex (0,1,4),true,(405221/1000000)⟩, ⟨areaIndex (4,7,9),true,(120513/1000000)⟩, ⟨areaIndex (1,7,8),true,(2319/15625)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[366, 399, 327, 420, 23, 5, 108],⟨areaIndex (2,6,8),true,(222783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[367, 400, 328, 421, 13, 404, 7],⟨areaIndex (3,6,7),true,(178651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[368, 401, 329, 422, 10, 22, 230],⟨areaIndex (3,6,9),true,(363577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[369, 402, 330, 423, 36, 16, 21],⟨areaIndex (4,6,7),true,(54779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[362, 14, 414, 37, 426, 11, 410],⟨areaIndex (1,2,7),true,(118853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[360, 398, 408, 0, 14, 29, 420],⟨areaIndex (0,4,7),true,(10567/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[290, 4, 6, 399, 25, 387, 380],⟨areaIndex (4,7,8),true,(15689/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[351, 3, 7, 396, 398, 387, 4],⟨areaIndex (3,7,9),true,(16147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[117, 1, 393, 397, 430, 17, 33],⟨areaIndex (0,1,7),true,(166977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[118, 2, 394, 398, 12, 11, 37],⟨areaIndex (1,6,7),true,(24447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[95, 382, 3, 385, 12, 409, 0],⟨areaIndex (1,6,8),true,(28619/250000)⟩⟩, .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [20, 371] ⟨areaIndex (0,1,3),true,(229459/1000000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(229459/1000000)⟩, ⟨areaIndex (1,6,8),true,(28619/250000)⟩, ⟨areaIndex (1,6,7),true,(24447/200000)⟩,
   ⟨areaIndex (0,1,7),true,(166977/1000000)⟩, ⟨areaIndex (3,7,9),true,(16147/125000)⟩, ⟨areaIndex (4,7,8),true,(15689/100000)⟩,
   ⟨areaIndex (0,4,7),true,(10567/40000)⟩, ⟨areaIndex (1,2,7),true,(118853/1000000)⟩, ⟨areaIndex (4,6,7),true,(54779/250000)⟩,
   ⟨areaIndex (3,6,9),true,(363577/1000000)⟩, ⟨areaIndex (3,6,7),true,(178651/1000000)⟩, ⟨areaIndex (2,6,8),true,(222783/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 0,[432, 425, 14],⟨areaIndex (0,1,4),true,(405307/1000000)⟩⟩, .regular ⟨.polynomial 2,[433, 424, 2],⟨areaIndex (0,1,8),true,(75119/250000)⟩⟩,
   .regular ⟨.polynomial 3,[430, 427, 15],⟨areaIndex (0,2,4),true,(17919/25000)⟩⟩, .regular ⟨.polynomial 54,[431, 426, 14],⟨areaIndex (0,2,8),true,(408783/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 419, 409],⟨areaIndex (1,2,3),true,(304853/1000000)⟩⟩, .regular ⟨.polynomial 56,[12, 30, 406],⟨areaIndex (1,2,4),true,(168837/500000)⟩⟩,
   .regular ⟨.polynomial 68,[421, 415, 10],⟨areaIndex (1,3,9),true,(39397/125000)⟩⟩, .regular ⟨.polynomial 57,[408, 404, 12],⟨areaIndex (2,4,8),true,(34289/100000)⟩⟩,
   .regular ⟨.polynomial 59,[395, 13, 392],⟨areaIndex (4,5,7),true,(34289/100000)⟩⟩, .regular ⟨.polynomial 61,[8, 420, 441, 36, 387],⟨areaIndex (1,4,6),true,(21933/100000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 407, 6, 411, 131],⟨areaIndex (0,2,7),true,(80113/500000)⟩⟩, .regular ⟨.polynomial 62,[10, 413, 318, 5, 385],⟨areaIndex (1,4,5),true,(107529/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(107529/250000)⟩, ⟨areaIndex (0,2,7),true,(80113/500000)⟩, ⟨areaIndex (1,4,6),true,(21933/100000)⟩,
   ⟨areaIndex (4,5,7),true,(34289/100000)⟩, ⟨areaIndex (2,4,8),true,(34289/100000)⟩, ⟨areaIndex (1,3,9),true,(39397/125000)⟩,
   ⟨areaIndex (1,2,4),true,(168837/500000)⟩, ⟨areaIndex (1,2,3),true,(304853/1000000)⟩, ⟨areaIndex (0,2,8),true,(408783/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(17919/25000)⟩, ⟨areaIndex (0,1,8),true,(75119/250000)⟩, ⟨areaIndex (0,1,4),true,(405307/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 20,[426, 396, 35, 402, 333],⟨areaIndex (3,7,8),true,(162091/1000000)⟩⟩, .regular ⟨.polynomial 64,[430, 120, 301, 29, 428, 415, 319],⟨areaIndex (1,4,7),true,(62911/500000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 398, 429, 329, 17, 404, 335],⟨areaIndex (0,3,7),true,(6567/40000)⟩⟩, .regular ⟨.polynomial 28,[447, 440, 5],⟨areaIndex (0,1,4),true,(40533/100000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 438, 20],⟨areaIndex (0,3,9),true,(386351/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 3, 418],⟨areaIndex (1,2,4),true,(13507/40000)⟩⟩,
   .regular ⟨.polynomial 38,[408, 5, 402],⟨areaIndex (3,5,7),true,(348091/1000000)⟩⟩, .support 69 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [35, 340] ⟨areaIndex (1,2,8),true,(220969/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[398, 431, 359, 452, 4, 8],⟨areaIndex (1,4,6),true,(109683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[399, 432, 360, 453, 18, 3, 423],⟨areaIndex (2,4,6),true,(265387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[400, 433, 361, 454, 11, 29, 129],⟨areaIndex (2,6,7),true,(128017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,8, false⟩,[401, 434, 362, 455, 19, 3, 143],⟨areaIndex (2,6,8),true,(111399/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(111399/500000)⟩, ⟨areaIndex (2,6,7),true,(128017/1000000)⟩, ⟨areaIndex (2,4,6),true,(265387/500000)⟩,
   ⟨areaIndex (1,4,6),true,(109683/500000)⟩, ⟨areaIndex (1,2,8),true,(220969/1000000)⟩, ⟨areaIndex (3,5,7),true,(348091/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(13507/40000)⟩, ⟨areaIndex (0,3,9),true,(386351/1000000)⟩, ⟨areaIndex (0,1,4),true,(40533/100000)⟩,
   ⟨areaIndex (0,3,7),true,(6567/40000)⟩, ⟨areaIndex (1,4,7),true,(62911/500000)⟩, ⟨areaIndex (3,7,8),true,(162091/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[402, 435, 363, 456, 9, 439, 5],⟨areaIndex (3,6,7),true,(44667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[403, 436, 364, 457, 8, 18, 265],⟨areaIndex (3,6,9),true,(363599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[404, 437, 365, 458, 32, 12, 17],⟨areaIndex (4,6,7),true,(109573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[394, 432, 442, 34, 11, 24, 454],⟨areaIndex (0,4,7),true,(66049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[324, 3, 5, 433, 20, 421, 414],⟨areaIndex (4,7,8),true,(156909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[385, 2, 6, 430, 432, 421, 3],⟨areaIndex (3,7,9),true,(129179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[151, 1, 427, 431, 464, 14, 28],⟨areaIndex (0,1,7),true,(41749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[152, 2, 428, 432, 46, 10, 32],⟨areaIndex (1,6,7),true,(61123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[129, 416, 3, 419, 11, 443, 0],⟨areaIndex (1,6,8),true,(22897/200000)⟩⟩, .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [17, 405] ⟨areaIndex (0,1,3),true,(229521/1000000)⟩,
   .regular ⟨.polynomial 0,[466, 459, 13],⟨areaIndex (0,1,4),true,(202683/500000)⟩⟩, .regular ⟨.polynomial 2,[467, 458, 2],⟨areaIndex (0,1,8),true,(60097/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(60097/200000)⟩, ⟨areaIndex (0,1,4),true,(202683/500000)⟩, ⟨areaIndex (0,1,3),true,(229521/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(22897/200000)⟩, ⟨areaIndex (1,6,7),true,(61123/500000)⟩, ⟨areaIndex (0,1,7),true,(41749/250000)⟩,
   ⟨areaIndex (3,7,9),true,(129179/1000000)⟩, ⟨areaIndex (4,7,8),true,(156909/1000000)⟩, ⟨areaIndex (0,4,7),true,(66049/250000)⟩,
   ⟨areaIndex (4,6,7),true,(109573/500000)⟩, ⟨areaIndex (3,6,9),true,(363599/1000000)⟩, ⟨areaIndex (3,6,7),true,(44667/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 3,[464, 461, 14],⟨areaIndex (0,2,4),true,(358387/500000)⟩⟩, .regular ⟨.polynomial 54,[465, 460, 13],⟨areaIndex (0,2,8),true,(204399/500000)⟩⟩,
   .regular ⟨.polynomial 68,[453, 447, 8],⟨areaIndex (1,3,9),true,(315179/1000000)⟩⟩, .regular ⟨.polynomial 57,[440, 436, 10],⟨areaIndex (2,4,8),true,(342909/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[427, 11, 424],⟨areaIndex (4,5,7),true,(342909/1000000)⟩⟩, .regular ⟨.polynomial 61,[6, 452, 473, 29, 419],⟨areaIndex (1,4,6),true,(351/1600)⟩⟩,
   .regular ⟨.polynomial 13,[5, 439, 4, 443, 163],⟨areaIndex (0,2,7),true,(16023/100000)⟩⟩, .regular ⟨.polynomial 62,[8, 445, 350, 25, 417],⟨areaIndex (1,4,5),true,(430163/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[478, 356, 26, 383, 7, 455, 423],⟨areaIndex (2,5,6),true,(218911/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 429, 460, 360, 14, 435, 366],⟨areaIndex (0,3,7),true,(82101/500000)⟩⟩,
   .regular ⟨.polynomial 28,[478, 471, 4],⟨areaIndex (0,1,4),true,(3243/8000)⟩⟩, .regular ⟨.polynomial 32,[1, 469, 17],⟨areaIndex (0,3,9),true,(386381/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(386381/1000000)⟩, ⟨areaIndex (0,1,4),true,(3243/8000)⟩, ⟨areaIndex (0,3,7),true,(82101/500000)⟩,
   ⟨areaIndex (2,5,6),true,(218911/1000000)⟩, ⟨areaIndex (1,4,5),true,(430163/1000000)⟩, ⟨areaIndex (0,2,7),true,(16023/100000)⟩,
   ⟨areaIndex (1,4,6),true,(351/1600)⟩, ⟨areaIndex (4,5,7),true,(342909/1000000)⟩, ⟨areaIndex (2,4,8),true,(342909/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(315179/1000000)⟩, ⟨areaIndex (0,2,8),true,(204399/500000)⟩, ⟨areaIndex (0,2,4),true,(358387/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[426, 459, 387, 480, 1, 4],⟨areaIndex (1,4,6),true,(21939/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[427, 460, 388, 481, 12, 31, 451],⟨areaIndex (2,4,6),true,(530777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[428, 461, 389, 482, 7, 57, 157],⟨areaIndex (2,6,7),true,(64009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[429, 462, 390, 483, 5, 466, 32],⟨areaIndex (3,6,7),true,(7147/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[430, 463, 391, 484, 4, 13, 292],⟨areaIndex (3,6,9),true,(45451/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[431, 464, 392, 485, 25, 39, 12],⟨areaIndex (4,6,7),true,(54789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[350, 2, 3, 459, 14, 447, 440],⟨areaIndex (4,7,8),true,(156917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[411, 1, 4, 456, 458, 447, 2],⟨areaIndex (3,7,9),true,(6459/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[177, 1, 453, 457, 490, 9, 20],⟨areaIndex (0,1,7),true,(41751/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,6, true⟩,[178, 2, 454, 458, 72, 8, 24],⟨areaIndex (1,6,7),true,(122251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,6, true⟩,[155, 442, 3, 445, 9, 469, 0],⟨areaIndex (1,6,8),true,(11449/100000)⟩⟩, .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (21609/15625)⟩ [12, 431] ⟨areaIndex (0,1,3),true,(229547/1000000)⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(229547/1000000)⟩, ⟨areaIndex (1,6,8),true,(11449/100000)⟩, ⟨areaIndex (1,6,7),true,(122251/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(41751/250000)⟩, ⟨areaIndex (3,7,9),true,(6459/50000)⟩, ⟨areaIndex (4,7,8),true,(156917/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(54789/250000)⟩, ⟨areaIndex (3,6,9),true,(45451/125000)⟩, ⟨areaIndex (3,6,7),true,(7147/40000)⟩,
   ⟨areaIndex (2,6,7),true,(64009/500000)⟩, ⟨areaIndex (2,4,6),true,(530777/1000000)⟩, ⟨areaIndex (1,4,6),true,(21939/100000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 0,[492, 485, 11],⟨areaIndex (0,1,4),true,(40539/100000)⟩⟩, .regular ⟨.polynomial 2,[493, 484, 2],⟨areaIndex (0,1,8),true,(30049/100000)⟩⟩,
   .regular ⟨.polynomial 2,[438, 485, 3],⟨areaIndex (0,1,6),false,(72483/500000)⟩⟩, .regular ⟨.polynomial 3,[491, 488, 13],⟨areaIndex (0,2,4),true,(716777/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[479, 473, 8],⟨areaIndex (1,3,9),true,(15759/50000)⟩⟩, .regular ⟨.polynomial 61,[4, 476, 497, 21, 443],⟨areaIndex (1,4,6),true,(109697/500000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 450, 481, 381, 9, 456, 387],⟨areaIndex (0,3,7),true,(164213/1000000)⟩⟩, .regular ⟨.polynomial 28,[499, 492, 1],⟨areaIndex (0,1,4),true,(202697/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 490, 12],⟨areaIndex (0,3,9),true,(386393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[447, 480, 408, 501, 0, 4, 309],⟨areaIndex (3,6,9),true,(363611/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(363611/1000000)⟩, ⟨areaIndex (0,3,9),true,(386393/1000000)⟩, ⟨areaIndex (0,1,4),true,(202697/500000)⟩,
   ⟨areaIndex (0,3,7),true,(164213/1000000)⟩, ⟨areaIndex (1,4,6),true,(109697/500000)⟩, ⟨areaIndex (1,3,9),true,(15759/50000)⟩,
   ⟨areaIndex (0,2,4),true,(716777/1000000)⟩, ⟨areaIndex (0,1,6),false,(72483/500000)⟩, ⟨areaIndex (0,1,8),true,(30049/100000)⟩,
   ⟨areaIndex (0,1,4),true,(40539/100000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(202697/500000)⟩, ⟨areaIndex (0,1,5),true,(289919/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,6),false,(72483/500000)⟩, ⟨areaIndex (0,1,8),true,(30049/100000)⟩,
   ⟨areaIndex (0,2,4),true,(716777/1000000)⟩, ⟨areaIndex (0,3,9),true,(386393/1000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(103919/1000000)⟩, ⟨areaIndex (0,5,6),false,(168187/1000000)⟩, ⟨areaIndex (0,5,8),true,(100479/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(304853/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(13507/40000)⟩, ⟨areaIndex (1,2,6),true,(20893/200000)⟩, ⟨areaIndex (1,2,7),true,(118853/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(15759/50000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,8),false,(137693/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(218911/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(363611/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmppStage0
