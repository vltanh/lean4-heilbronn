module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((579439/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(597551/1000000)), ((14411/100000),(341761/500000)), ((125567/250000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(285871/500000)), ((38947/62500),(437703/500000)), ((186837/250000),(1)), ((119863/1000000),(110143/200000))]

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
  [⟨areaIndex (4,5,8),false,(20763783081/62500000000)⟩, ⟨areaIndex (3,5,9),false,(202658409/250000000)⟩, ⟨areaIndex (3,5,8),false,(690506127/2000000000)⟩,
   ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,8),false,(297561490119/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(946112173/1000000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩, ⟨areaIndex (1,4,8),false,(48214666193/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,7,8),false,(564208895811/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,4),false,(116820352777/200000000000)⟩, ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(147094425147/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(2938727721/15625000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (20763783081/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202658409/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (690506127/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946112173/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (48214666193/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,7,8) true false
      [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10])] (564208895811/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (147094425147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (2938727721/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,5,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,5,6,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨6,0,1,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 1 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 7 0 1 2 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 0 1 2 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,4,6)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,6,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,6)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((-1),[(0,5,6)]), ((1),[(4,5,6)]), ((-449/1000),[])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,6,4,5)) (ps := [8]) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(0,1,8),(0,7,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,7)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,8) 6

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,9) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,0,4,5,6⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 5 0 2 6 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 4 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,6,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,1,2,4)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 0 1 2 4

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 4 1 2 5 6

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 72, 66],⟨areaIndex (1,4,6),false,(199051/500000)⟩⟩, .regular ⟨.polynomial 1,[19, 73, 54],⟨areaIndex (0,5,6),false,(168187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 71, 68],⟨areaIndex (2,4,6),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[77, 70, 76, 73, 22],⟨areaIndex (0,2,5),true,(75183/200000)⟩⟩,
   .regular ⟨.polynomial 4,[78, 69, 75, 74, 23],⟨areaIndex (0,2,8),true,(3463/10000)⟩⟩, .regular ⟨.polynomial 5,[78, 71, 77, 72, 3],⟨areaIndex (0,1,4),true,(308549/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[80, 62, 79, 66, 26],⟨areaIndex (1,2,5),true,(1423/6250)⟩⟩, .regular ⟨.polynomial 7,[79, 59, 78, 60, 25],⟨areaIndex (1,6,8),true,(61321/500000)⟩⟩,
   .regular ⟨.polynomial 8,[78, 49, 3, 53, 11],⟨areaIndex (0,2,7),true,(22319/125000)⟩⟩, .regular ⟨.polynomial 9,[59, 51, 56, 55, 15],⟨areaIndex (2,4,9),true,(5157/50000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 51, 55, 53, 13],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 11,[60, 34, 53, 45, 12],⟨areaIndex (2,5,8),true,(111627/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(111627/1000000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩, ⟨areaIndex (2,4,9),true,(5157/50000)⟩,
   ⟨areaIndex (0,2,7),true,(22319/125000)⟩, ⟨areaIndex (1,6,8),true,(61321/500000)⟩, ⟨areaIndex (1,2,5),true,(1423/6250)⟩,
   ⟨areaIndex (0,1,4),true,(308549/1000000)⟩, ⟨areaIndex (0,2,8),true,(3463/10000)⟩, ⟨areaIndex (0,2,5),true,(75183/200000)⟩,
   ⟨areaIndex (2,4,6),false,(695577/1000000)⟩, ⟨areaIndex (0,5,6),false,(168187/1000000)⟩, ⟨areaIndex (1,4,6),false,(199051/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[84, 43, 78, 65, 10],⟨areaIndex (1,4,6),true,(205699/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 12, 79, 66, 85],⟨areaIndex (4,5,6),false,(626953/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[71, 5, 52, 88, 69, 84, 30],⟨areaIndex (1,4,7),true,(15141/125000)⟩⟩, .regular ⟨.polynomial 14,[71, 6, 50, 89, 70, 11, 31],⟨areaIndex (1,5,7),true,(25171/125000)⟩⟩,
   .regular ⟨.polynomial 15,[50, 6, 39, 66, 49, 60, 20],⟨areaIndex (3,8,9),true,(11167/100000)⟩⟩, .regular ⟨.polynomial 16,[91, 55, 87, 72, 11, 65, 27],⟨areaIndex (0,3,7),true,(32829/250000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 47, 11, 83, 91, 62, 32],⟨areaIndex (1,4,8),true,(69379/500000)⟩⟩, .regular ⟨.polynomial 18,[91, 85, 6],⟨areaIndex (0,1,4),true,(391699/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[92, 82, 12],⟨areaIndex (0,1,8),true,(154321/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 82, 53],⟨areaIndex (0,3,9),true,(79329/250000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 20, 8],⟨areaIndex (0,4,5),false,(35107/50000)⟩⟩, .regular ⟨.polynomial 22,[82, 8, 68],⟨areaIndex (1,2,4),true,(38391/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(38391/125000)⟩, ⟨areaIndex (0,4,5),false,(35107/50000)⟩, ⟨areaIndex (0,3,9),true,(79329/250000)⟩,
   ⟨areaIndex (0,1,8),true,(154321/500000)⟩, ⟨areaIndex (0,1,4),true,(391699/1000000)⟩, ⟨areaIndex (1,4,8),true,(69379/500000)⟩,
   ⟨areaIndex (0,3,7),true,(32829/250000)⟩, ⟨areaIndex (3,8,9),true,(11167/100000)⟩, ⟨areaIndex (1,5,7),true,(25171/125000)⟩,
   ⟨areaIndex (1,4,7),true,(15141/125000)⟩, ⟨areaIndex (4,5,6),false,(626953/1000000)⟩, ⟨areaIndex (1,4,6),true,(205699/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5, 76, 53],⟨areaIndex (1,4,5),true,(104959/250000)⟩⟩, .regular ⟨.polynomial 24,[59, 8, 48],⟨areaIndex (3,5,9),true,(29767/100000)⟩⟩,
   .regular ⟨.polynomial 25,[24],⟨areaIndex (4,5,6),true,(280813/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (0,7,8), areaIndex (0,1,7), (1023/1000)⟩ [6, 39] ⟨areaIndex (0,1,7),true,(69209/500000)⟩,
   .support 27 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [8, 45] ⟨areaIndex (0,4,7),true,(48989/200000)⟩, .regular ⟨.polynomial 28,[89],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 29,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[77],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[50, 85, 96, 104, 12, 7],⟨areaIndex (1,4,6),true,(213087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,8, false⟩,[51, 86, 97, 105, 12, 85],⟨areaIndex (1,6,8),true,(5217/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[52, 87, 98, 106, 104, 10, 80],⟨areaIndex (2,4,6),true,(127573/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[53, 88, 99, 107, 26, 94, 24],⟨areaIndex (2,6,7),true,(126511/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(126511/1000000)⟩, ⟨areaIndex (2,4,6),true,(127573/250000)⟩, ⟨areaIndex (1,6,8),true,(5217/40000)⟩,
   ⟨areaIndex (1,4,6),true,(213087/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(48989/200000)⟩, ⟨areaIndex (0,1,7),true,(69209/500000)⟩,
   ⟨areaIndex (4,5,6),true,(280813/1000000)⟩, ⟨areaIndex (3,5,9),true,(29767/100000)⟩, ⟨areaIndex (1,4,5),true,(104959/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[54, 89, 100, 108, 18, 91, 71],⟨areaIndex (3,6,7),true,(151899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[55, 90, 101, 109, 15, 91, 11],⟨areaIndex (3,6,9),true,(293963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[56, 91, 102, 110, 15, 47],⟨areaIndex (4,5,6),false,(602983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[57, 92, 103, 111, 10, 24, 69],⟨areaIndex (4,6,7),true,(48773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,2,3, true⟩,[55, 5, 106, 109, 56, 8],⟨areaIndex (2,3,6),false,(349299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[18, 70, 104, 106, 13, 26, 25],⟨areaIndex (1,7,8),true,(67023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[55, 69, 103, 13, 116, 18, 100],⟨areaIndex (1,2,7),true,(37/320)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[54, 91, 98, 0, 23, 113, 111],⟨areaIndex (0,4,7),true,(259319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[51, 66, 95, 2, 101, 81, 80],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[4, 8, 9, 93, 89, 82, 73],⟨areaIndex (4,7,8),true,(66721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[50, 75, 34, 90, 93, 82, 20],⟨areaIndex (3,8,9),true,(157773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[44, 7, 11, 92, 94, 83, 9],⟨areaIndex (3,7,9),true,(119869/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(119869/1000000)⟩, ⟨areaIndex (3,8,9),true,(157773/1000000)⟩, ⟨areaIndex (4,7,8),true,(66721/500000)⟩,
   ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (0,4,7),true,(259319/1000000)⟩, ⟨areaIndex (1,2,7),true,(37/320)⟩,
   ⟨areaIndex (1,7,8),true,(67023/500000)⟩, ⟨areaIndex (2,3,6),false,(349299/500000)⟩, ⟨areaIndex (4,6,7),true,(48773/250000)⟩,
   ⟨areaIndex (4,5,6),false,(602983/1000000)⟩, ⟨areaIndex (3,6,9),true,(293963/1000000)⟩, ⟨areaIndex (3,6,7),true,(151899/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[51, 2, 89, 93, 94, 36],⟨areaIndex (2,5,7),true,(69137/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[52, 3, 90, 94, 18, 88, 51],⟨areaIndex (3,5,7),false,(12779/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[53, 4, 91, 95, 54, 50],⟨areaIndex (4,5,7),false,(635979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[12, 77, 79, 80, 6, 86, 14],⟨areaIndex (3,7,8),true,(136733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 77, 6, 81, 98, 3],⟨areaIndex (2,5,8),true,(15213/125000)⟩⟩, .regular ⟨.polynomial 0,[125, 119, 20],⟨areaIndex (0,1,4),true,(399087/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[126, 116, 20],⟨areaIndex (0,1,8),true,(12657/40000)⟩⟩, .regular ⟨.polynomial 2,[124, 121, 20],⟨areaIndex (0,2,4),true,(174073/250000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 111, 104],⟨areaIndex (1,2,3),true,(2413/8000)⟩⟩, .regular ⟨.polynomial 33,[14, 42, 102],⟨areaIndex (1,2,4),true,(329753/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[113, 109, 10],⟨areaIndex (1,3,9),true,(305869/1000000)⟩⟩, .regular ⟨.polynomial 35,[104, 100, 13],⟨areaIndex (2,4,8),true,(159721/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159721/500000)⟩, ⟨areaIndex (1,3,9),true,(305869/1000000)⟩, ⟨areaIndex (1,2,4),true,(329753/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2413/8000)⟩, ⟨areaIndex (0,2,4),true,(174073/250000)⟩, ⟨areaIndex (0,1,8),true,(12657/40000)⟩,
   ⟨areaIndex (0,1,4),true,(399087/1000000)⟩, ⟨areaIndex (2,5,8),true,(15213/125000)⟩, ⟨areaIndex (3,7,8),true,(136733/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(635979/1000000)⟩, ⟨areaIndex (3,5,7),false,(12779/20000)⟩, ⟨areaIndex (2,5,7),true,(69137/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[94, 8, 85],⟨areaIndex (3,5,7),true,(322733/1000000)⟩⟩, .regular ⟨.polynomial 37,[95, 14, 84],⟨areaIndex (3,5,9),true,(343773/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[91, 16, 87],⟨areaIndex (4,5,7),true,(159721/500000)⟩⟩, .regular ⟨.polynomial 4,[137, 128, 8, 7, 82],⟨areaIndex (0,2,8),true,(392009/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 117, 136, 39, 82],⟨areaIndex (1,4,6),true,(215027/1000000)⟩⟩, .regular ⟨.polynomial 7,[137, 117, 10, 118, 83],⟨areaIndex (1,6,8),true,(132469/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 107, 2, 111, 69],⟨areaIndex (0,2,7),true,(18679/100000)⟩⟩, .regular ⟨.polynomial 10,[113, 108, 112, 14, 70],⟨areaIndex (2,5,7),true,(140003/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 8, 133, 10, 83],⟨areaIndex (1,4,8),true,(44849/250000)⟩⟩, .regular ⟨.polynomial 41,[115, 94, 1, 98, 18],⟨areaIndex (2,5,8),true,(121957/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[139, 122, 132, 40, 6, 123, 88],⟨areaIndex (2,6,8),true,(225573/1000000)⟩⟩, .regular ⟨.polynomial 43,[128, 3, 26, 41, 126, 117, 40],⟨areaIndex (1,4,7),true,(127577/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(127577/1000000)⟩, ⟨areaIndex (2,6,8),true,(225573/1000000)⟩, ⟨areaIndex (2,5,8),true,(121957/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(44849/250000)⟩, ⟨areaIndex (2,5,7),true,(140003/1000000)⟩, ⟨areaIndex (0,2,7),true,(18679/100000)⟩,
   ⟨areaIndex (1,6,8),true,(132469/1000000)⟩, ⟨areaIndex (1,4,6),true,(215027/1000000)⟩, ⟨areaIndex (0,2,8),true,(392009/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(159721/500000)⟩, ⟨areaIndex (3,5,9),true,(343773/1000000)⟩, ⟨areaIndex (3,5,7),true,(322733/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[146, 27, 16, 127, 18, 120, 82],⟨areaIndex (0,3,7),true,(35869/250000)⟩⟩, .regular ⟨.polynomial 44,[123, 97, 112, 113, 119, 25, 42],⟨areaIndex (4,7,9),true,(113397/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[146, 140, 9],⟨areaIndex (0,1,4),true,(401027/1000000)⟩⟩, .regular ⟨.polynomial 19,[147, 137, 9],⟨areaIndex (0,1,8),true,(318469/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[145, 138, 5],⟨areaIndex (0,2,8),true,(411573/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 138, 29],⟨areaIndex (0,3,9),true,(71269/200000)⟩⟩,
   .regular ⟨.polynomial 21,[144, 76, 39],⟨areaIndex (0,4,5),false,(67817/100000)⟩⟩, .regular ⟨.polynomial 22,[36, 7, 124],⟨areaIndex (1,2,4),true,(168101/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 132, 109],⟨areaIndex (1,4,5),true,(230237/500000)⟩⟩, .regular ⟨.polynomial 28,[24],⟨areaIndex (1,2,5),true,(2413/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[100, 135, 146, 154, 7, 1],⟨areaIndex (1,4,6),true,(226207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,8, false⟩,[101, 136, 147, 155, 7, 135],⟨areaIndex (1,6,8),true,(26601/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(26601/200000)⟩, ⟨areaIndex (1,4,6),true,(226207/1000000)⟩, ⟨areaIndex (1,2,5),true,(2413/8000)⟩,
   ⟨areaIndex (1,4,5),true,(230237/500000)⟩, ⟨areaIndex (1,2,4),true,(168101/500000)⟩, ⟨areaIndex (0,4,5),false,(67817/100000)⟩,
   ⟨areaIndex (0,3,9),true,(71269/200000)⟩, ⟨areaIndex (0,2,8),true,(411573/1000000)⟩, ⟨areaIndex (0,1,8),true,(318469/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(401027/1000000)⟩, ⟨areaIndex (4,7,9),true,(113397/1000000)⟩, ⟨areaIndex (0,3,7),true,(35869/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[102, 137, 148, 156, 28, 4, 130],⟨areaIndex (2,4,6),true,(5247/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[103, 138, 149, 157, 18, 42, 17],⟨areaIndex (2,6,7),true,(17589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[104, 139, 150, 158, 13, 141, 25],⟨areaIndex (3,6,7),true,(6663/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[105, 140, 151, 159, 9, 28, 25],⟨areaIndex (3,6,9),true,(13163/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[106, 141, 152, 160, 9, 97],⟨areaIndex (4,5,6),false,(596689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[107, 142, 153, 161, 45, 17, 26],⟨areaIndex (4,6,7),true,(212547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[103, 16, 151, 46, 164, 10, 148],⟨areaIndex (1,2,7),true,(59349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[102, 139, 146, 0, 16, 35, 159],⟨areaIndex (0,4,7),true,(65219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[51, 5, 6, 140, 32, 129, 120],⟨areaIndex (4,7,8),true,(146993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[97, 122, 23, 33, 140, 129, 31],⟨areaIndex (3,8,9),true,(45967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[91, 4, 8, 139, 141, 130, 6],⟨areaIndex (3,7,9),true,(124563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[98, 2, 136, 140, 141, 25],⟨areaIndex (2,5,7),true,(140047/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(140047/1000000)⟩, ⟨areaIndex (3,7,9),true,(124563/1000000)⟩, ⟨areaIndex (3,8,9),true,(45967/250000)⟩,
   ⟨areaIndex (4,7,8),true,(146993/1000000)⟩, ⟨areaIndex (0,4,7),true,(65219/250000)⟩, ⟨areaIndex (1,2,7),true,(59349/500000)⟩,
   ⟨areaIndex (4,6,7),true,(212547/1000000)⟩, ⟨areaIndex (4,5,6),false,(596689/1000000)⟩, ⟨areaIndex (3,6,9),true,(13163/40000)⟩,
   ⟨areaIndex (3,6,7),true,(6663/40000)⟩, ⟨areaIndex (2,6,7),true,(17589/125000)⟩, ⟨areaIndex (2,4,6),true,(5247/10000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[7, 122, 124, 125, 51, 35, 9],⟨areaIndex (3,7,8),true,(146207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[46, 122, 4, 126, 143, 1],⟨areaIndex (2,5,8),true,(121963/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[170, 164, 15],⟨areaIndex (0,1,4),true,(412207/1000000)⟩⟩, .regular ⟨.polynomial 31,[171, 161, 15],⟨areaIndex (0,1,8),true,(63801/200000)⟩⟩,
   .regular ⟨.polynomial 2,[169, 166, 15],⟨areaIndex (0,2,4),true,(7107/10000)⟩⟩, .regular ⟨.polynomial 32,[10, 156, 149],⟨areaIndex (1,2,3),true,(152349/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 30, 147],⟨areaIndex (1,2,4),true,(13571/40000)⟩⟩, .regular ⟨.polynomial 34,[158, 154, 8],⟨areaIndex (1,3,9),true,(310563/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[149, 145, 11],⟨areaIndex (2,4,8),true,(332993/1000000)⟩⟩, .regular ⟨.polynomial 36,[139, 8, 130],⟨areaIndex (3,5,7),true,(332207/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[140, 12, 129],⟨areaIndex (3,5,9),true,(92467/250000)⟩⟩, .regular ⟨.polynomial 38,[136, 14, 132],⟨areaIndex (4,5,7),true,(332993/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(332993/1000000)⟩, ⟨areaIndex (3,5,9),true,(92467/250000)⟩, ⟨areaIndex (3,5,7),true,(332207/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(332993/1000000)⟩, ⟨areaIndex (1,3,9),true,(310563/1000000)⟩, ⟨areaIndex (1,2,4),true,(13571/40000)⟩,
   ⟨areaIndex (1,2,3),true,(152349/500000)⟩, ⟨areaIndex (0,2,4),true,(7107/10000)⟩, ⟨areaIndex (0,1,8),true,(63801/200000)⟩,
   ⟨areaIndex (0,1,4),true,(412207/1000000)⟩, ⟨areaIndex (2,5,8),true,(121963/1000000)⟩, ⟨areaIndex (3,7,8),true,(146207/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[9, 161, 180, 27, 126],⟨areaIndex (1,4,6),true,(114571/500000)⟩⟩, .regular ⟨.polynomial 7,[181, 161, 9, 162, 127],⟨areaIndex (1,6,8),true,(66573/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 151, 33, 155, 113],⟨areaIndex (0,2,7),true,(192621/1000000)⟩⟩, .regular ⟨.polynomial 10,[157, 152, 156, 13, 114],⟨areaIndex (2,5,7),true,(8753/62500)⟩⟩,
   .regular ⟨.polynomial 40,[13, 7, 177, 9, 127],⟨areaIndex (1,4,8),true,(191491/1000000)⟩⟩, .regular ⟨.polynomial 42,[182, 165, 175, 31, 36, 166, 131],⟨areaIndex (2,6,8),true,(236651/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[171, 2, 69, 32, 169, 160, 83],⟨areaIndex (1,4,7),true,(3253/25000)⟩⟩, .regular ⟨.polynomial 16,[189, 70, 14, 170, 16, 163, 125],⟨areaIndex (0,3,7),true,(18347/125000)⟩⟩,
   .regular ⟨.polynomial 44,[166, 140, 155, 156, 162, 21, 85],⟨areaIndex (4,7,9),true,(116989/1000000)⟩⟩, .regular ⟨.polynomial 46,[138, 18, 132],⟨areaIndex (1,2,4),false,(763559/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[190, 184, 9],⟨areaIndex (0,1,4),true,(207571/500000)⟩⟩, .regular ⟨.polynomial 19,[191, 181, 9],⟨areaIndex (0,1,8),true,(159573/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(159573/500000)⟩, ⟨areaIndex (0,1,4),true,(207571/500000)⟩, ⟨areaIndex (1,2,4),false,(763559/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(116989/1000000)⟩, ⟨areaIndex (0,3,7),true,(18347/125000)⟩, ⟨areaIndex (1,4,7),true,(3253/25000)⟩,
   ⟨areaIndex (2,6,8),true,(236651/1000000)⟩, ⟨areaIndex (1,4,8),true,(191491/1000000)⟩, ⟨areaIndex (2,5,7),true,(8753/62500)⟩,
   ⟨areaIndex (0,2,7),true,(192621/1000000)⟩, ⟨areaIndex (1,6,8),true,(66573/500000)⟩, ⟨areaIndex (1,4,6),true,(114571/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[189, 182, 6],⟨areaIndex (0,2,8),true,(422651/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 182, 26],⟨areaIndex (0,3,9),true,(364339/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[188, 120, 33],⟨areaIndex (0,4,5),false,(167969/250000)⟩⟩, .regular ⟨.polynomial 22,[32, 8, 168],⟨areaIndex (1,2,4),true,(170909/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 176, 153],⟨areaIndex (1,4,5),true,(472569/1000000)⟩⟩, .regular ⟨.polynomial 28,[23],⟨areaIndex (1,2,5),true,(152349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[144, 179, 190, 198, 7, 1],⟨areaIndex (1,4,6),true,(233089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,8, false⟩,[145, 180, 191, 199, 7, 179],⟨areaIndex (1,6,8),true,(133183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[146, 181, 192, 200, 27, 4, 174],⟨areaIndex (2,4,6),true,(10623/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[147, 182, 193, 201, 18, 38, 17],⟨areaIndex (2,6,7),true,(71857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[148, 183, 194, 202, 14, 185, 24],⟨areaIndex (3,6,7),true,(169929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[149, 184, 195, 203, 9, 27, 24],⟨areaIndex (3,6,9),true,(68051/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(68051/200000)⟩, ⟨areaIndex (3,6,7),true,(169929/1000000)⟩, ⟨areaIndex (2,6,7),true,(71857/500000)⟩,
   ⟨areaIndex (2,4,6),true,(10623/20000)⟩, ⟨areaIndex (1,6,8),true,(133183/1000000)⟩, ⟨areaIndex (1,4,6),true,(233089/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(152349/500000)⟩, ⟨areaIndex (1,4,5),true,(472569/1000000)⟩, ⟨areaIndex (1,2,4),true,(170909/500000)⟩,
   ⟨areaIndex (0,4,5),false,(167969/250000)⟩, ⟨areaIndex (0,3,9),true,(364339/1000000)⟩, ⟨areaIndex (0,2,8),true,(422651/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[150, 185, 196, 204, 9, 141],⟨areaIndex (4,5,6),false,(595037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[151, 186, 197, 205, 41, 18, 25],⟨areaIndex (4,6,7),true,(108861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[147, 17, 195, 42, 208, 10, 192],⟨areaIndex (1,2,7),true,(119291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[146, 183, 190, 0, 16, 34, 203],⟨areaIndex (0,4,7),true,(264699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[95, 5, 6, 184, 31, 173, 164],⟨areaIndex (4,7,8),true,(9461/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[141, 166, 39, 32, 184, 173, 30],⟨areaIndex (3,8,9),true,(197579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[135, 4, 8, 183, 185, 174, 6],⟨areaIndex (3,7,9),true,(63029/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[6, 165, 167, 168, 94, 33, 8],⟨areaIndex (3,7,8),true,(9271/62500)⟩⟩,
   .regular ⟨.polynomial 0,[212, 206, 13],⟨areaIndex (0,1,4),true,(419089/1000000)⟩⟩, .regular ⟨.polynomial 31,[213, 203, 13],⟨areaIndex (0,1,8),true,(319183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[211, 208, 13],⟨areaIndex (0,2,4),true,(14343/20000)⟩⟩, .regular ⟨.polynomial 32,[8, 198, 191],⟨areaIndex (1,2,3),true,(305291/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(305291/1000000)⟩, ⟨areaIndex (0,2,4),true,(14343/20000)⟩, ⟨areaIndex (0,1,8),true,(319183/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(419089/1000000)⟩, ⟨areaIndex (3,7,8),true,(9271/62500)⟩, ⟨areaIndex (3,7,9),true,(63029/500000)⟩,
   ⟨areaIndex (3,8,9),true,(197579/1000000)⟩, ⟨areaIndex (4,7,8),true,(9461/62500)⟩, ⟨areaIndex (0,4,7),true,(264699/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119291/1000000)⟩, ⟨areaIndex (4,6,7),true,(108861/500000)⟩, ⟨areaIndex (4,5,6),false,(595037/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[9, 29, 189],⟨areaIndex (1,2,4),true,(342411/1000000)⟩⟩, .regular ⟨.polynomial 34,[200, 196, 6],⟨areaIndex (1,3,9),true,(156029/500000)⟩⟩,
   .regular ⟨.polynomial 35,[191, 187, 9],⟨areaIndex (2,4,8),true,(10543/31250)⟩⟩, .regular ⟨.polynomial 36,[181, 7, 172],⟨areaIndex (3,5,7),true,(5224/15625)⟩⟩,
   .regular ⟨.polynomial 37,[182, 10, 171],⟨areaIndex (3,5,9),true,(383579/1000000)⟩⟩, .regular ⟨.polynomial 38,[178, 12, 174],⟨areaIndex (4,5,7),true,(10543/31250)⟩⟩,
   .regular ⟨.polynomial 39,[9, 203, 222, 25, 168],⟨areaIndex (1,4,6),true,(1873/8000)⟩⟩, .regular ⟨.polynomial 7,[223, 203, 9, 204, 169],⟨areaIndex (1,6,8),true,(133193/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 193, 31, 197, 155],⟨areaIndex (0,2,7),true,(19563/100000)⟩⟩, .regular ⟨.polynomial 40,[12, 6, 218, 8, 168],⟨areaIndex (1,4,8),true,(39301/200000)⟩⟩,
   .regular ⟨.polynomial 42,[223, 206, 216, 28, 33, 207, 172],⟨areaIndex (2,6,8),true,(240367/1000000)⟩⟩, .regular ⟨.polynomial 43,[212, 43, 110, 29, 210, 201, 124],⟨areaIndex (1,4,7),true,(4077/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(4077/31250)⟩, ⟨areaIndex (2,6,8),true,(240367/1000000)⟩, ⟨areaIndex (1,4,8),true,(39301/200000)⟩,
   ⟨areaIndex (0,2,7),true,(19563/100000)⟩, ⟨areaIndex (1,6,8),true,(133193/1000000)⟩, ⟨areaIndex (1,4,6),true,(1873/8000)⟩,
   ⟨areaIndex (4,5,7),true,(10543/31250)⟩, ⟨areaIndex (3,5,9),true,(383579/1000000)⟩, ⟨areaIndex (3,5,7),true,(5224/15625)⟩,
   ⟨areaIndex (2,4,8),true,(10543/31250)⟩, ⟨areaIndex (1,3,9),true,(156029/500000)⟩, ⟨areaIndex (1,2,4),true,(342411/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[230, 111, 13, 211, 15, 204, 38],⟨areaIndex (0,3,7),true,(150769/1000000)⟩⟩, .regular ⟨.polynomial 44,[207, 181, 196, 197, 203, 18, 126],⟨areaIndex (4,7,9),true,(29533/250000)⟩⟩,
   .regular ⟨.polynomial 46,[179, 17, 173],⟨areaIndex (1,2,4),false,(756677/1000000)⟩⟩, .regular ⟨.polynomial 18,[231, 225, 8],⟨areaIndex (0,1,4),true,(3361/8000)⟩⟩,
   .regular ⟨.polynomial 19,[232, 222, 8],⟨areaIndex (0,1,8),true,(319193/1000000)⟩⟩, .regular ⟨.polynomial 45,[230, 223, 6],⟨areaIndex (0,2,8),true,(426367/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 223, 23],⟨areaIndex (0,3,9),true,(369827/1000000)⟩⟩, .regular ⟨.polynomial 21,[229, 161, 30],⟨areaIndex (0,4,5),false,(41889/62500)⟩⟩,
   .regular ⟨.polynomial 22,[29, 8, 209],⟨areaIndex (1,2,4),true,(68551/200000)⟩⟩, .regular ⟨.polynomial 23,[11, 217, 194],⟨areaIndex (1,4,5),true,(477583/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22],⟨areaIndex (1,2,5),true,(305291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[185, 220, 231, 239, 7, 1],⟨areaIndex (1,4,6),true,(117857/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(117857/500000)⟩, ⟨areaIndex (1,2,5),true,(305291/1000000)⟩, ⟨areaIndex (1,4,5),true,(477583/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(68551/200000)⟩, ⟨areaIndex (0,4,5),false,(41889/62500)⟩, ⟨areaIndex (0,3,9),true,(369827/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(426367/1000000)⟩, ⟨areaIndex (0,1,8),true,(319193/1000000)⟩, ⟨areaIndex (0,1,4),true,(3361/8000)⟩,
   ⟨areaIndex (1,2,4),false,(756677/1000000)⟩, ⟨areaIndex (4,7,9),true,(29533/250000)⟩, ⟨areaIndex (0,3,7),true,(150769/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,1,8, false⟩,[186, 221, 232, 240, 7, 220],⟨areaIndex (1,6,8),true,(33299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[187, 222, 233, 241, 26, 4, 215],⟨areaIndex (2,4,6),true,(66661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[188, 223, 234, 242, 17, 35, 58],⟨areaIndex (2,6,7),true,(28957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[189, 224, 235, 243, 14, 226, 23],⟨areaIndex (3,6,7),true,(171537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[190, 225, 236, 244, 9, 26, 23],⟨areaIndex (3,6,9),true,(173003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[191, 226, 237, 245, 9, 182],⟨areaIndex (4,5,6),false,(594603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[192, 227, 238, 246, 38, 18, 24],⟨areaIndex (4,6,7),true,(5501/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[188, 17, 236, 39, 249, 10, 233],⟨areaIndex (1,2,7),true,(11939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[187, 224, 231, 0, 16, 33, 244],⟨areaIndex (0,4,7),true,(266231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[136, 5, 6, 225, 30, 214, 205],⟨areaIndex (4,7,8),true,(30601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[182, 207, 80, 31, 225, 214, 29],⟨areaIndex (3,8,9),true,(204203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[176, 4, 8, 224, 226, 215, 6],⟨areaIndex (3,7,9),true,(126827/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126827/1000000)⟩, ⟨areaIndex (3,8,9),true,(204203/1000000)⟩, ⟨areaIndex (4,7,8),true,(30601/200000)⟩,
   ⟨areaIndex (0,4,7),true,(266231/1000000)⟩, ⟨areaIndex (1,2,7),true,(11939/100000)⟩, ⟨areaIndex (4,6,7),true,(5501/25000)⟩,
   ⟨areaIndex (4,5,6),false,(594603/1000000)⟩, ⟨areaIndex (3,6,9),true,(173003/500000)⟩, ⟨areaIndex (3,6,7),true,(171537/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(28957/200000)⟩, ⟨areaIndex (2,4,6),true,(66661/125000)⟩, ⟨areaIndex (1,6,8),true,(33299/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[6, 206, 208, 209, 135, 32, 8],⟨areaIndex (3,7,8),true,(29791/200000)⟩⟩, .regular ⟨.polynomial 0,[253, 247, 13],⟨areaIndex (0,1,4),true,(210857/500000)⟩⟩,
   .regular ⟨.polynomial 31,[254, 244, 13],⟨areaIndex (0,1,8),true,(79799/250000)⟩⟩, .regular ⟨.polynomial 2,[252, 249, 13],⟨areaIndex (0,2,4),true,(89911/125000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 239, 232],⟨areaIndex (1,2,3),true,(30539/100000)⟩⟩, .regular ⟨.polynomial 33,[9, 29, 230],⟨areaIndex (1,2,4),true,(171427/500000)⟩⟩,
   .regular ⟨.polynomial 35,[231, 227, 8],⟨areaIndex (2,4,8),true,(67801/200000)⟩⟩, .regular ⟨.polynomial 36,[221, 6, 212],⟨areaIndex (3,5,7),true,(66991/200000)⟩⟩,
   .regular ⟨.polynomial 37,[222, 9, 211],⟨areaIndex (3,5,9),true,(390203/1000000)⟩⟩, .regular ⟨.polynomial 38,[218, 11, 214],⟨areaIndex (4,5,7),true,(67801/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 243, 262, 24, 208],⟨areaIndex (1,4,6),true,(236131/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 232, 29, 236, 194],⟨areaIndex (0,2,7),true,(98317/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98317/500000)⟩, ⟨areaIndex (1,4,6),true,(236131/1000000)⟩, ⟨areaIndex (4,5,7),true,(67801/200000)⟩,
   ⟨areaIndex (3,5,9),true,(390203/1000000)⟩, ⟨areaIndex (3,5,7),true,(66991/200000)⟩, ⟨areaIndex (2,4,8),true,(67801/200000)⟩,
   ⟨areaIndex (1,2,4),true,(171427/500000)⟩, ⟨areaIndex (1,2,3),true,(30539/100000)⟩, ⟨areaIndex (0,2,4),true,(89911/125000)⟩,
   ⟨areaIndex (0,1,8),true,(79799/250000)⟩, ⟨areaIndex (0,1,4),true,(210857/500000)⟩, ⟨areaIndex (3,7,8),true,(29791/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[10, 5, 257, 6, 207],⟨areaIndex (1,4,8),true,(3099/15625)⟩⟩, .regular ⟨.polynomial 47,[10, 222, 258, 245, 201],⟨areaIndex (0,5,8),true,(48923/500000)⟩⟩,
   .regular ⟨.polynomial 42,[263, 246, 256, 27, 32, 247, 212],⟨areaIndex (2,6,8),true,(120749/500000)⟩⟩, .regular ⟨.polynomial 43,[252, 83, 150, 28, 250, 241, 164],⟨areaIndex (1,4,7),true,(130531/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[270, 151, 12, 251, 14, 244, 37],⟨areaIndex (0,3,7),true,(6109/40000)⟩⟩, .regular ⟨.polynomial 48,[271, 39, 11, 258, 15, 237, 212],⟨areaIndex (1,7,9),true,(46559/500000)⟩⟩,
   .regular ⟨.polynomial 44,[248, 222, 237, 238, 244, 18, 167],⟨areaIndex (4,7,9),true,(118721/1000000)⟩⟩, .regular ⟨.polynomial 46,[220, 17, 214],⟨areaIndex (1,2,4),false,(188513/250000)⟩⟩,
   .regular ⟨.polynomial 18,[272, 266, 9],⟨areaIndex (0,1,4),true,(422131/1000000)⟩⟩, .regular ⟨.polynomial 45,[270, 263, 6],⟨areaIndex (0,2,8),true,(213749/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 263, 22],⟨areaIndex (0,3,9),true,(46569/125000)⟩⟩, .regular ⟨.polynomial 21,[269, 201, 29],⟨areaIndex (0,4,5),false,(66979/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(66979/100000)⟩, ⟨areaIndex (0,3,9),true,(46569/125000)⟩, ⟨areaIndex (0,2,8),true,(213749/500000)⟩,
   ⟨areaIndex (0,1,4),true,(422131/1000000)⟩, ⟨areaIndex (1,2,4),false,(188513/250000)⟩, ⟨areaIndex (4,7,9),true,(118721/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(46559/500000)⟩, ⟨areaIndex (0,3,7),true,(6109/40000)⟩, ⟨areaIndex (1,4,7),true,(130531/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(120749/500000)⟩, ⟨areaIndex (0,5,8),true,(48923/500000)⟩, ⟨areaIndex (1,4,8),true,(3099/15625)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[269, 10, 233],⟨areaIndex (0,4,5),true,(141923/500000)⟩⟩, .regular ⟨.polynomial 22,[29, 9, 250],⟨areaIndex (1,2,4),true,(342921/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[261, 8, 26],⟨areaIndex (1,3,9),true,(62589/200000)⟩⟩, .regular ⟨.polynomial 23,[14, 259, 236],⟨areaIndex (1,4,5),true,(239707/500000)⟩⟩,
   .regular ⟨.polynomial 28,[23],⟨areaIndex (1,2,5),true,(30539/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[227, 262, 273, 281, 8, 1],⟨areaIndex (1,4,6),true,(236721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[228, 263, 274, 282, 26, 4, 256],⟨areaIndex (2,4,6),true,(533929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[229, 264, 275, 283, 19, 35, 99],⟨areaIndex (2,6,7),true,(18137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[230, 265, 276, 284, 15, 267, 24],⟨areaIndex (3,6,7),true,(172213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[231, 266, 277, 285, 10, 6, 24],⟨areaIndex (3,6,9),true,(174441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[232, 267, 278, 286, 10, 223],⟨areaIndex (4,5,6),false,(594489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[233, 268, 279, 287, 38, 19, 25],⟨areaIndex (4,6,7),true,(220901/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(220901/1000000)⟩, ⟨areaIndex (4,5,6),false,(594489/1000000)⟩, ⟨areaIndex (3,6,9),true,(174441/500000)⟩,
   ⟨areaIndex (3,6,7),true,(172213/1000000)⟩, ⟨areaIndex (2,6,7),true,(18137/125000)⟩, ⟨areaIndex (2,4,6),true,(533929/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(236721/1000000)⟩, ⟨areaIndex (1,2,5),true,(30539/100000)⟩, ⟨areaIndex (1,4,5),true,(239707/500000)⟩,
   ⟨areaIndex (1,3,9),true,(62589/200000)⟩, ⟨areaIndex (1,2,4),true,(342921/1000000)⟩, ⟨areaIndex (0,4,5),true,(141923/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[229, 17, 277, 39, 290, 10, 274],⟨areaIndex (1,2,7),true,(119407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[228, 265, 272, 0, 16, 33, 285],⟨areaIndex (0,4,7),true,(133393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[227, 247, 270, 25, 273, 173, 30],⟨areaIndex (3,7,8),true,(74637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[178, 6, 7, 267, 32, 256, 247],⟨areaIndex (4,7,8),true,(153643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[224, 249, 122, 33, 267, 256, 31],⟨areaIndex (3,8,9),true,(207287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[218, 5, 9, 266, 268, 257, 7],⟨areaIndex (3,7,9),true,(127211/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[294, 288, 12],⟨areaIndex (0,1,4),true,(422721/1000000)⟩⟩, .regular ⟨.polynomial 2,[292, 289, 12],⟨areaIndex (0,2,4),true,(719929/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 279, 272],⟨areaIndex (1,2,3),true,(305407/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 29, 270],⟨areaIndex (1,2,4),true,(171469/500000)⟩⟩,
   .regular ⟨.polynomial 35,[271, 267, 6],⟨areaIndex (2,4,8),true,(339643/1000000)⟩⟩, .regular ⟨.polynomial 36,[261, 8, 252],⟨areaIndex (3,5,7),true,(167637/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(167637/500000)⟩, ⟨areaIndex (2,4,8),true,(339643/1000000)⟩, ⟨areaIndex (1,2,4),true,(171469/500000)⟩,
   ⟨areaIndex (1,2,3),true,(305407/1000000)⟩, ⟨areaIndex (0,2,4),true,(719929/1000000)⟩, ⟨areaIndex (0,1,4),true,(422721/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127211/1000000)⟩, ⟨areaIndex (3,8,9),true,(207287/1000000)⟩, ⟨areaIndex (4,7,8),true,(153643/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(74637/500000)⟩, ⟨areaIndex (0,4,7),true,(133393/500000)⟩, ⟨areaIndex (1,2,7),true,(119407/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[262, 7, 251],⟨areaIndex (3,5,9),true,(393287/1000000)⟩⟩, .regular ⟨.polynomial 38,[258, 9, 254],⟨areaIndex (4,5,7),true,(339643/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 283, 302, 22, 248],⟨areaIndex (1,4,6),true,(59219/250000)⟩⟩, .regular ⟨.polynomial 8,[7, 272, 29, 276, 234],⟨areaIndex (0,2,7),true,(196939/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 5, 297, 6, 247],⟨areaIndex (1,4,8),true,(99519/500000)⟩⟩, .regular ⟨.polynomial 42,[302, 285, 295, 24, 31, 286, 251],⟨areaIndex (2,6,8),true,(241821/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[291, 122, 189, 25, 289, 280, 203],⟨areaIndex (1,4,7),true,(65271/500000)⟩⟩, .regular ⟨.polynomial 16,[309, 190, 11, 290, 12, 283, 35],⟨areaIndex (0,3,7),true,(7673/50000)⟩⟩,
   .regular ⟨.polynomial 48,[310, 37, 10, 297, 13, 276, 251],⟨areaIndex (1,7,9),true,(18659/200000)⟩⟩, .regular ⟨.polynomial 44,[287, 261, 276, 277, 283, 15, 206],⟨areaIndex (4,7,9),true,(23803/200000)⟩⟩,
   .regular ⟨.polynomial 46,[259, 15, 253],⟨areaIndex (1,2,4),false,(150609/200000)⟩⟩, .regular ⟨.polynomial 18,[311, 305, 8],⟨areaIndex (0,1,4),true,(105719/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(105719/250000)⟩, ⟨areaIndex (1,2,4),false,(150609/200000)⟩, ⟨areaIndex (4,7,9),true,(23803/200000)⟩,
   ⟨areaIndex (1,7,9),true,(18659/200000)⟩, ⟨areaIndex (0,3,7),true,(7673/50000)⟩, ⟨areaIndex (1,4,7),true,(65271/500000)⟩,
   ⟨areaIndex (2,6,8),true,(241821/1000000)⟩, ⟨areaIndex (1,4,8),true,(99519/500000)⟩, ⟨areaIndex (0,2,7),true,(196939/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(59219/250000)⟩, ⟨areaIndex (4,5,7),true,(339643/1000000)⟩, ⟨areaIndex (3,5,9),true,(393287/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[309, 302, 6],⟨areaIndex (0,2,8),true,(427821/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 302, 19],⟨areaIndex (0,3,9),true,(373671/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[308, 240, 27],⟨areaIndex (0,4,5),false,(167419/250000)⟩⟩, .regular ⟨.polynomial 22,[26, 8, 288],⟨areaIndex (1,2,4),true,(342949/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[299, 7, 22],⟨areaIndex (1,3,9),true,(156753/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 297, 274],⟨areaIndex (1,4,5),true,(120029/250000)⟩⟩,
   .regular ⟨.polynomial 28,[21],⟨areaIndex (1,2,5),true,(305407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[265, 300, 311, 319, 7, 1],⟨areaIndex (1,4,6),true,(237101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[266, 301, 312, 320, 24, 4, 294],⟨areaIndex (2,4,6),true,(53411/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[267, 302, 313, 321, 17, 32, 137],⟨areaIndex (2,6,7),true,(4537/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[268, 303, 314, 322, 14, 305, 22],⟨areaIndex (3,6,7),true,(172489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[269, 304, 315, 323, 9, 6, 22],⟨areaIndex (3,6,9),true,(87563/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(87563/250000)⟩, ⟨areaIndex (3,6,7),true,(172489/1000000)⟩, ⟨areaIndex (2,6,7),true,(4537/31250)⟩,
   ⟨areaIndex (2,4,6),true,(53411/100000)⟩, ⟨areaIndex (1,4,6),true,(237101/1000000)⟩, ⟨areaIndex (1,2,5),true,(305407/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(120029/250000)⟩, ⟨areaIndex (1,3,9),true,(156753/500000)⟩, ⟨areaIndex (1,2,4),true,(342949/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(167419/250000)⟩, ⟨areaIndex (0,3,9),true,(373671/1000000)⟩, ⟨areaIndex (0,2,8),true,(427821/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[270, 305, 316, 324, 9, 261],⟨areaIndex (4,5,6),false,(594459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[271, 306, 317, 325, 35, 18, 23],⟨areaIndex (4,6,7),true,(11061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[267, 16, 315, 36, 328, 10, 312],⟨areaIndex (1,2,7),true,(11941/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[266, 303, 310, 0, 15, 31, 323],⟨areaIndex (0,4,7),true,(66743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[265, 285, 308, 23, 311, 211, 28],⟨areaIndex (3,7,8),true,(74769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[216, 6, 7, 305, 30, 294, 285],⟨areaIndex (4,7,8),true,(153897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[262, 287, 160, 31, 305, 294, 29],⟨areaIndex (3,8,9),true,(20869/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[256, 5, 9, 304, 306, 295, 7],⟨areaIndex (3,7,9),true,(25479/200000)⟩⟩,
   .regular ⟨.polynomial 0,[332, 326, 12],⟨areaIndex (0,1,4),true,(423101/1000000)⟩⟩, .regular ⟨.polynomial 2,[330, 327, 12],⟨areaIndex (0,2,4),true,(72011/100000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 317, 310],⟨areaIndex (1,2,3),true,(30541/100000)⟩⟩, .regular ⟨.polynomial 33,[8, 28, 308],⟨areaIndex (1,2,4),true,(42869/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(42869/125000)⟩, ⟨areaIndex (1,2,3),true,(30541/100000)⟩, ⟨areaIndex (0,2,4),true,(72011/100000)⟩,
   ⟨areaIndex (0,1,4),true,(423101/1000000)⟩, ⟨areaIndex (3,7,9),true,(25479/200000)⟩, ⟨areaIndex (3,8,9),true,(20869/100000)⟩,
   ⟨areaIndex (4,7,8),true,(153897/1000000)⟩, ⟨areaIndex (3,7,8),true,(74769/500000)⟩, ⟨areaIndex (0,4,7),true,(66743/250000)⟩,
   ⟨areaIndex (1,2,7),true,(11941/100000)⟩, ⟨areaIndex (4,6,7),true,(11061/50000)⟩, ⟨areaIndex (4,5,6),false,(594459/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[309, 305, 6],⟨areaIndex (2,4,8),true,(339897/1000000)⟩⟩, .regular ⟨.polynomial 36,[299, 8, 290],⟨areaIndex (3,5,7),true,(167769/500000)⟩⟩,
   .regular ⟨.polynomial 37,[300, 7, 289],⟨areaIndex (3,5,9),true,(39469/100000)⟩⟩, .regular ⟨.polynomial 38,[296, 9, 292],⟨areaIndex (4,5,7),true,(339897/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 321, 340, 22, 286],⟨areaIndex (1,4,6),true,(5929/25000)⟩⟩, .regular ⟨.polynomial 8,[7, 310, 28, 314, 272],⟨areaIndex (0,2,7),true,(7881/40000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 5, 335, 6, 285],⟨areaIndex (1,4,8),true,(199307/1000000)⟩⟩, .regular ⟨.polynomial 42,[340, 323, 333, 24, 30, 324, 289],⟨areaIndex (2,6,8),true,(24191/100000)⟩⟩,
   .regular ⟨.polynomial 43,[329, 160, 227, 25, 327, 318, 241],⟨areaIndex (1,4,7),true,(8159/62500)⟩⟩, .regular ⟨.polynomial 16,[347, 228, 11, 328, 12, 321, 34],⟨areaIndex (0,3,7),true,(30747/200000)⟩⟩,
   .regular ⟨.polynomial 48,[348, 36, 10, 335, 13, 314, 289],⟨areaIndex (1,7,9),true,(11671/125000)⟩⟩, .regular ⟨.polynomial 44,[325, 299, 314, 315, 321, 15, 244],⟨areaIndex (4,7,9),true,(23831/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(23831/200000)⟩, ⟨areaIndex (1,7,9),true,(11671/125000)⟩, ⟨areaIndex (0,3,7),true,(30747/200000)⟩,
   ⟨areaIndex (1,4,7),true,(8159/62500)⟩, ⟨areaIndex (2,6,8),true,(24191/100000)⟩, ⟨areaIndex (1,4,8),true,(199307/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7881/40000)⟩, ⟨areaIndex (1,4,6),true,(5929/25000)⟩, ⟨areaIndex (4,5,7),true,(339897/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(39469/100000)⟩, ⟨areaIndex (3,5,7),true,(167769/500000)⟩, ⟨areaIndex (2,4,8),true,(339897/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[297, 15, 291],⟨areaIndex (1,2,4),false,(150533/200000)⟩⟩, .regular ⟨.polynomial 18,[349, 343, 8],⟨areaIndex (0,1,4),true,(10579/25000)⟩⟩,
   .regular ⟨.polynomial 45,[347, 340, 6],⟨areaIndex (0,2,8),true,(42791/100000)⟩⟩, .regular ⟨.polynomial 20,[5, 340, 19],⟨areaIndex (0,3,9),true,(37413/100000)⟩⟩,
   .regular ⟨.polynomial 21,[346, 278, 27],⟨areaIndex (0,4,5),false,(334823/500000)⟩⟩, .regular ⟨.polynomial 22,[26, 8, 326],⟨areaIndex (1,2,4),true,(171477/500000)⟩⟩,
   .regular ⟨.polynomial 50,[337, 7, 22],⟨areaIndex (1,3,9),true,(313763/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 335, 312],⟨areaIndex (1,4,5),true,(96077/200000)⟩⟩,
   .regular ⟨.polynomial 28,[21],⟨areaIndex (1,2,5),true,(30541/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[303, 338, 349, 357, 7, 1],⟨areaIndex (1,4,6),true,(237247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[304, 339, 350, 358, 24, 4, 332],⟨areaIndex (2,4,6),true,(6677/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[305, 340, 351, 359, 17, 32, 175],⟨areaIndex (2,6,7),true,(18151/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(18151/125000)⟩, ⟨areaIndex (2,4,6),true,(6677/12500)⟩, ⟨areaIndex (1,4,6),true,(237247/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(30541/100000)⟩, ⟨areaIndex (1,4,5),true,(96077/200000)⟩, ⟨areaIndex (1,3,9),true,(313763/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(171477/500000)⟩, ⟨areaIndex (0,4,5),false,(334823/500000)⟩, ⟨areaIndex (0,3,9),true,(37413/100000)⟩,
   ⟨areaIndex (0,2,8),true,(42791/100000)⟩, ⟨areaIndex (0,1,4),true,(10579/25000)⟩, ⟨areaIndex (1,2,4),false,(150533/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[306, 341, 352, 360, 14, 343, 22],⟨areaIndex (3,6,7),true,(172631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[307, 342, 353, 361, 9, 6, 22],⟨areaIndex (3,6,9),true,(350863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[308, 343, 354, 362, 9, 299],⟨areaIndex (4,5,6),false,(594451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[309, 344, 355, 363, 35, 18, 23],⟨areaIndex (4,6,7),true,(27667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[305, 16, 353, 36, 366, 10, 350],⟨areaIndex (1,2,7),true,(119411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[304, 341, 348, 0, 15, 31, 361],⟨areaIndex (0,4,7),true,(133517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[303, 323, 346, 23, 349, 249, 28],⟨areaIndex (3,7,8),true,(18709/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[254, 6, 7, 343, 30, 332, 323],⟨areaIndex (4,7,8),true,(15401/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[300, 325, 198, 31, 343, 332, 29],⟨areaIndex (3,8,9),true,(104659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[294, 5, 9, 342, 344, 333, 7],⟨areaIndex (3,7,9),true,(31869/250000)⟩⟩,
   .regular ⟨.polynomial 0,[370, 364, 12],⟨areaIndex (0,1,4),true,(423247/1000000)⟩⟩, .regular ⟨.polynomial 2,[368, 365, 12],⟨areaIndex (0,2,4),true,(4501/6250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(4501/6250)⟩, ⟨areaIndex (0,1,4),true,(423247/1000000)⟩, ⟨areaIndex (3,7,9),true,(31869/250000)⟩,
   ⟨areaIndex (3,8,9),true,(104659/500000)⟩, ⟨areaIndex (4,7,8),true,(15401/100000)⟩, ⟨areaIndex (3,7,8),true,(18709/125000)⟩,
   ⟨areaIndex (0,4,7),true,(133517/500000)⟩, ⟨areaIndex (1,2,7),true,(119411/1000000)⟩, ⟨areaIndex (4,6,7),true,(27667/125000)⟩,
   ⟨areaIndex (4,5,6),false,(594451/1000000)⟩, ⟨areaIndex (3,6,9),true,(350863/1000000)⟩, ⟨areaIndex (3,6,7),true,(172631/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[7, 355, 348],⟨areaIndex (1,2,3),true,(305411/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 28, 346],⟨areaIndex (1,2,4),true,(68591/200000)⟩⟩,
   .regular ⟨.polynomial 35,[347, 343, 6],⟨areaIndex (2,4,8),true,(34001/100000)⟩⟩, .regular ⟨.polynomial 36,[337, 8, 328],⟨areaIndex (3,5,7),true,(41959/125000)⟩⟩,
   .regular ⟨.polynomial 37,[338, 7, 327],⟨areaIndex (3,5,9),true,(197659/500000)⟩⟩, .regular ⟨.polynomial 38,[334, 9, 330],⟨areaIndex (4,5,7),true,(34001/100000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 359, 378, 22, 324],⟨areaIndex (1,4,6),true,(237269/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 348, 28, 352, 310],⟨areaIndex (0,2,7),true,(197049/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 5, 373, 6, 323],⟨areaIndex (1,4,8),true,(99709/500000)⟩⟩, .regular ⟨.polynomial 42,[378, 361, 371, 24, 30, 362, 327],⟨areaIndex (2,6,8),true,(120967/500000)⟩⟩,
   .regular ⟨.polynomial 16,[384, 265, 10, 365, 11, 358, 33],⟨areaIndex (0,3,7),true,(38459/250000)⟩⟩, .regular ⟨.polynomial 48,[385, 35, 9, 372, 12, 351, 326],⟨areaIndex (1,7,9),true,(46699/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(46699/500000)⟩, ⟨areaIndex (0,3,7),true,(38459/250000)⟩, ⟨areaIndex (2,6,8),true,(120967/500000)⟩,
   ⟨areaIndex (1,4,8),true,(99709/500000)⟩, ⟨areaIndex (0,2,7),true,(197049/1000000)⟩, ⟨areaIndex (1,4,6),true,(237269/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(34001/100000)⟩, ⟨areaIndex (3,5,9),true,(197659/500000)⟩, ⟨areaIndex (3,5,7),true,(41959/125000)⟩,
   ⟨areaIndex (2,4,8),true,(34001/100000)⟩, ⟨areaIndex (1,2,4),true,(68591/200000)⟩, ⟨areaIndex (1,2,3),true,(305411/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[362, 336, 351, 352, 358, 14, 281],⟨areaIndex (4,7,9),true,(119217/1000000)⟩⟩, .regular ⟨.polynomial 46,[334, 14, 328],⟨areaIndex (1,2,4),false,(752519/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[386, 380, 7],⟨areaIndex (0,1,4),true,(423269/1000000)⟩⟩, .regular ⟨.polynomial 45,[384, 377, 5],⟨areaIndex (0,2,8),true,(213967/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 377, 18],⟨areaIndex (0,3,9),true,(46789/125000)⟩⟩, .regular ⟨.polynomial 21,[383, 315, 26],⟨areaIndex (0,4,5),false,(334819/500000)⟩⟩,
   .regular ⟨.polynomial 50,[373, 6, 20],⟨areaIndex (1,3,9),true,(156937/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 371, 348],⟨areaIndex (1,4,5),true,(30031/62500)⟩⟩,
   .regular ⟨.polynomial 28,[19],⟨areaIndex (1,2,5),true,(305411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, false⟩,[339, 374, 385, 393, 395, 0],⟨areaIndex (1,2,6),true,(26153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[340, 375, 386, 394, 7, 2],⟨areaIndex (1,4,6),true,(29663/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[341, 376, 387, 395, 23, 21, 369],⟨areaIndex (2,4,6),true,(267087/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(267087/500000)⟩, ⟨areaIndex (1,4,6),true,(29663/125000)⟩, ⟨areaIndex (1,2,6),true,(26153/250000)⟩,
   ⟨areaIndex (1,2,5),true,(305411/1000000)⟩, ⟨areaIndex (1,4,5),true,(30031/62500)⟩, ⟨areaIndex (1,3,9),true,(156937/500000)⟩,
   ⟨areaIndex (0,4,5),false,(334819/500000)⟩, ⟨areaIndex (0,3,9),true,(46789/125000)⟩, ⟨areaIndex (0,2,8),true,(213967/500000)⟩,
   ⟨areaIndex (0,1,4),true,(423269/1000000)⟩, ⟨areaIndex (1,2,4),false,(752519/1000000)⟩, ⟨areaIndex (4,7,9),true,(119217/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[342, 377, 388, 396, 16, 31, 212],⟨areaIndex (2,6,7),true,(29043/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[343, 378, 389, 397, 14, 380, 21],⟨areaIndex (3,6,7),true,(172693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[344, 379, 390, 398, 9, 7, 21],⟨areaIndex (3,6,9),true,(43891/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[345, 380, 391, 399, 9, 336],⟨areaIndex (4,5,6),false,(594449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[346, 381, 392, 400, 34, 55, 22],⟨areaIndex (4,6,7),true,(110691/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[340, 377, 384, 36, 14, 29, 397],⟨areaIndex (0,4,7),true,(53411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[339, 359, 382, 21, 385, 285, 26],⟨areaIndex (3,7,8),true,(149733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[290, 5, 6, 379, 28, 368, 359],⟨areaIndex (4,7,8),true,(7703/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[336, 361, 234, 29, 379, 368, 27],⟨areaIndex (3,8,9),true,(209599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[330, 4, 8, 378, 380, 369, 6],⟨areaIndex (3,7,9),true,(15939/125000)⟩⟩,
   .regular ⟨.polynomial 0,[406, 400, 11],⟨areaIndex (0,1,4),true,(52913/125000)⟩⟩, .regular ⟨.polynomial 2,[404, 401, 11],⟨areaIndex (0,2,4),true,(360087/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(360087/500000)⟩, ⟨areaIndex (0,1,4),true,(52913/125000)⟩, ⟨areaIndex (3,7,9),true,(15939/125000)⟩,
   ⟨areaIndex (3,8,9),true,(209599/1000000)⟩, ⟨areaIndex (4,7,8),true,(7703/50000)⟩, ⟨areaIndex (3,7,8),true,(149733/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(53411/200000)⟩, ⟨areaIndex (4,6,7),true,(110691/500000)⟩, ⟨areaIndex (4,5,6),false,(594449/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(43891/125000)⟩, ⟨areaIndex (3,6,7),true,(172693/1000000)⟩, ⟨areaIndex (2,6,7),true,(29043/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[381, 377, 4],⟨areaIndex (2,4,8),true,(17003/50000)⟩⟩, .regular ⟨.polynomial 36,[371, 6, 362],⟨areaIndex (3,5,7),true,(335733/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[372, 5, 361],⟨areaIndex (3,5,9),true,(395599/1000000)⟩⟩, .regular ⟨.polynomial 38,[368, 7, 364],⟨areaIndex (4,5,7),true,(17003/50000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 393, 412, 20, 358],⟨areaIndex (1,4,6),true,(237313/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 382, 25, 386, 344],⟨areaIndex (0,2,7),true,(39411/200000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 5, 407, 40, 357],⟨areaIndex (1,4,8),true,(24933/125000)⟩⟩, .regular ⟨.polynomial 42,[412, 395, 405, 22, 27, 396, 361],⟨areaIndex (2,6,8),true,(241941/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[418, 299, 8, 399, 9, 392, 30],⟨areaIndex (0,3,7),true,(1231/8000)⟩⟩, .regular ⟨.polynomial 48,[419, 32, 43, 406, 10, 385, 360],⟨areaIndex (1,7,9),true,(93411/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[396, 370, 385, 386, 392, 12, 315],⟨areaIndex (4,7,9),true,(23849/200000)⟩⟩, .regular ⟨.polynomial 46,[368, 12, 362],⟨areaIndex (1,2,4),false,(376231/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(376231/500000)⟩, ⟨areaIndex (4,7,9),true,(23849/200000)⟩, ⟨areaIndex (1,7,9),true,(93411/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(1231/8000)⟩, ⟨areaIndex (2,6,8),true,(241941/1000000)⟩, ⟨areaIndex (1,4,8),true,(24933/125000)⟩,
   ⟨areaIndex (0,2,7),true,(39411/200000)⟩, ⟨areaIndex (1,4,6),true,(237313/1000000)⟩, ⟨areaIndex (4,5,7),true,(17003/50000)⟩,
   ⟨areaIndex (3,5,9),true,(395599/1000000)⟩, ⟨areaIndex (3,5,7),true,(335733/1000000)⟩, ⟨areaIndex (2,4,8),true,(17003/50000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 18,[420, 414, 7],⟨areaIndex (0,1,4),true,(423313/1000000)⟩⟩, .regular ⟨.polynomial 45,[418, 411, 5],⟨areaIndex (0,2,8),true,(427941/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 411, 16],⟨areaIndex (0,3,9),true,(374387/1000000)⟩⟩, .regular ⟨.polynomial 21,[417, 349, 23],⟨areaIndex (0,4,5),false,(167409/250000)⟩⟩,
   .regular ⟨.polynomial 50,[407, 6, 18],⟨areaIndex (1,3,9),true,(313923/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 405, 382],⟨areaIndex (1,4,5),true,(240271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[372, 407, 418, 426, 5, 0],⟨areaIndex (1,4,6),true,(14833/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[373, 408, 419, 427, 19, 53, 401],⟨areaIndex (2,4,6),true,(534177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[374, 409, 420, 428, 14, 63, 244],⟨areaIndex (2,6,7),true,(2269/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[375, 410, 421, 429, 12, 412, 19],⟨areaIndex (3,6,7),true,(172719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[376, 411, 422, 430, 7, 5, 19],⟨areaIndex (3,6,9),true,(70249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[377, 412, 423, 431, 29, 86, 19],⟨areaIndex (4,6,7),true,(221401/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(221401/1000000)⟩, ⟨areaIndex (3,6,9),true,(70249/200000)⟩, ⟨areaIndex (3,6,7),true,(172719/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(2269/15625)⟩, ⟨areaIndex (2,4,6),true,(534177/1000000)⟩, ⟨areaIndex (1,4,6),true,(14833/62500)⟩,
   ⟨areaIndex (1,4,5),true,(240271/500000)⟩, ⟨areaIndex (1,3,9),true,(313923/1000000)⟩, ⟨areaIndex (0,4,5),false,(167409/250000)⟩,
   ⟨areaIndex (0,3,9),true,(374387/1000000)⟩, ⟨areaIndex (0,2,8),true,(427941/1000000)⟩, ⟨areaIndex (0,1,4),true,(423313/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[369, 389, 412, 17, 415, 315, 22],⟨areaIndex (3,7,8),true,(149759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[320, 3, 4, 409, 24, 398, 389],⟨areaIndex (4,7,8),true,(77041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[367, 1, 403, 410, 41, 418, 414],⟨areaIndex (1,5,7),true,(283739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[367, 392, 265, 26, 410, 399, 24],⟨areaIndex (3,8,9),true,(52431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[361, 4, 7, 409, 411, 400, 5],⟨areaIndex (3,7,9),true,(127527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[368, 3, 406, 410, 439, 16, 182],⟨areaIndex (0,1,7),true,(47129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[369, 4, 407, 411, 30, 16],⟨areaIndex (0,2,7),true,(197057/1000000)⟩⟩, .regular ⟨.polynomial 0,[439, 433, 12],⟨areaIndex (0,1,4),true,(13229/31250)⟩⟩,
   .regular ⟨.polynomial 2,[437, 434, 12],⟨areaIndex (0,2,4),true,(720177/1000000)⟩⟩, .regular ⟨.polynomial 35,[414, 410, 7],⟨areaIndex (2,4,8),true,(170041/500000)⟩⟩,
   .regular ⟨.polynomial 36,[404, 9, 395],⟨areaIndex (3,5,7),true,(335759/1000000)⟩⟩, .regular ⟨.polynomial 37,[405, 7, 394],⟨areaIndex (3,5,9),true,(98931/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(98931/250000)⟩, ⟨areaIndex (3,5,7),true,(335759/1000000)⟩, ⟨areaIndex (2,4,8),true,(170041/500000)⟩,
   ⟨areaIndex (0,2,4),true,(720177/1000000)⟩, ⟨areaIndex (0,1,4),true,(13229/31250)⟩, ⟨areaIndex (0,2,7),true,(197057/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(47129/250000)⟩, ⟨areaIndex (3,7,9),true,(127527/1000000)⟩, ⟨areaIndex (3,8,9),true,(52431/250000)⟩,
   ⟨areaIndex (1,5,7),true,(283739/1000000)⟩, ⟨areaIndex (4,7,8),true,(77041/500000)⟩, ⟨areaIndex (3,7,8),true,(149759/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[4, 425, 444, 18, 390],⟨areaIndex (1,4,6),true,(59333/250000)⟩⟩, .regular ⟨.polynomial 51,[52, 439, 426, 4, 51, 168, 392],⟨areaIndex (2,5,6),true,(214129/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[448, 329, 5, 429, 6, 422, 26],⟨areaIndex (0,3,7),true,(15389/100000)⟩⟩, .regular ⟨.polynomial 48,[449, 28, 73, 436, 7, 415, 390],⟨areaIndex (1,7,9),true,(11677/125000)⟩⟩,
   .regular ⟨.polynomial 18,[448, 442, 3],⟨areaIndex (0,1,4),true,(105833/250000)⟩⟩, .regular ⟨.polynomial 20,[2, 438, 12],⟨areaIndex (0,3,9),true,(374417/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[433, 2, 13],⟨areaIndex (1,3,9),true,(313943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[397, 432, 443, 451, 12, 86, 267],⟨areaIndex (2,6,7),true,(145217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[398, 433, 444, 452, 5, 435, 9],⟨areaIndex (3,6,7),true,(17273/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[399, 434, 445, 453, 3, 2, 9],⟨areaIndex (3,6,9),true,(70259/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[30, 411, 188, 447, 16, 109, 19],⟨areaIndex (1,7,8),true,(159871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[342, 2, 3, 431, 13, 420, 411],⟨areaIndex (4,7,8),true,(154091/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(154091/1000000)⟩, ⟨areaIndex (1,7,8),true,(159871/1000000)⟩, ⟨areaIndex (3,6,9),true,(70259/200000)⟩,
   ⟨areaIndex (3,6,7),true,(17273/100000)⟩, ⟨areaIndex (2,6,7),true,(145217/1000000)⟩, ⟨areaIndex (1,3,9),true,(313943/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(374417/1000000)⟩, ⟨areaIndex (0,1,4),true,(105833/250000)⟩, ⟨areaIndex (1,7,9),true,(11677/125000)⟩,
   ⟨areaIndex (0,3,7),true,(15389/100000)⟩, ⟨areaIndex (2,5,6),true,(214129/1000000)⟩, ⟨areaIndex (1,4,6),true,(59333/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[387, 0, 425, 429, 458, 7, 201],⟨areaIndex (0,1,7),true,(188519/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(188519/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105833/250000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(188519/1000000)⟩, ⟨areaIndex (0,1,8),true,(79799/250000)⟩,
   ⟨areaIndex (0,2,4),true,(720177/1000000)⟩, ⟨areaIndex (0,2,7),true,(197057/1000000)⟩, ⟨areaIndex (0,3,9),true,(374417/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(168187/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(305411/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(68591/200000)⟩, ⟨areaIndex (1,2,6),true,(26153/250000)⟩, ⟨areaIndex (1,2,7),true,(119411/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(313943/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(159871/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(170041/500000)⟩, ⟨areaIndex (2,5,6),true,(214129/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(12779/20000)⟩, ⟨areaIndex (3,6,9),true,(70259/200000)⟩, ⟨areaIndex (4,5,6),true,(280813/1000000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmppStage0
