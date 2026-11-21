module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(1)), ((422/3125),(29941/50000)), ((143937/1000000),(150561/250000)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((27467/200000),(679461/2000000)), ((640433/1000000),(223557/250000)), ((77867/100000),(1)), ((119863/1000000),(63819/125000))]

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
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (0,6,8) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(201784436739/250000000000)⟩, ⟨areaIndex (3,5,9),false,(80772069/100000000)⟩, ⟨areaIndex (2,5,9),false,(86650709123/125000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(941706019/1000000000)⟩, ⟨areaIndex (1,8,9),false,(39796005311/50000000000)⟩,
   ⟨areaIndex (1,5,8),false,(16427546423/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(154873/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(1446766981053/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(574173/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(900755828821/2000000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(736291/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(72094447113/200000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(736291/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(89281/250000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (201784436739/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80772069/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (86650709123/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941706019/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (39796005311/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (16427546423/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (154873/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1446766981053/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (574173/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (900755828821/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (72094447113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (89281/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 1 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 1 3 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 1 2 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,4,6)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,5,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,6) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,6) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (4,5,6) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 1 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 8 1 2 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,6,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 69, 65],⟨areaIndex (2,3,6),false,(658493/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 23],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[73, 67, 71, 69, 17],⟨areaIndex (0,4,6),true,(5847/62500)⟩⟩, .regular ⟨.polynomial 3,[57, 51, 56, 52, 11],⟨areaIndex (1,7,8),true,(22061/200000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 34, 72, 41, 2],⟨areaIndex (0,2,7),true,(130091/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 38, 45, 44, 9],⟨areaIndex (2,4,9),true,(51811/500000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 24, 53, 31, 7],⟨areaIndex (1,5,8),true,(82341/500000)⟩⟩, .regular ⟨.polynomial 6,[62, 25, 54, 32, 13],⟨areaIndex (3,5,9),true,(404859/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 8, 60, 26, 55],⟨areaIndex (4,5,8),false,(289113/1000000)⟩⟩, .regular ⟨.polynomial 8,[53, 27, 42, 34, 10],⟨areaIndex (2,5,8),true,(116899/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[63, 30, 6, 35, 16],⟨areaIndex (3,7,8),true,(66629/500000)⟩⟩, .regular ⟨.polynomial 10,[48, 64, 41, 67, 47, 65, 20],⟨areaIndex (4,7,8),true,(108617/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(108617/1000000)⟩, ⟨areaIndex (3,7,8),true,(66629/500000)⟩, ⟨areaIndex (2,5,8),true,(116899/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(289113/1000000)⟩, ⟨areaIndex (3,5,9),true,(404859/1000000)⟩, ⟨areaIndex (1,5,8),true,(82341/500000)⟩,
   ⟨areaIndex (2,4,9),true,(51811/500000)⟩, ⟨areaIndex (0,2,7),true,(130091/1000000)⟩, ⟨areaIndex (1,7,8),true,(22061/200000)⟩,
   ⟨areaIndex (0,4,6),true,(5847/62500)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (2,3,6),false,(658493/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[5, 41, 30, 70, 59, 42, 17],⟨areaIndex (2,5,7),true,(139/1250)⟩⟩, .regular ⟨.polynomial 12,[88, 33, 67, 76, 86, 38, 19],⟨areaIndex (0,3,7),true,(131623/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[86, 34, 80, 44, 84, 3, 18],⟨areaIndex (0,7,8),true,(71643/500000)⟩⟩, .regular ⟨.polynomial 14,[74, 32, 62, 45, 72, 35, 17],⟨areaIndex (1,7,8),true,(143013/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[90, 13, 67],⟨areaIndex (0,1,4),true,(4368/15625)⟩⟩, .regular ⟨.polynomial 16,[3, 78, 41],⟨areaIndex (0,3,9),true,(317623/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 65, 36],⟨areaIndex (1,8,9),true,(458449/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 49, 7],⟨areaIndex (2,4,8),true,(294617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 49, 39],⟨areaIndex (2,5,9),true,(743/2500)⟩⟩, .regular ⟨.polynomial 20,[46, 10, 41],⟨areaIndex (3,5,7),true,(159629/500000)⟩⟩,
   .regular ⟨.polynomial 21,[44, 10, 42],⟨areaIndex (4,5,7),true,(294617/1000000)⟩⟩, .support 22 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [6, 39] ⟨areaIndex (0,4,7),true,(34963/200000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(34963/200000)⟩, ⟨areaIndex (4,5,7),true,(294617/1000000)⟩, ⟨areaIndex (3,5,7),true,(159629/500000)⟩,
   ⟨areaIndex (2,5,9),true,(743/2500)⟩, ⟨areaIndex (2,4,8),true,(294617/1000000)⟩, ⟨areaIndex (1,8,9),true,(458449/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(317623/1000000)⟩, ⟨areaIndex (0,1,4),true,(4368/15625)⟩, ⟨areaIndex (1,7,8),true,(143013/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(71643/500000)⟩, ⟨areaIndex (0,3,7),true,(131623/1000000)⟩, ⟨areaIndex (2,5,7),true,(139/1250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[40, 68, 90, 94, 89, 5, 52],⟨areaIndex (4,6,8),true,(115203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[40, 63, 2, 21, 8, 66, 52],⟨areaIndex (3,7,9),true,(14587/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[40, 58, 89, 96, 94, 72, 54],⟨areaIndex (3,4,6),true,(6519/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 1, 89, 14, 104, 88, 85],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[39, 46, 90, 14, 96, 56, 55],⟨areaIndex (3,4,7),true,(100507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[39, 72, 84, 1, 13, 101, 97],⟨areaIndex (0,4,7),true,(244291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[40, 73, 85, 2, 82, 69, 3],⟨areaIndex (4,6,7),true,(119797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[39, 55, 82, 83, 86, 2, 10],⟨areaIndex (3,6,7),true,(5883/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[38, 50, 79, 17, 89, 60, 59],⟨areaIndex (3,4,7),true,(101177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 59, 24, 75, 9],⟨areaIndex (2,3,8),false,(697101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 60, 25, 76, 80, 38],⟨areaIndex (2,4,8),false,(662299/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(662299/1000000)⟩, ⟨areaIndex (2,3,8),false,(697101/1000000)⟩, ⟨areaIndex (3,4,7),true,(101177/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(5883/50000)⟩, ⟨areaIndex (4,6,7),true,(119797/1000000)⟩, ⟨areaIndex (0,4,7),true,(244291/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(100507/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,4,6),true,(6519/62500)⟩,
   ⟨areaIndex (3,7,9),true,(14587/125000)⟩, ⟨areaIndex (4,6,8),true,(115203/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[11, 61, 26, 77, 76, 28],⟨areaIndex (3,8,9),true,(210571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[36, 4, 69, 79, 17, 64, 11],⟨areaIndex (4,7,8),true,(413/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 27, 68, 80, 82, 28],⟨areaIndex (2,5,7),true,(113823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[42, 16, 0, 76, 79, 65, 31],⟨areaIndex (3,7,9),true,(62949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 2, 70, 77, 79, 30],⟨areaIndex (2,5,7),true,(56933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[5, 3, 71, 78, 44, 32],⟨areaIndex (4,5,7),false,(674593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[43, 60, 5, 67, 87, 45, 36],⟨areaIndex (2,4,8),false,(163251/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[44, 61, 6, 68, 87, 22],⟨areaIndex (2,5,8),true,(59497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 64, 6, 66, 82, 79, 76],⟨areaIndex (2,6,8),true,(59321/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 99, 87],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 25,[88, 78, 13],⟨areaIndex (2,3,6),true,(15183/50000)⟩⟩, .regular ⟨.polynomial 26,[84, 79, 15],⟨areaIndex (2,4,6),true,(305797/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(305797/1000000)⟩, ⟨areaIndex (2,3,6),true,(15183/50000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩,
   ⟨areaIndex (2,6,8),true,(59321/500000)⟩, ⟨areaIndex (2,5,8),true,(59497/500000)⟩, ⟨areaIndex (2,4,8),false,(163251/250000)⟩,
   ⟨areaIndex (4,5,7),false,(674593/1000000)⟩, ⟨areaIndex (2,5,7),true,(56933/500000)⟩, ⟨areaIndex (3,7,9),true,(62949/500000)⟩,
   ⟨areaIndex (2,5,7),true,(113823/1000000)⟩, ⟨areaIndex (4,7,8),true,(413/3125)⟩, ⟨areaIndex (3,8,9),true,(210571/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[85, 78, 10],⟨areaIndex (2,4,8),true,(3977/12500)⟩⟩, .regular ⟨.polynomial 28,[8, 78, 68],⟨areaIndex (2,5,9),true,(149933/500000)⟩⟩,
   .regular ⟨.polynomial 29,[72, 24, 71],⟨areaIndex (4,5,6),true,(301203/1000000)⟩⟩, .regular ⟨.polynomial 30,[73, 13, 71],⟨areaIndex (4,5,7),true,(3977/12500)⟩⟩,
   .regular ⟨.polynomial 5,[97, 2, 92, 91, 27],⟨areaIndex (2,4,9),true,(13789/125000)⟩⟩, .regular ⟨.polynomial 31,[92, 83, 90, 9, 10],⟨areaIndex (2,5,7),true,(23157/200000)⟩⟩,
   .regular ⟨.polynomial 8,[98, 72, 4, 79, 55],⟨areaIndex (2,5,8),true,(119301/1000000)⟩⟩, .regular ⟨.polynomial 9,[108, 75, 39, 80, 61],⟨areaIndex (3,7,8),true,(142517/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[109, 74, 37, 81, 62],⟨areaIndex (3,8,9),true,(57951/250000)⟩⟩, .regular ⟨.polynomial 33,[113, 3, 23, 116, 111, 96, 32],⟨areaIndex (1,4,7),true,(7693/62500)⟩⟩,
   .regular ⟨.polynomial 34,[12, 78, 113, 88, 117, 2, 33],⟨areaIndex (1,7,8),true,(37549/250000)⟩⟩, .regular ⟨.polynomial 35,[104, 78, 87, 88, 98, 19, 34],⟨areaIndex (4,7,9),true,(11801/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(11801/100000)⟩, ⟨areaIndex (1,7,8),true,(37549/250000)⟩, ⟨areaIndex (1,4,7),true,(7693/62500)⟩,
   ⟨areaIndex (3,8,9),true,(57951/250000)⟩, ⟨areaIndex (3,7,8),true,(142517/1000000)⟩, ⟨areaIndex (2,5,8),true,(119301/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(23157/200000)⟩, ⟨areaIndex (2,4,9),true,(13789/125000)⟩, ⟨areaIndex (4,5,7),true,(3977/12500)⟩,
   ⟨areaIndex (4,5,6),true,(301203/1000000)⟩, ⟨areaIndex (2,5,9),true,(149933/500000)⟩, ⟨areaIndex (2,4,8),true,(3977/12500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[31, 2, 97],⟨areaIndex (1,2,4),true,(331063/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 90, 80],⟨areaIndex (2,5,9),true,(60357/200000)⟩⟩,
   .regular ⟨.polynomial 20,[87, 6, 82],⟨areaIndex (3,5,7),true,(328517/1000000)⟩⟩, .regular ⟨.polynomial 37,[88, 6, 81],⟨areaIndex (3,5,9),true,(104451/250000)⟩⟩,
   .regular ⟨.polynomial 38,[18],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[80, 18, 130, 134, 129, 16, 92],⟨areaIndex (4,6,8),true,(23559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[79, 21, 128, 135, 133, 111, 93],⟨areaIndex (3,4,6),true,(2663/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 7, 128, 36, 143, 6, 124],⟨areaIndex (1,2,7),true,(23631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[77, 110, 122, 0, 119, 20, 1],⟨areaIndex (4,6,7),true,(123817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[76, 18, 119, 120, 123, 35, 6],⟨areaIndex (3,6,7),true,(118707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[69, 0, 102, 112, 21, 97, 4],⟨areaIndex (4,7,8),true,(137091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[74, 19, 17, 108, 111, 97, 7],⟨areaIndex (3,7,9),true,(3977/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(3977/31250)⟩, ⟨areaIndex (4,7,8),true,(137091/1000000)⟩, ⟨areaIndex (3,6,7),true,(118707/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(123817/1000000)⟩, ⟨areaIndex (1,2,7),true,(23631/200000)⟩, ⟨areaIndex (3,4,6),true,(2663/25000)⟩,
   ⟨areaIndex (4,6,8),true,(23559/200000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (3,5,9),true,(104451/250000)⟩,
   ⟨areaIndex (3,5,7),true,(328517/1000000)⟩, ⟨areaIndex (2,5,9),true,(60357/200000)⟩, ⟨areaIndex (1,2,4),true,(331063/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[29, 1, 102, 109, 111, 17],⟨areaIndex (2,5,7),true,(115829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[30, 2, 103, 110, 76, 64],⟨areaIndex (4,5,7),false,(335823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[75, 92, 17, 99, 119, 77, 21],⟨areaIndex (2,4,8),false,(326117/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[76, 93, 18, 100, 119, 13],⟨areaIndex (2,5,8),true,(59761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 96, 5, 98, 28, 111, 108],⟨areaIndex (2,6,8),true,(24493/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 19, 114],⟨areaIndex (1,2,4),true,(334243/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[115, 110, 9],⟨areaIndex (2,4,6),true,(309817/1000000)⟩⟩, .regular ⟨.polynomial 27,[116, 109, 8],⟨areaIndex (2,4,8),true,(323091/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 109, 99],⟨areaIndex (2,5,9),true,(301829/1000000)⟩⟩, .regular ⟨.polynomial 29,[103, 15, 102],⟨areaIndex (4,5,6),true,(60759/200000)⟩⟩,
   .regular ⟨.polynomial 30,[104, 11, 102],⟨areaIndex (4,5,7),true,(323091/1000000)⟩⟩, .regular ⟨.polynomial 40,[128, 10, 127, 120, 86],⟨areaIndex (2,3,7),true,(5827/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(5827/62500)⟩, ⟨areaIndex (4,5,7),true,(323091/1000000)⟩, ⟨areaIndex (4,5,6),true,(60759/200000)⟩,
   ⟨areaIndex (2,5,9),true,(301829/1000000)⟩, ⟨areaIndex (2,4,8),true,(323091/1000000)⟩, ⟨areaIndex (2,4,6),true,(309817/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(334243/1000000)⟩, ⟨areaIndex (2,6,8),true,(24493/200000)⟩, ⟨areaIndex (2,5,8),true,(59761/500000)⟩,
   ⟨areaIndex (2,4,8),false,(326117/500000)⟩, ⟨areaIndex (4,5,7),false,(335823/500000)⟩, ⟨areaIndex (2,5,7),true,(115829/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[129, 3, 124, 123, 59],⟨areaIndex (2,4,9),true,(13821/125000)⟩⟩, .regular ⟨.polynomial 31,[124, 115, 122, 9, 10],⟨areaIndex (2,5,7),true,(115997/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[130, 104, 5, 111, 87],⟨areaIndex (2,5,8),true,(119527/1000000)⟩⟩, .regular ⟨.polynomial 9,[140, 107, 28, 112, 93],⟨areaIndex (3,7,8),true,(2891/20000)⟩⟩,
   .regular ⟨.polynomial 33,[144, 2, 54, 23, 142, 127, 63],⟨areaIndex (1,4,7),true,(62789/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 109, 141, 119, 24, 18, 92],⟨areaIndex (1,7,8),true,(6211/40000)⟩⟩,
   .regular ⟨.polynomial 35,[135, 109, 118, 119, 129, 18, 65],⟨areaIndex (4,7,9),true,(23811/200000)⟩⟩, .regular ⟨.polynomial 42,[23, 145, 7],⟨areaIndex (1,2,3),true,(304387/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 3, 129],⟨areaIndex (1,2,4),true,(336733/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 125, 23],⟨areaIndex (2,3,6),true,(304939/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 123, 113],⟨areaIndex (2,5,9),true,(301997/1000000)⟩⟩, .regular ⟨.polynomial 20,[120, 7, 115],⟨areaIndex (3,5,7),true,(6611/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6611/20000)⟩, ⟨areaIndex (2,5,9),true,(301997/1000000)⟩, ⟨areaIndex (2,3,6),true,(304939/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(336733/1000000)⟩, ⟨areaIndex (1,2,3),true,(304387/1000000)⟩, ⟨areaIndex (4,7,9),true,(23811/200000)⟩,
   ⟨areaIndex (1,7,8),true,(6211/40000)⟩, ⟨areaIndex (1,4,7),true,(62789/500000)⟩, ⟨areaIndex (3,7,8),true,(2891/20000)⟩,
   ⟨areaIndex (2,5,8),true,(119527/1000000)⟩, ⟨areaIndex (2,5,7),true,(115997/1000000)⟩, ⟨areaIndex (2,4,9),true,(13821/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[4],⟨areaIndex (1,2,5),true,(304387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[112, 3, 162, 166, 161, 17, 124],⟨areaIndex (4,6,8),true,(59169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[111, 21, 160, 167, 165, 143, 125],⟨areaIndex (3,4,6),true,(2137/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[110, 8, 160, 68, 175, 6, 156],⟨areaIndex (1,2,7),true,(59377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[109, 16, 154, 0, 83, 171, 167],⟨areaIndex (0,4,7),true,(61083/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[110, 17, 155, 1, 152, 22, 2],⟨areaIndex (4,6,7),true,(15553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[109, 20, 152, 153, 156, 68, 6],⟨areaIndex (3,6,7),true,(59461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[102, 0, 135, 19, 23, 130, 5],⟨areaIndex (4,7,8),true,(138141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[107, 21, 18, 141, 149, 148],⟨areaIndex (2,3,7),true,(18651/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[30, 1, 135, 142, 144, 18],⟨areaIndex (2,5,7),true,(57999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[31, 2, 136, 143, 109, 97],⟨areaIndex (4,5,7),false,(671399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[108, 125, 50, 132, 152, 110, 22],⟨areaIndex (2,4,8),false,(163051/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(163051/250000)⟩, ⟨areaIndex (4,5,7),false,(671399/1000000)⟩, ⟨areaIndex (2,5,7),true,(57999/500000)⟩,
   ⟨areaIndex (2,3,7),true,(18651/200000)⟩, ⟨areaIndex (4,7,8),true,(138141/1000000)⟩, ⟨areaIndex (3,6,7),true,(59461/500000)⟩,
   ⟨areaIndex (4,6,7),true,(15553/125000)⟩, ⟨areaIndex (0,4,7),true,(61083/250000)⟩, ⟨areaIndex (1,2,7),true,(59377/500000)⟩,
   ⟨areaIndex (3,4,6),true,(2137/20000)⟩, ⟨areaIndex (4,6,8),true,(59169/500000)⟩, ⟨areaIndex (1,2,5),true,(304387/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[109, 126, 51, 133, 152, 13],⟨areaIndex (2,5,8),true,(119547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 129, 5, 131, 30, 144, 141],⟨areaIndex (2,6,8),true,(15379/125000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 164, 5],⟨areaIndex (1,2,3),true,(305009/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 22, 148],⟨areaIndex (1,2,4),true,(84333/250000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 144, 9],⟨areaIndex (2,3,6),true,(305177/1000000)⟩⟩, .regular ⟨.polynomial 26,[150, 145, 11],⟨areaIndex (2,4,6),true,(38803/125000)⟩⟩,
   .regular ⟨.polynomial 27,[151, 144, 10],⟨areaIndex (2,4,8),true,(324141/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 144, 134],⟨areaIndex (2,5,9),true,(150999/500000)⟩⟩,
   .regular ⟨.polynomial 29,[138, 18, 137],⟨areaIndex (4,5,6),true,(152169/500000)⟩⟩, .regular ⟨.polynomial 30,[139, 13, 137],⟨areaIndex (4,5,7),true,(324141/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[163, 2, 158, 157, 93],⟨areaIndex (2,4,9),true,(11059/100000)⟩⟩, .regular ⟨.polynomial 31,[158, 149, 156, 10, 11],⟨areaIndex (2,5,7),true,(58003/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(58003/500000)⟩, ⟨areaIndex (2,4,9),true,(11059/100000)⟩, ⟨areaIndex (4,5,7),true,(324141/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(152169/500000)⟩, ⟨areaIndex (2,5,9),true,(150999/500000)⟩, ⟨areaIndex (2,4,8),true,(324141/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(38803/125000)⟩, ⟨areaIndex (2,3,6),true,(305177/1000000)⟩, ⟨areaIndex (1,2,4),true,(84333/250000)⟩,
   ⟨areaIndex (1,2,3),true,(305009/1000000)⟩, ⟨areaIndex (2,6,8),true,(15379/125000)⟩, ⟨areaIndex (2,5,8),true,(119547/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[173, 140, 30, 145, 126],⟨areaIndex (3,7,8),true,(145987/1000000)⟩⟩, .regular ⟨.polynomial 33,[177, 1, 87, 24, 175, 160, 96],⟨areaIndex (1,4,7),true,(3149/25000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 142, 174, 152, 25, 18, 125],⟨areaIndex (1,7,8),true,(78247/500000)⟩⟩, .regular ⟨.polynomial 36,[23, 1, 160],⟨areaIndex (1,2,4),true,(168857/500000)⟩⟩,
   .regular ⟨.polynomial 20,[149, 3, 144],⟨areaIndex (3,5,7),true,(331987/1000000)⟩⟩, .regular ⟨.polynomial 38,[14],⟨areaIndex (1,2,5),true,(305009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[141, 13, 191, 195, 190, 11, 153],⟨areaIndex (4,6,8),true,(59227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[140, 17, 189, 196, 194, 172, 154],⟨areaIndex (3,4,6),true,(106899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[139, 37, 189, 27, 204, 4, 185],⟨areaIndex (1,2,7),true,(118857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[138, 24, 183, 0, 112, 200, 196],⟨areaIndex (0,4,7),true,(15271/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[139, 25, 184, 1, 181, 16, 2],⟨areaIndex (4,6,7),true,(31129/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[138, 14, 181, 182, 185, 97, 6],⟨areaIndex (3,6,7),true,(59537/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(59537/500000)⟩, ⟨areaIndex (4,6,7),true,(31129/250000)⟩, ⟨areaIndex (0,4,7),true,(15271/62500)⟩,
   ⟨areaIndex (1,2,7),true,(118857/1000000)⟩, ⟨areaIndex (3,4,6),true,(106899/1000000)⟩, ⟨areaIndex (4,6,8),true,(59227/500000)⟩,
   ⟨areaIndex (1,2,5),true,(305009/1000000)⟩, ⟨areaIndex (3,5,7),true,(331987/1000000)⟩, ⟨areaIndex (1,2,4),true,(168857/500000)⟩,
   ⟨areaIndex (1,7,8),true,(78247/500000)⟩, ⟨areaIndex (1,4,7),true,(3149/25000)⟩, ⟨areaIndex (3,7,8),true,(145987/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[131, 0, 164, 27, 17, 159, 5],⟨areaIndex (4,7,8),true,(138401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[136, 15, 13, 170, 178, 177],⟨areaIndex (2,3,7),true,(11657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[26, 1, 164, 171, 137, 125],⟨areaIndex (4,5,7),false,(671389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[136, 153, 78, 160, 180, 138, 16],⟨areaIndex (2,4,8),false,(326101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 156, 3, 158, 22, 171, 168],⟨areaIndex (2,6,8),true,(123117/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 191, 3],⟨areaIndex (1,2,3),true,(305113/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 170, 6],⟨areaIndex (2,3,6),true,(30533/100000)⟩⟩, .regular ⟨.polynomial 26,[176, 171, 8],⟨areaIndex (2,4,6),true,(77629/250000)⟩⟩,
   .regular ⟨.polynomial 27,[177, 170, 7],⟨areaIndex (2,4,8),true,(324401/1000000)⟩⟩, .regular ⟨.polynomial 29,[163, 14, 162],⟨areaIndex (4,5,6),true,(152227/500000)⟩⟩,
   .regular ⟨.polynomial 9,[195, 162, 19, 167, 148],⟨areaIndex (3,7,8),true,(146333/1000000)⟩⟩, .regular ⟨.polynomial 33,[199, 23, 109, 17, 197, 182, 118],⟨areaIndex (1,4,7),true,(126029/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(126029/1000000)⟩, ⟨areaIndex (3,7,8),true,(146333/1000000)⟩, ⟨areaIndex (4,5,6),true,(152227/500000)⟩,
   ⟨areaIndex (2,4,8),true,(324401/1000000)⟩, ⟨areaIndex (2,4,6),true,(77629/250000)⟩, ⟨areaIndex (2,3,6),true,(30533/100000)⟩,
   ⟨areaIndex (1,2,3),true,(305113/1000000)⟩, ⟨areaIndex (2,6,8),true,(123117/1000000)⟩, ⟨areaIndex (2,4,8),false,(326101/500000)⟩,
   ⟨areaIndex (4,5,7),false,(671389/1000000)⟩, ⟨areaIndex (2,3,7),true,(11657/125000)⟩, ⟨areaIndex (4,7,8),true,(138401/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[15, 0, 181],⟨areaIndex (1,2,4),true,(168943/500000)⟩⟩, .regular ⟨.polynomial 20,[170, 2, 165],⟨areaIndex (3,5,7),true,(332333/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8],⟨areaIndex (1,2,5),true,(305113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[162, 8, 212, 216, 211, 6, 174],⟨areaIndex (4,6,8),true,(118483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[161, 11, 210, 217, 215, 193, 175],⟨areaIndex (3,4,6),true,(53453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[160, 58, 210, 19, 225, 4, 206],⟨areaIndex (1,2,7),true,(951/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[159, 16, 204, 0, 133, 221, 217],⟨areaIndex (0,4,7),true,(244337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[160, 17, 205, 1, 202, 11, 2],⟨areaIndex (4,6,7),true,(12453/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[159, 10, 202, 203, 206, 118, 6],⟨areaIndex (3,6,7),true,(11911/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[152, 0, 185, 19, 12, 180, 5],⟨areaIndex (4,7,8),true,(27693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[18, 0, 184, 191, 157, 145],⟨areaIndex (4,5,7),false,(167847/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[0, 175, 1, 177, 15, 190, 187],⟨areaIndex (2,6,8),true,(12313/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(12313/100000)⟩, ⟨areaIndex (4,5,7),false,(167847/250000)⟩, ⟨areaIndex (4,7,8),true,(27693/200000)⟩,
   ⟨areaIndex (3,6,7),true,(11911/100000)⟩, ⟨areaIndex (4,6,7),true,(12453/100000)⟩, ⟨areaIndex (0,4,7),true,(244337/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(951/8000)⟩, ⟨areaIndex (3,4,6),true,(53453/500000)⟩, ⟨areaIndex (4,6,8),true,(118483/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(305113/1000000)⟩, ⟨areaIndex (3,5,7),true,(332333/1000000)⟩, ⟨areaIndex (1,2,4),true,(168943/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[193, 188, 4],⟨areaIndex (2,4,6),true,(31053/100000)⟩⟩, .regular ⟨.polynomial 33,[213, 37, 123, 10, 211, 196, 132],⟨areaIndex (1,4,7),true,(126041/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 0, 195],⟨areaIndex (1,2,4),true,(84479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[172, 3, 221, 228, 226, 204, 186],⟨areaIndex (3,4,6),true,(26727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[171, 69, 221, 9, 236, 1, 217],⟨areaIndex (1,2,7),true,(118879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[170, 27, 215, 0, 212, 4, 1],⟨areaIndex (4,6,7),true,(31133/250000)⟩⟩,
   .regular ⟨.polynomial 26,[199, 194, 0],⟨areaIndex (2,4,6),true,(77633/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(77633/250000)⟩, ⟨areaIndex (4,6,7),true,(31133/250000)⟩, ⟨areaIndex (1,2,7),true,(118879/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(26727/250000)⟩, ⟨areaIndex (1,2,4),true,(84479/250000)⟩, ⟨areaIndex (1,4,7),true,(126041/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(31053/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(77633/250000)⟩,
   ⟨areaIndex (3,5,9),true,(104451/250000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpStage0
