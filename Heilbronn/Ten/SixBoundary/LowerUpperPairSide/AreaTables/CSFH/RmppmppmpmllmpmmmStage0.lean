module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmmStage0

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
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,8) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(80772069/100000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(373183/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(39796005311/50000000000)⟩, ⟨areaIndex (1,5,8),false,(16427546423/50000000000)⟩, ⟨areaIndex (1,4,9),false,(415920876857/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(255303780749/500000000000)⟩, ⟨areaIndex (1,2,8),false,(86726926137/125000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(154873/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,2),false,(147094425147/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(574173/2000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(900755828821/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(736291/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(279/1000)⟩,
   ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(49854112913/500000000000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(244696219251/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(72094447113/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(736291/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(89281/250000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(84079123143/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80772069/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (373183/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (415920876857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (255303780749/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (86726926137/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (147094425147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (574173/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (900755828821/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) true true
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (49854112913/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (244696219251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (72094447113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (89281/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (84079123143/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 6

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,6,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 9 2 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 3 4 6

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 1 3 6 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 1 4 6 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 1 4 6 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 1 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 0 1 2 4

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,3,4,6)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,6,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,6,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,6,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,3,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,5,7) 6

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,7,8) 6

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 4 3 6 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 7 1 3 4 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,6,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (4,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 8 1 3 4 6

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,3,4)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,4,5,6)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 50, 36],⟨areaIndex (1,2,7),false,(201941/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 57, 52],⟨areaIndex (3,4,6),false,(5072/15625)⟩⟩,
   .regular ⟨.polynomial 2,[7, 53, 47],⟨areaIndex (4,6,9),false,(322921/500000)⟩⟩, .regular ⟨.polynomial 3,[78, 46, 73, 62, 11],⟨areaIndex (0,1,9),true,(10549/100000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 55, 64, 60, 11],⟨areaIndex (1,2,6),true,(88609/500000)⟩⟩, .regular ⟨.polynomial 5,[62, 56, 61, 57, 12],⟨areaIndex (1,5,6),true,(223241/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 54, 59, 57, 13],⟨areaIndex (1,6,9),true,(88609/500000)⟩⟩, .regular ⟨.polynomial 7,[58, 50, 56, 0, 12],⟨areaIndex (1,6,8),true,(98831/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 68, 24, 10, 23],⟨areaIndex (1,2,3),true,(2109/5000)⟩⟩, .regular ⟨.polynomial 9,[69, 47, 68, 51, 20],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 46, 78, 60, 20],⟨areaIndex (0,4,7),true,(16857/62500)⟩⟩, .regular ⟨.polynomial 11,[84, 46, 75, 71, 26],⟨areaIndex (1,4,8),true,(31993/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(31993/250000)⟩, ⟨areaIndex (0,4,7),true,(16857/62500)⟩, ⟨areaIndex (2,4,9),true,(108869/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2109/5000)⟩, ⟨areaIndex (1,6,8),true,(98831/1000000)⟩, ⟨areaIndex (1,6,9),true,(88609/500000)⟩,
   ⟨areaIndex (1,5,6),true,(223241/1000000)⟩, ⟨areaIndex (1,2,6),true,(88609/500000)⟩, ⟨areaIndex (0,1,9),true,(10549/100000)⟩,
   ⟨areaIndex (4,6,9),false,(322921/500000)⟩, ⟨areaIndex (3,4,6),false,(5072/15625)⟩, ⟨areaIndex (1,2,7),false,(201941/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 2, 60, 48, 22],⟨areaIndex (4,7,9),true,(122333/1000000)⟩⟩, .regular ⟨.polynomial 13,[70, 32, 60, 39, 13],⟨areaIndex (1,5,8),true,(82341/500000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 33, 47, 40, 14],⟨areaIndex (2,5,8),true,(116899/1000000)⟩⟩, .regular ⟨.polynomial 15,[65, 46, 59, 51, 14],⟨areaIndex (4,7,8),true,(16061/125000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 37, 60, 42, 20],⟨areaIndex (3,7,8),true,(181009/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 36, 60, 43, 21],⟨areaIndex (3,8,9),true,(3731/12500)⟩⟩,
   .regular ⟨.polynomial 18,[14, 35, 80, 61, 30],⟨areaIndex (1,7,9),true,(96017/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 78, 50, 66, 4, 0, 22],⟨areaIndex (2,5,7),true,(5303/50000)⟩⟩,
   .regular ⟨.polynomial 20,[78, 54, 71, 61, 76, 57, 29],⟨areaIndex (3,4,6),true,(204881/1000000)⟩⟩, .regular ⟨.polynomial 21,[77, 6, 13, 62, 75, 55, 30],⟨areaIndex (3,6,8),true,(151007/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 2, 68, 59, 72, 56, 31],⟨areaIndex (4,6,7),true,(6467/50000)⟩⟩, .regular ⟨.polynomial 23,[74, 53, 16, 59, 71, 55, 20],⟨areaIndex (1,2,7),true,(27769/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(27769/200000)⟩, ⟨areaIndex (4,6,7),true,(6467/50000)⟩, ⟨areaIndex (3,6,8),true,(151007/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(204881/1000000)⟩, ⟨areaIndex (2,5,7),true,(5303/50000)⟩, ⟨areaIndex (1,7,9),true,(96017/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3731/12500)⟩, ⟨areaIndex (3,7,8),true,(181009/1000000)⟩, ⟨areaIndex (4,7,8),true,(16061/125000)⟩,
   ⟨areaIndex (2,5,8),true,(116899/1000000)⟩, ⟨areaIndex (1,5,8),true,(82341/500000)⟩, ⟨areaIndex (4,7,9),true,(122333/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[10, 54, 43, 0, 71, 55, 27],⟨areaIndex (2,5,7),true,(29139/250000)⟩⟩, .regular ⟨.polynomial 25,[100, 12, 85, 87, 98, 55, 40],⟨areaIndex (1,7,9),true,(6491/62500)⟩⟩,
   .regular ⟨.polynomial 26,[82, 77, 5],⟨areaIndex (1,3,4),true,(390881/1000000)⟩⟩, .regular ⟨.polynomial 27,[82, 1, 51],⟨areaIndex (1,3,9),true,(4529/15625)⟩⟩,
   .regular ⟨.polynomial 28,[79, 74, 5],⟨areaIndex (1,4,7),true,(15767/50000)⟩⟩, .regular ⟨.polynomial 29,[75, 21, 47],⟨areaIndex (1,7,8),true,(284831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[66, 61, 14],⟨areaIndex (2,4,8),true,(39311/125000)⟩⟩, .regular ⟨.polynomial 31,[6, 61, 51],⟨areaIndex (2,5,9),true,(75639/250000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 10, 54],⟨areaIndex (3,5,6),true,(337007/1000000)⟩⟩, .regular ⟨.polynomial 33,[59, 15, 52],⟨areaIndex (3,5,9),true,(1514/3125)⟩⟩,
   .regular ⟨.polynomial 34,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[72],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(1514/3125)⟩,
   ⟨areaIndex (3,5,6),true,(337007/1000000)⟩, ⟨areaIndex (2,5,9),true,(75639/250000)⟩, ⟨areaIndex (2,4,8),true,(39311/125000)⟩,
   ⟨areaIndex (1,7,8),true,(284831/1000000)⟩, ⟨areaIndex (1,4,7),true,(15767/50000)⟩, ⟨areaIndex (1,3,9),true,(4529/15625)⟩,
   ⟨areaIndex (1,3,4),true,(390881/1000000)⟩, ⟨areaIndex (1,7,9),true,(6491/62500)⟩, ⟨areaIndex (2,5,7),true,(29139/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[50, 59, 99, 100, 107, 87, 30],⟨areaIndex (1,6,8),true,(10861/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[50, 24, 99, 26, 112, 97, 96],⟨areaIndex (1,2,7),true,(19563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[48, 74, 9, 0, 48],⟨areaIndex (1,2,7),false,(183771/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, false⟩,[49, 75, 10, 1, 91, 76],⟨areaIndex (4,5,7),true,(340721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,8, false⟩,[50, 76, 11, 2, 28, 9],⟨areaIndex (4,7,8),true,(28631/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,9, true⟩,[50, 75, 35, 36, 13, 79, 7],⟨areaIndex (3,6,9),true,(206013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[51, 76, 36, 37, 12, 73, 63],⟨areaIndex (6,7,8),true,(115993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[52, 77, 37, 38, 86, 72, 62],⟨areaIndex (6,8,9),true,(109277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[51, 23, 95, 100, 116, 111, 109],⟨areaIndex (0,5,6),true,(174983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[52, 24, 96, 101, 36, 105],⟨areaIndex (1,2,6),true,(203227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[53, 25, 97, 102, 56, 88],⟨areaIndex (2,4,6),false,(471681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[54, 26, 98, 103, 53, 75],⟨areaIndex (3,5,6),false,(612541/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(612541/1000000)⟩, ⟨areaIndex (2,4,6),false,(471681/1000000)⟩, ⟨areaIndex (1,2,6),true,(203227/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(174983/1000000)⟩, ⟨areaIndex (6,8,9),true,(109277/500000)⟩, ⟨areaIndex (6,7,8),true,(115993/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(206013/1000000)⟩, ⟨areaIndex (4,7,8),true,(28631/200000)⟩, ⟨areaIndex (4,5,7),true,(340721/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(183771/500000)⟩, ⟨areaIndex (1,2,7),true,(19563/125000)⟩, ⟨areaIndex (1,6,8),true,(10861/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,4,9, false⟩,[55, 27, 99, 104, 53, 75],⟨areaIndex (4,6,9),false,(511887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 75, 34, 88, 14],⟨areaIndex (2,3,8),false,(697101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[0, 33, 81, 90, 84, 17, 72],⟨areaIndex (5,6,7),true,(7847/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[52, 11, 26, 87, 89, 78, 17],⟨areaIndex (3,7,9),true,(67149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,1,2, false⟩,[5, 29, 84, 88, 112, 6],⟨areaIndex (1,2,7),true,(176903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,2,4, true⟩,[6, 30, 85, 89, 6],⟨areaIndex (2,4,7),false,(249341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,5, true⟩,[7, 31, 86, 90, 19, 82, 6],⟨areaIndex (3,5,7),false,(10184/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[0, 76, 38, 81, 97, 56, 1],⟨areaIndex (2,4,8),false,(648679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 77, 39, 82, 97, 31],⟨areaIndex (2,5,8),true,(12169/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[57, 76, 39, 83, 22, 95],⟨areaIndex (2,3,8),false,(687431/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[113, 32, 6],⟨areaIndex (1,3,9),true,(165577/500000)⟩⟩, .regular ⟨.polynomial 37,[53, 105, 8],⟨areaIndex (1,5,7),true,(441793/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(441793/1000000)⟩, ⟨areaIndex (1,3,9),true,(165577/500000)⟩, ⟨areaIndex (2,3,8),false,(687431/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(12169/100000)⟩, ⟨areaIndex (2,4,8),false,(648679/1000000)⟩, ⟨areaIndex (3,5,7),false,(10184/15625)⟩,
   ⟨areaIndex (2,4,7),false,(249341/1000000)⟩, ⟨areaIndex (1,2,7),true,(176903/1000000)⟩, ⟨areaIndex (3,7,9),true,(67149/500000)⟩,
   ⟨areaIndex (5,6,7),true,(7847/62500)⟩, ⟨areaIndex (2,3,8),false,(697101/1000000)⟩, ⟨areaIndex (4,6,9),false,(511887/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[106, 23, 17],⟨areaIndex (1,7,8),true,(317603/1000000)⟩⟩, .regular ⟨.polynomial 39,[97, 92, 20],⟨areaIndex (2,4,8),true,(65831/200000)⟩⟩,
   .regular ⟨.polynomial 40,[136, 114, 134, 35, 68],⟨areaIndex (0,1,4),true,(10913/62500)⟩⟩, .regular ⟨.polynomial 6,[119, 111, 4, 114, 70],⟨areaIndex (1,6,9),true,(186717/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 107, 5, 52, 69],⟨areaIndex (1,3,8),true,(188527/500000)⟩⟩, .regular ⟨.polynomial 8,[134, 125, 81, 29, 80],⟨areaIndex (1,2,3),true,(22211/50000)⟩⟩,
   .regular ⟨.polynomial 42,[108, 34, 104, 103, 31],⟨areaIndex (2,4,9),true,(110663/1000000)⟩⟩, .regular ⟨.polynomial 43,[104, 98, 103, 10, 11],⟨areaIndex (2,5,7),true,(7309/62500)⟩⟩,
   .regular ⟨.polynomial 11,[5, 6, 132, 128, 83],⟨areaIndex (1,4,8),true,(27681/200000)⟩⟩, .regular ⟨.polynomial 44,[129, 96, 42, 2, 74],⟨areaIndex (2,3,4),true,(129589/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[41, 3, 118, 106, 80],⟨areaIndex (4,7,9),true,(128161/1000000)⟩⟩, .regular ⟨.polynomial 45,[128, 92, 11, 97, 16],⟨areaIndex (1,5,8),true,(168097/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(168097/1000000)⟩, ⟨areaIndex (4,7,9),true,(128161/1000000)⟩, ⟨areaIndex (2,3,4),true,(129589/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(27681/200000)⟩, ⟨areaIndex (2,5,7),true,(7309/62500)⟩, ⟨areaIndex (2,4,9),true,(110663/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22211/50000)⟩, ⟨areaIndex (1,3,8),true,(188527/500000)⟩, ⟨areaIndex (1,6,9),true,(186717/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(10913/62500)⟩, ⟨areaIndex (2,4,8),true,(65831/200000)⟩, ⟨areaIndex (1,7,8),true,(317603/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[43, 103, 11, 108, 33],⟨areaIndex (4,7,8),true,(32031/200000)⟩⟩, .regular ⟨.polynomial 16,[8, 94, 12, 99, 77],⟨areaIndex (3,7,8),true,(19663/100000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 93, 117, 100, 78],⟨areaIndex (3,8,9),true,(303173/1000000)⟩⟩, .regular ⟨.polynomial 46,[31, 48, 0, 126, 33, 6, 80],⟨areaIndex (3,6,8),true,(17087/100000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 110, 127, 117, 132, 113, 85],⟨areaIndex (3,4,6),true,(54573/250000)⟩⟩, .regular ⟨.polynomial 22,[128, 9, 123, 114, 48, 111, 86],⟨areaIndex (4,6,7),true,(27/200)⟩⟩,
   .regular ⟨.polynomial 47,[51, 108, 105, 25, 19, 114, 83],⟨areaIndex (2,3,7),true,(100501/1000000)⟩⟩, .regular ⟨.polynomial 23,[130, 109, 15, 115, 127, 111, 30],⟨areaIndex (1,2,7),true,(35381/200000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 110, 99, 0, 127, 111, 83],⟨areaIndex (2,5,7),true,(121403/1000000)⟩⟩, .regular ⟨.polynomial 25,[156, 10, 141, 143, 18, 111, 96],⟨areaIndex (1,7,9),true,(105151/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[138, 133, 5],⟨areaIndex (1,3,4),true,(101073/250000)⟩⟩, .regular ⟨.polynomial 27,[138, 1, 31],⟨areaIndex (1,3,9),true,(332449/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(332449/1000000)⟩, ⟨areaIndex (1,3,4),true,(101073/250000)⟩, ⟨areaIndex (1,7,9),true,(105151/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(121403/1000000)⟩, ⟨areaIndex (1,2,7),true,(35381/200000)⟩, ⟨areaIndex (2,3,7),true,(100501/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(27/200)⟩, ⟨areaIndex (3,4,6),true,(54573/250000)⟩, ⟨areaIndex (3,6,8),true,(17087/100000)⟩,
   ⟨areaIndex (3,8,9),true,(303173/1000000)⟩, ⟨areaIndex (3,7,8),true,(19663/100000)⟩, ⟨areaIndex (4,7,8),true,(32031/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[135, 130, 6],⟨areaIndex (1,4,7),true,(321/1000)⟩⟩, .regular ⟨.polynomial 48,[121, 117, 7],⟨areaIndex (2,4,6),true,(321/1000)⟩⟩,
   .regular ⟨.polynomial 30,[122, 117, 13],⟨areaIndex (2,4,8),true,(69231/200000)⟩⟩, .regular ⟨.polynomial 31,[6, 117, 107],⟨areaIndex (2,5,9),true,(307403/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[114, 12, 110],⟨areaIndex (3,5,6),true,(35687/100000)⟩⟩, .regular ⟨.polynomial 33,[115, 14, 108],⟨areaIndex (3,5,9),true,(489173/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[113, 17, 111],⟨areaIndex (4,5,7),true,(69231/200000)⟩⟩, .regular ⟨.polynomial 35,[21],⟨areaIndex (2,4,5),false,(870411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[102, 6, 143, 46, 140, 25],⟨areaIndex (4,6,9),true,(75097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[103, 129, 8, 13, 103],⟨areaIndex (1,2,7),false,(180941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[103, 128, 88, 48, 33, 125, 115],⟨areaIndex (6,7,8),true,(119921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[102, 18, 146, 151, 29, 155],⟨areaIndex (1,2,6),true,(20731/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(20731/100000)⟩, ⟨areaIndex (6,7,8),true,(119921/1000000)⟩, ⟨areaIndex (1,2,7),false,(180941/500000)⟩,
   ⟨areaIndex (4,6,9),true,(75097/250000)⟩, ⟨areaIndex (2,4,5),false,(870411/1000000)⟩, ⟨areaIndex (4,5,7),true,(69231/200000)⟩,
   ⟨areaIndex (3,5,9),true,(489173/1000000)⟩, ⟨areaIndex (3,5,6),true,(35687/100000)⟩, ⟨areaIndex (2,5,9),true,(307403/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(69231/200000)⟩, ⟨areaIndex (2,4,6),true,(321/1000)⟩, ⟨areaIndex (1,4,7),true,(321/1000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[103, 19, 147, 152, 12, 144],⟨areaIndex (1,6,9),true,(186953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[104, 20, 148, 153, 107, 27],⟨areaIndex (2,4,6),false,(29353/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[103, 5, 1, 149, 29, 141],⟨areaIndex (1,6,8),true,(21739/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[41, 25, 130, 20, 133, 10, 121],⟨areaIndex (5,6,7),true,(128697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 9, 19, 136, 138, 127, 10],⟨areaIndex (3,7,9),true,(135329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,1,2, false⟩,[3, 23, 133, 137, 161, 5],⟨areaIndex (1,2,7),true,(178477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,5, true⟩,[4, 24, 134, 138, 67, 130, 54],⟨areaIndex (3,5,7),false,(650671/1000000)⟩⟩, .regular ⟨.polynomial 36,[158, 21, 2],⟨areaIndex (1,3,9),true,(8337/25000)⟩⟩,
   .regular ⟨.polynomial 37,[98, 150, 4],⟨areaIndex (1,5,7),true,(222469/500000)⟩⟩, .regular ⟨.polynomial 38,[151, 6, 10],⟨areaIndex (1,7,8),true,(20101/62500)⟩⟩,
   .regular ⟨.polynomial 40,[180, 158, 178, 23, 112],⟨areaIndex (0,1,4),true,(43967/250000)⟩⟩, .regular ⟨.polynomial 6,[163, 155, 3, 158, 114],⟨areaIndex (1,6,9),true,(187141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(187141/1000000)⟩, ⟨areaIndex (0,1,4),true,(43967/250000)⟩, ⟨areaIndex (1,7,8),true,(20101/62500)⟩,
   ⟨areaIndex (1,5,7),true,(222469/500000)⟩, ⟨areaIndex (1,3,9),true,(8337/25000)⟩, ⟨areaIndex (3,5,7),false,(650671/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(178477/1000000)⟩, ⟨areaIndex (3,7,9),true,(135329/1000000)⟩, ⟨areaIndex (5,6,7),true,(128697/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(21739/200000)⟩, ⟨areaIndex (2,4,6),false,(29353/62500)⟩, ⟨areaIndex (1,6,9),true,(186953/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[25, 151, 4, 39, 113],⟨areaIndex (1,3,8),true,(392783/1000000)⟩⟩, .regular ⟨.polynomial 7,[160, 152, 40, 1, 114],⟨areaIndex (1,6,8),true,(54363/500000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 22, 148, 147, 75],⟨areaIndex (2,4,9),true,(2877/25000)⟩⟩, .regular ⟨.polynomial 11,[4, 24, 175, 171, 126],⟨areaIndex (1,4,8),true,(142267/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[172, 139, 29, 1, 117],⟨areaIndex (2,3,4),true,(1669/12500)⟩⟩, .regular ⟨.polynomial 12,[28, 2, 161, 149, 123],⟨areaIndex (4,7,9),true,(32699/250000)⟩⟩,
   .regular ⟨.polynomial 45,[171, 135, 9, 140, 11],⟨areaIndex (1,5,8),true,(2638/15625)⟩⟩, .regular ⟨.polynomial 15,[30, 146, 9, 151, 21],⟨areaIndex (4,7,8),true,(33029/200000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 135, 159, 142, 120],⟨areaIndex (3,8,9),true,(153813/500000)⟩⟩, .regular ⟨.polynomial 20,[34, 151, 168, 158, 173, 154, 126],⟨areaIndex (3,4,6),true,(219899/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[169, 37, 164, 155, 33, 152, 127],⟨areaIndex (4,6,7),true,(136213/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 149, 138, 17, 166, 150, 122],⟨areaIndex (2,5,7),true,(15209/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(15209/125000)⟩, ⟨areaIndex (4,6,7),true,(136213/1000000)⟩, ⟨areaIndex (3,4,6),true,(219899/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(153813/500000)⟩, ⟨areaIndex (4,7,8),true,(33029/200000)⟩, ⟨areaIndex (1,5,8),true,(2638/15625)⟩,
   ⟨areaIndex (4,7,9),true,(32699/250000)⟩, ⟨areaIndex (2,3,4),true,(1669/12500)⟩, ⟨areaIndex (1,4,8),true,(142267/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(2877/25000)⟩, ⟨areaIndex (1,6,8),true,(54363/500000)⟩, ⟨areaIndex (1,3,8),true,(392783/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[37, 142, 171, 146, 176, 143, 118],⟨areaIndex (1,5,8),true,(84559/500000)⟩⟩, .regular ⟨.polynomial 25,[196, 7, 181, 183, 14, 151, 136],⟨areaIndex (1,7,9),true,(52781/500000)⟩⟩,
   .regular ⟨.polynomial 26,[178, 173, 4],⟨areaIndex (1,3,4),true,(405899/1000000)⟩⟩, .regular ⟨.polynomial 27,[178, 1, 22],⟨areaIndex (1,3,9),true,(333891/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[175, 170, 5],⟨areaIndex (1,4,7),true,(322213/1000000)⟩⟩, .regular ⟨.polynomial 29,[171, 15, 30],⟨areaIndex (1,7,8),true,(321647/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[162, 158, 7],⟨areaIndex (2,4,6),true,(322213/1000000)⟩⟩, .regular ⟨.polynomial 30,[163, 158, 11],⟨areaIndex (2,4,8),true,(70229/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 158, 148],⟨areaIndex (2,5,9),true,(38459/125000)⟩⟩, .regular ⟨.polynomial 33,[155, 12, 148],⟨areaIndex (3,5,9),true,(246813/500000)⟩⟩,
   .regular ⟨.polynomial 49,[153, 14, 151],⟨areaIndex (4,5,7),true,(70229/200000)⟩⟩, .regular ⟨.polynomial 35,[18],⟨areaIndex (2,4,5),false,(10831/12500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(10831/12500)⟩, ⟨areaIndex (4,5,7),true,(70229/200000)⟩, ⟨areaIndex (3,5,9),true,(246813/500000)⟩,
   ⟨areaIndex (2,5,9),true,(38459/125000)⟩, ⟨areaIndex (2,4,8),true,(70229/200000)⟩, ⟨areaIndex (2,4,6),true,(322213/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(321647/1000000)⟩, ⟨areaIndex (1,4,7),true,(322213/1000000)⟩, ⟨areaIndex (1,3,9),true,(333891/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(405899/1000000)⟩, ⟨areaIndex (1,7,9),true,(52781/500000)⟩, ⟨areaIndex (1,5,8),true,(84559/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[142, 5, 183, 36, 180, 21],⟨areaIndex (4,6,9),true,(151001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[143, 169, 8, 31, 143],⟨areaIndex (1,2,7),false,(360669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[143, 168, 128, 38, 8, 165, 155],⟨areaIndex (6,7,8),true,(60203/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[142, 17, 186, 191, 11, 183],⟨areaIndex (1,6,9),true,(37443/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[143, 18, 187, 192, 146, 23],⟨areaIndex (2,4,6),false,(117233/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[142, 4, 1, 188, 25, 180],⟨areaIndex (1,6,8),true,(13701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 7, 18, 174, 176, 165, 8],⟨areaIndex (3,7,9),true,(135999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,1,2, false⟩,[2, 20, 171, 175, 199, 43],⟨areaIndex (1,2,7),true,(143/800)⟩⟩,
   .regular ⟨.polynomial 36,[195, 18, 1],⟨areaIndex (1,3,9),true,(334561/1000000)⟩⟩, .regular ⟨.polynomial 38,[187, 3, 6],⟨areaIndex (1,7,8),true,(161507/500000)⟩⟩,
   .regular ⟨.polynomial 40,[216, 194, 214, 19, 148],⟨areaIndex (0,1,4),true,(176019/1000000)⟩⟩, .regular ⟨.polynomial 6,[199, 191, 2, 194, 150],⟨areaIndex (1,6,9),true,(187337/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(187337/1000000)⟩, ⟨areaIndex (0,1,4),true,(176019/1000000)⟩, ⟨areaIndex (1,7,8),true,(161507/500000)⟩,
   ⟨areaIndex (1,3,9),true,(334561/1000000)⟩, ⟨areaIndex (1,2,7),true,(143/800)⟩, ⟨areaIndex (3,7,9),true,(135999/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(13701/125000)⟩, ⟨areaIndex (2,4,6),false,(117233/250000)⟩, ⟨areaIndex (1,6,9),true,(37443/200000)⟩,
   ⟨areaIndex (6,7,8),true,(60203/500000)⟩, ⟨areaIndex (1,2,7),false,(360669/1000000)⟩, ⟨areaIndex (4,6,9),true,(151001/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[21, 187, 3, 32, 149],⟨areaIndex (1,3,8),true,(395857/1000000)⟩⟩, .regular ⟨.polynomial 7,[196, 188, 33, 1, 150],⟨areaIndex (1,6,8),true,(27407/250000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 17, 184, 183, 111],⟨areaIndex (2,4,9),true,(29113/250000)⟩⟩, .regular ⟨.polynomial 11,[4, 19, 211, 207, 162],⟨areaIndex (1,4,8),true,(71661/500000)⟩⟩,
   .regular ⟨.polynomial 44,[208, 175, 25, 1, 153],⟨areaIndex (2,3,4),true,(33603/250000)⟩⟩, .regular ⟨.polynomial 12,[24, 2, 197, 185, 159],⟨areaIndex (4,7,9),true,(65773/500000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 181, 8, 186, 16],⟨areaIndex (4,7,8),true,(83187/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 170, 194, 177, 155],⟨areaIndex (3,8,9),true,(19281/62500)⟩⟩,
   .regular ⟨.polynomial 20,[29, 186, 203, 193, 208, 189, 161],⟨areaIndex (3,4,6),true,(55023/250000)⟩⟩, .regular ⟨.polynomial 22,[204, 33, 199, 190, 28, 187, 162],⟨areaIndex (4,6,7),true,(13639/100000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 184, 173, 14, 201, 185, 157],⟨areaIndex (2,5,7),true,(60869/500000)⟩⟩, .regular ⟨.polynomial 50,[32, 177, 206, 181, 211, 178, 153],⟨areaIndex (1,5,8),true,(84789/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(84789/500000)⟩, ⟨areaIndex (2,5,7),true,(60869/500000)⟩, ⟨areaIndex (4,6,7),true,(13639/100000)⟩,
   ⟨areaIndex (3,4,6),true,(55023/250000)⟩, ⟨areaIndex (3,8,9),true,(19281/62500)⟩, ⟨areaIndex (4,7,8),true,(83187/500000)⟩,
   ⟨areaIndex (4,7,9),true,(65773/500000)⟩, ⟨areaIndex (2,3,4),true,(33603/250000)⟩, ⟨areaIndex (1,4,8),true,(71661/500000)⟩,
   ⟨areaIndex (2,4,9),true,(29113/250000)⟩, ⟨areaIndex (1,6,8),true,(27407/250000)⟩, ⟨areaIndex (1,3,8),true,(395857/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[231, 6, 216, 218, 13, 186, 171],⟨areaIndex (1,7,9),true,(105657/1000000)⟩⟩, .regular ⟨.polynomial 26,[213, 208, 4],⟨areaIndex (1,3,4),true,(101523/250000)⟩⟩,
   .regular ⟨.polynomial 27,[213, 1, 19],⟨areaIndex (1,3,9),true,(5229/15625)⟩⟩, .regular ⟨.polynomial 28,[210, 205, 5],⟨areaIndex (1,4,7),true,(32239/100000)⟩⟩,
   .regular ⟨.polynomial 29,[206, 14, 25],⟨areaIndex (1,7,8),true,(161517/500000)⟩⟩, .regular ⟨.polynomial 48,[197, 193, 7],⟨areaIndex (2,4,6),true,(32239/100000)⟩⟩,
   .regular ⟨.polynomial 30,[198, 193, 11],⟨areaIndex (2,4,8),true,(176187/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 193, 183],⟨areaIndex (2,5,9),true,(153869/500000)⟩⟩,
   .regular ⟨.polynomial 33,[190, 12, 183],⟨areaIndex (3,5,9),true,(15453/31250)⟩⟩, .regular ⟨.polynomial 49,[188, 14, 186],⟨areaIndex (4,5,7),true,(176187/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17],⟨areaIndex (2,4,5),false,(216397/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[177, 5, 218, 71, 215, 20],⟨areaIndex (4,6,9),true,(12093/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(12093/40000)⟩, ⟨areaIndex (2,4,5),false,(216397/250000)⟩, ⟨areaIndex (4,5,7),true,(176187/500000)⟩,
   ⟨areaIndex (3,5,9),true,(15453/31250)⟩, ⟨areaIndex (2,5,9),true,(153869/500000)⟩, ⟨areaIndex (2,4,8),true,(176187/500000)⟩,
   ⟨areaIndex (2,4,6),true,(32239/100000)⟩, ⟨areaIndex (1,7,8),true,(161517/500000)⟩, ⟨areaIndex (1,4,7),true,(32239/100000)⟩,
   ⟨areaIndex (1,3,9),true,(5229/15625)⟩, ⟨areaIndex (1,3,4),true,(101523/250000)⟩, ⟨areaIndex (1,7,9),true,(105657/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[178, 204, 8, 28, 178],⟨areaIndex (1,2,7),false,(90123/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[178, 203, 163, 73, 8, 200, 190],⟨areaIndex (6,7,8),true,(30143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[177, 17, 221, 226, 11, 218],⟨areaIndex (1,6,9),true,(37471/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[178, 18, 222, 227, 181, 22],⟨areaIndex (2,4,6),false,(468769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[177, 4, 1, 223, 24, 215],⟨areaIndex (1,6,8),true,(109869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 7, 18, 209, 211, 200, 8],⟨areaIndex (3,7,9),true,(136137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,1,2, false⟩,[2, 20, 206, 210, 234, 78],⟨areaIndex (1,2,7),true,(44703/250000)⟩⟩, .regular ⟨.polynomial 36,[230, 18, 1],⟨areaIndex (1,3,9),true,(167397/500000)⟩⟩,
   .regular ⟨.polynomial 38,[222, 3, 6],⟨areaIndex (1,7,8),true,(323441/1000000)⟩⟩, .regular ⟨.polynomial 40,[251, 229, 249, 19, 183],⟨areaIndex (0,1,4),true,(176037/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[234, 226, 2, 229, 185],⟨areaIndex (1,6,9),true,(9369/50000)⟩⟩, .regular ⟨.polynomial 41,[21, 222, 3, 31, 184],⟨areaIndex (1,3,8),true,(396483/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(396483/1000000)⟩, ⟨areaIndex (1,6,9),true,(9369/50000)⟩, ⟨areaIndex (0,1,4),true,(176037/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(323441/1000000)⟩, ⟨areaIndex (1,3,9),true,(167397/500000)⟩, ⟨areaIndex (1,2,7),true,(44703/250000)⟩,
   ⟨areaIndex (3,7,9),true,(136137/1000000)⟩, ⟨areaIndex (1,6,8),true,(109869/1000000)⟩, ⟨areaIndex (2,4,6),false,(468769/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(37471/200000)⟩, ⟨areaIndex (6,7,8),true,(30143/250000)⟩, ⟨areaIndex (1,2,7),false,(90123/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 7,[231, 223, 32, 1, 185],⟨areaIndex (1,6,8),true,(109873/1000000)⟩⟩, .regular ⟨.polynomial 42,[32, 17, 219, 218, 146],⟨areaIndex (2,4,9),true,(29191/250000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 19, 246, 242, 197],⟨areaIndex (1,4,8),true,(5743/40000)⟩⟩, .regular ⟨.polynomial 44,[243, 210, 25, 1, 188],⟨areaIndex (2,3,4),true,(134591/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 2, 232, 220, 194],⟨areaIndex (4,7,9),true,(65851/500000)⟩⟩, .regular ⟨.polynomial 15,[25, 216, 8, 221, 16],⟨areaIndex (4,7,8),true,(166611/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 205, 229, 212, 190],⟨areaIndex (3,8,9),true,(308673/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 221, 238, 228, 243, 224, 196],⟨areaIndex (3,4,6),true,(44023/200000)⟩⟩,
   .regular ⟨.polynomial 22,[239, 33, 234, 225, 28, 222, 197],⟨areaIndex (4,6,7),true,(6821/50000)⟩⟩, .regular ⟨.polynomial 24,[33, 219, 208, 14, 236, 220, 192],⟨areaIndex (2,5,7),true,(60899/500000)⟩⟩,
   .regular ⟨.polynomial 50,[32, 212, 241, 216, 246, 213, 188],⟨areaIndex (1,5,8),true,(84817/500000)⟩⟩, .regular ⟨.polynomial 25,[266, 6, 251, 253, 13, 221, 206],⟨areaIndex (1,7,9),true,(26419/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(26419/250000)⟩, ⟨areaIndex (1,5,8),true,(84817/500000)⟩, ⟨areaIndex (2,5,7),true,(60899/500000)⟩,
   ⟨areaIndex (4,6,7),true,(6821/50000)⟩, ⟨areaIndex (3,4,6),true,(44023/200000)⟩, ⟨areaIndex (3,8,9),true,(308673/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(166611/1000000)⟩, ⟨areaIndex (4,7,9),true,(65851/500000)⟩, ⟨areaIndex (2,3,4),true,(134591/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(5743/40000)⟩, ⟨areaIndex (2,4,9),true,(29191/250000)⟩, ⟨areaIndex (1,6,8),true,(109873/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[248, 243, 4],⟨areaIndex (1,3,4),true,(81223/200000)⟩⟩, .regular ⟨.polynomial 27,[248, 1, 19],⟨areaIndex (1,3,9),true,(334813/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[245, 240, 5],⟨areaIndex (1,4,7),true,(16121/50000)⟩⟩, .regular ⟨.polynomial 29,[241, 14, 25],⟨areaIndex (1,7,8),true,(64689/200000)⟩⟩,
   .regular ⟨.polynomial 48,[232, 228, 7],⟨areaIndex (2,4,6),true,(16121/50000)⟩⟩, .regular ⟨.polynomial 30,[233, 228, 11],⟨areaIndex (2,4,8),true,(352611/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 228, 218],⟨areaIndex (2,5,9),true,(153899/500000)⟩⟩, .regular ⟨.polynomial 33,[225, 12, 218],⟨areaIndex (3,5,9),true,(494673/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[223, 14, 221],⟨areaIndex (4,5,7),true,(352611/1000000)⟩⟩, .regular ⟨.polynomial 35,[17],⟨areaIndex (2,4,5),false,(865409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[212, 5, 253, 106, 250, 20],⟨areaIndex (4,6,9),true,(302389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[213, 239, 8, 28, 213],⟨areaIndex (1,2,7),false,(180231/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(180231/500000)⟩, ⟨areaIndex (4,6,9),true,(302389/1000000)⟩, ⟨areaIndex (2,4,5),false,(865409/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(352611/1000000)⟩, ⟨areaIndex (3,5,9),true,(494673/1000000)⟩, ⟨areaIndex (2,5,9),true,(153899/500000)⟩,
   ⟨areaIndex (2,4,8),true,(352611/1000000)⟩, ⟨areaIndex (2,4,6),true,(16121/50000)⟩, ⟨areaIndex (1,7,8),true,(64689/200000)⟩,
   ⟨areaIndex (1,4,7),true,(16121/50000)⟩, ⟨areaIndex (1,3,9),true,(334813/1000000)⟩, ⟨areaIndex (1,3,4),true,(81223/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[213, 238, 198, 108, 8, 235, 225],⟨areaIndex (6,7,8),true,(120621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[212, 17, 256, 261, 11, 253],⟨areaIndex (1,6,9),true,(187383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[213, 18, 257, 262, 216, 22],⟨areaIndex (2,4,6),false,(468737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[212, 4, 1, 258, 24, 250],⟨areaIndex (1,6,8),true,(109931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 7, 18, 244, 246, 235, 8],⟨areaIndex (3,7,9),true,(27233/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,1,2, false⟩,[2, 20, 241, 245, 269, 113],⟨areaIndex (1,2,7),true,(22353/125000)⟩⟩,
   .regular ⟨.polynomial 36,[265, 18, 1],⟨areaIndex (1,3,9),true,(334841/1000000)⟩⟩, .regular ⟨.polynomial 38,[257, 3, 6],⟨areaIndex (1,7,8),true,(10111/31250)⟩⟩,
   .regular ⟨.polynomial 40,[286, 264, 284, 19, 218],⟨areaIndex (0,1,4),true,(176039/1000000)⟩⟩, .regular ⟨.polynomial 6,[269, 261, 2, 264, 220],⟨areaIndex (1,6,9),true,(46847/250000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 257, 3, 31, 219],⟨areaIndex (1,3,8),true,(99153/250000)⟩⟩, .regular ⟨.polynomial 7,[266, 258, 32, 1, 220],⟨areaIndex (1,6,8),true,(27483/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(27483/250000)⟩, ⟨areaIndex (1,3,8),true,(99153/250000)⟩, ⟨areaIndex (1,6,9),true,(46847/250000)⟩,
   ⟨areaIndex (0,1,4),true,(176039/1000000)⟩, ⟨areaIndex (1,7,8),true,(10111/31250)⟩, ⟨areaIndex (1,3,9),true,(334841/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(22353/125000)⟩, ⟨areaIndex (3,7,9),true,(27233/200000)⟩, ⟨areaIndex (1,6,8),true,(109931/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(468737/1000000)⟩, ⟨areaIndex (1,6,9),true,(187383/1000000)⟩, ⟨areaIndex (6,7,8),true,(120621/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[32, 17, 254, 253, 181],⟨areaIndex (2,4,9),true,(58417/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 19, 281, 277, 232],⟨areaIndex (1,4,8),true,(143623/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[278, 245, 25, 1, 223],⟨areaIndex (2,3,4),true,(134629/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 2, 267, 255, 229],⟨areaIndex (4,7,9),true,(16467/125000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 251, 8, 256, 16],⟨areaIndex (4,7,8),true,(83331/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 240, 264, 247, 225],⟨areaIndex (3,8,9),true,(308709/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 256, 273, 263, 278, 259, 231],⟨areaIndex (3,4,6),true,(110059/500000)⟩⟩, .regular ⟨.polynomial 22,[274, 33, 269, 260, 28, 257, 232],⟨areaIndex (4,6,7),true,(13643/100000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 254, 243, 14, 271, 255, 227],⟨areaIndex (2,5,7),true,(60903/500000)⟩⟩, .regular ⟨.polynomial 50,[32, 247, 276, 251, 281, 248, 223],⟨areaIndex (1,5,8),true,(4241/25000)⟩⟩,
   .regular ⟨.polynomial 25,[301, 6, 286, 288, 13, 256, 241],⟨areaIndex (1,7,9),true,(1321/12500)⟩⟩, .regular ⟨.polynomial 26,[283, 278, 4],⟨areaIndex (1,3,4),true,(203059/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(203059/500000)⟩, ⟨areaIndex (1,7,9),true,(1321/12500)⟩, ⟨areaIndex (1,5,8),true,(4241/25000)⟩,
   ⟨areaIndex (2,5,7),true,(60903/500000)⟩, ⟨areaIndex (4,6,7),true,(13643/100000)⟩, ⟨areaIndex (3,4,6),true,(110059/500000)⟩,
   ⟨areaIndex (3,8,9),true,(308709/1000000)⟩, ⟨areaIndex (4,7,8),true,(83331/500000)⟩, ⟨areaIndex (4,7,9),true,(16467/125000)⟩,
   ⟨areaIndex (2,3,4),true,(134629/1000000)⟩, ⟨areaIndex (1,4,8),true,(143623/1000000)⟩, ⟨areaIndex (2,4,9),true,(58417/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[283, 1, 19],⟨areaIndex (1,3,9),true,(66969/200000)⟩⟩, .regular ⟨.polynomial 28,[280, 275, 5],⟨areaIndex (1,4,7),true,(32243/100000)⟩⟩,
   .regular ⟨.polynomial 29,[276, 14, 25],⟨areaIndex (1,7,8),true,(323553/1000000)⟩⟩, .regular ⟨.polynomial 48,[267, 263, 7],⟨areaIndex (2,4,6),true,(32243/100000)⟩⟩,
   .regular ⟨.polynomial 30,[268, 263, 11],⟨areaIndex (2,4,8),true,(176331/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 263, 253],⟨areaIndex (2,5,9),true,(153903/500000)⟩⟩,
   .regular ⟨.polynomial 33,[260, 12, 253],⟨areaIndex (3,5,9),true,(494709/1000000)⟩⟩, .regular ⟨.polynomial 49,[258, 14, 256],⟨areaIndex (4,5,7),true,(176331/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17],⟨areaIndex (2,4,5),false,(865371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[247, 5, 288, 141, 285, 20],⟨areaIndex (4,6,9),true,(151203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[248, 274, 8, 28, 248],⟨areaIndex (1,2,7),false,(90113/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,9, true⟩,[248, 273, 233, 143, 10, 277, 4],⟨areaIndex (3,6,9),true,(114661/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(114661/500000)⟩, ⟨areaIndex (1,2,7),false,(90113/250000)⟩, ⟨areaIndex (4,6,9),true,(151203/500000)⟩,
   ⟨areaIndex (2,4,5),false,(865371/1000000)⟩, ⟨areaIndex (4,5,7),true,(176331/500000)⟩, ⟨areaIndex (3,5,9),true,(494709/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(153903/500000)⟩, ⟨areaIndex (2,4,8),true,(176331/500000)⟩, ⟨areaIndex (2,4,6),true,(32243/100000)⟩,
   ⟨areaIndex (1,7,8),true,(323553/1000000)⟩, ⟨areaIndex (1,4,7),true,(32243/100000)⟩, ⟨areaIndex (1,3,9),true,(66969/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[249, 274, 234, 144, 9, 271, 261],⟨areaIndex (6,7,8),true,(60317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[248, 18, 292, 297, 12, 289],⟨areaIndex (1,6,9),true,(187389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[249, 19, 293, 298, 252, 23],⟨areaIndex (2,4,6),false,(46873/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[248, 5, 1, 294, 25, 286],⟨areaIndex (1,6,8),true,(109943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 8, 19, 280, 282, 271, 9],⟨areaIndex (3,7,9),true,(136171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,1,2, false⟩,[2, 21, 277, 281, 305, 149],⟨areaIndex (1,2,7),true,(178827/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[301, 19, 1],⟨areaIndex (1,3,9),true,(334851/1000000)⟩⟩, .regular ⟨.polynomial 38,[293, 3, 6],⟨areaIndex (1,7,8),true,(323577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[304, 296, 1, 299, 255],⟨areaIndex (1,6,9),true,(18739/100000)⟩⟩, .regular ⟨.polynomial 41,[21, 292, 2, 31, 254],⟨areaIndex (1,3,8),true,(79327/200000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 16, 288, 287, 215],⟨areaIndex (2,4,9),true,(7303/62500)⟩⟩, .regular ⟨.polynomial 11,[38, 18, 315, 311, 266],⟨areaIndex (1,4,8),true,(143633/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(143633/1000000)⟩, ⟨areaIndex (2,4,9),true,(7303/62500)⟩, ⟨areaIndex (1,3,8),true,(79327/200000)⟩,
   ⟨areaIndex (1,6,9),true,(18739/100000)⟩, ⟨areaIndex (1,7,8),true,(323577/1000000)⟩, ⟨areaIndex (1,3,9),true,(334851/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(178827/1000000)⟩, ⟨areaIndex (3,7,9),true,(136171/1000000)⟩, ⟨areaIndex (1,6,8),true,(109943/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(46873/100000)⟩, ⟨areaIndex (1,6,9),true,(187389/1000000)⟩, ⟨areaIndex (6,7,8),true,(60317/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[312, 279, 24, 1, 257],⟨areaIndex (2,3,4),true,(33659/250000)⟩⟩, .regular ⟨.polynomial 15,[23, 284, 5, 289, 14],⟨areaIndex (4,7,8),true,(6667/40000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 275, 6, 280, 258],⟨areaIndex (3,7,8),true,(25483/125000)⟩⟩, .regular ⟨.polynomial 17,[5, 274, 298, 281, 259],⟨areaIndex (3,8,9),true,(77179/250000)⟩⟩,
   .regular ⟨.polynomial 46,[212, 28, 0, 307, 16, 4, 261],⟨areaIndex (3,6,8),true,(45203/250000)⟩⟩, .regular ⟨.polynomial 22,[308, 32, 303, 294, 27, 291, 266],⟨areaIndex (4,6,7),true,(136433/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[30, 288, 285, 12, 11, 294, 263],⟨areaIndex (2,3,7),true,(102833/1000000)⟩⟩, .regular ⟨.polynomial 24,[33, 289, 278, 13, 306, 290, 262],⟨areaIndex (2,5,7),true,(121807/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[32, 282, 311, 286, 316, 283, 258],⟨areaIndex (1,5,8),true,(169641/1000000)⟩⟩, .regular ⟨.polynomial 51,[271, 33, 225],⟨areaIndex (1,2,3),false,(168941/250000)⟩⟩,
   .regular ⟨.polynomial 28,[313, 308, 4],⟨areaIndex (1,4,7),true,(322433/1000000)⟩⟩, .regular ⟨.polynomial 48,[299, 295, 5],⟨areaIndex (2,4,6),true,(322433/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(322433/1000000)⟩, ⟨areaIndex (1,4,7),true,(322433/1000000)⟩, ⟨areaIndex (1,2,3),false,(168941/250000)⟩,
   ⟨areaIndex (1,5,8),true,(169641/1000000)⟩, ⟨areaIndex (2,5,7),true,(121807/1000000)⟩, ⟨areaIndex (2,3,7),true,(102833/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(136433/1000000)⟩, ⟨areaIndex (3,6,8),true,(45203/250000)⟩, ⟨areaIndex (3,8,9),true,(77179/250000)⟩,
   ⟨areaIndex (3,7,8),true,(25483/125000)⟩, ⟨areaIndex (4,7,8),true,(6667/40000)⟩, ⟨areaIndex (2,3,4),true,(33659/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[300, 295, 10],⟨areaIndex (2,4,8),true,(14107/40000)⟩⟩, .regular ⟨.polynomial 32,[291, 8, 287],⟨areaIndex (3,5,6),true,(91703/250000)⟩⟩,
   .regular ⟨.polynomial 33,[292, 10, 285],⟨areaIndex (3,5,9),true,(123679/250000)⟩⟩, .regular ⟨.polynomial 49,[290, 13, 288],⟨areaIndex (4,5,7),true,(14107/40000)⟩⟩,
   .regular ⟨.polynomial 35,[15],⟨areaIndex (2,4,5),false,(216341/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,1,2, true⟩,[279, 5, 320, 173, 279],⟨areaIndex (1,2,6),false,(360449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[280, 6, 321, 174, 318, 19],⟨areaIndex (4,6,9),true,(302411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[281, 307, 8, 25, 281],⟨areaIndex (1,2,7),false,(360449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[281, 306, 266, 176, 24, 303, 293],⟨areaIndex (6,7,8),true,(120637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[280, 50, 324, 329, 11, 237],⟨areaIndex (2,3,6),false,(60667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[281, 51, 325, 330, 284, 21],⟨areaIndex (2,4,6),false,(58591/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[280, 4, 26, 326, 23, 318],⟨areaIndex (1,6,8),true,(21989/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(21989/200000)⟩, ⟨areaIndex (2,4,6),false,(58591/125000)⟩, ⟨areaIndex (2,3,6),false,(60667/125000)⟩,
   ⟨areaIndex (6,7,8),true,(120637/1000000)⟩, ⟨areaIndex (1,2,7),false,(360449/1000000)⟩, ⟨areaIndex (4,6,9),true,(302411/1000000)⟩,
   ⟨areaIndex (1,2,6),false,(360449/1000000)⟩, ⟨areaIndex (2,4,5),false,(216341/250000)⟩, ⟨areaIndex (4,5,7),true,(14107/40000)⟩,
   ⟨areaIndex (3,5,9),true,(123679/250000)⟩, ⟨areaIndex (3,5,6),true,(91703/250000)⟩, ⟨areaIndex (2,4,8),true,(14107/40000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,2,3, true⟩,[2, 301, 308, 17, 2],⟨areaIndex (2,3,7),false,(37417/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[219, 22, 308, 18, 311, 11, 299],⟨areaIndex (5,6,7),true,(130043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 10, 18, 314, 316, 305, 11],⟨areaIndex (3,7,9),true,(34043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,1,2, false⟩,[4, 21, 311, 315, 339, 183],⟨areaIndex (1,2,7),true,(44707/250000)⟩⟩,
   .regular ⟨.polynomial 36,[335, 53, 1],⟨areaIndex (1,3,9),true,(83713/250000)⟩⟩, .regular ⟨.polynomial 37,[275, 327, 3],⟨areaIndex (1,5,7),true,(111571/250000)⟩⟩,
   .regular ⟨.polynomial 38,[328, 6, 9],⟨areaIndex (1,7,8),true,(161791/500000)⟩⟩, .regular ⟨.polynomial 11,[70, 18, 347, 343, 298],⟨areaIndex (1,4,8),true,(35909/250000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 315, 1, 320, 12],⟨areaIndex (4,7,8),true,(166679/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 315, 304, 5, 332, 316, 288],⟨areaIndex (2,5,7),true,(7613/62500)⟩⟩,
   .regular ⟨.polynomial 52,[323, 11, 320],⟨areaIndex (4,5,6),true,(4973/15625)⟩⟩, .regular ⟨.polynomial 31,[1, 317, 307],⟨areaIndex (2,5,9),true,(9619/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9619/31250)⟩, ⟨areaIndex (4,5,6),true,(4973/15625)⟩, ⟨areaIndex (2,5,7),true,(7613/62500)⟩,
   ⟨areaIndex (4,7,8),true,(166679/1000000)⟩, ⟨areaIndex (1,4,8),true,(35909/250000)⟩, ⟨areaIndex (1,7,8),true,(161791/500000)⟩,
   ⟨areaIndex (1,5,7),true,(111571/250000)⟩, ⟨areaIndex (1,3,9),true,(83713/250000)⟩, ⟨areaIndex (1,2,7),true,(44707/250000)⟩,
   ⟨areaIndex (3,7,9),true,(34043/250000)⟩, ⟨areaIndex (5,6,7),true,(130043/1000000)⟩, ⟨areaIndex (2,3,7),false,(37417/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[311, 3, 309],⟨areaIndex (4,5,7),true,(352679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[298, 323, 283, 193, 6, 320, 310],⟨areaIndex (6,7,8),true,(60319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[295, 19, 41, 341, 6, 333],⟨areaIndex (1,6,8),true,(54973/500000)⟩⟩, .regular ⟨.polynomial 38,[337, 0, 1],⟨areaIndex (1,7,8),true,(5056/15625)⟩⟩,
   .regular ⟨.polynomial 41,[64, 335, 11, 8, 297],⟨areaIndex (1,3,8),true,(396641/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 312, 336, 319, 297],⟨areaIndex (3,8,9),true,(154359/500000)⟩⟩,
   .regular ⟨.polynomial 33,[320, 0, 313],⟨areaIndex (3,5,9),true,(247359/500000)⟩⟩, .regular ⟨.polynomial 53,[364, 0, 362, 333, 260],⟨areaIndex (0,3,9),true,(103789/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(103789/250000)⟩, ⟨areaIndex (3,5,9),true,(247359/500000)⟩, ⟨areaIndex (3,8,9),true,(154359/500000)⟩,
   ⟨areaIndex (1,3,8),true,(396641/1000000)⟩, ⟨areaIndex (1,7,8),true,(5056/15625)⟩, ⟨areaIndex (1,6,8),true,(54973/500000)⟩,
   ⟨areaIndex (6,7,8),true,(60319/500000)⟩, ⟨areaIndex (4,5,7),true,(352679/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(103789/250000)⟩, ⟨areaIndex (0,5,6),true,(174983/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(22211/50000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,6),true,(20731/100000)⟩, ⟨areaIndex (1,2,6),false,(360449/1000000)⟩, ⟨areaIndex (1,2,7),true,(44707/250000)⟩,
   ⟨areaIndex (1,3,4),true,(203059/500000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(322433/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(223241/1000000)⟩, ⟨areaIndex (1,5,7),true,(111571/250000)⟩,
   ⟨areaIndex (1,5,8),true,(169641/1000000)⟩, ⟨areaIndex (1,7,8),true,(5056/15625)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,6),false,(60667/125000)⟩, ⟨areaIndex (2,3,7),false,(37417/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(322433/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(9619/31250)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(4973/15625)⟩,
   ⟨areaIndex (4,5,7),true,(352679/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(109277/500000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmmStage0
