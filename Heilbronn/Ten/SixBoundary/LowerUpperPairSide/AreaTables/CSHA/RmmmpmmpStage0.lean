module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126811/1000000),(132663/200000)), ((213/2000),(201211/500000)), ((227081/500000),(419937/500000)), ((13997/20000),(907/1000)), ((213/2000),(762957/1000000)), ((13997/20000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116491/250000),(419937/500000)), ((176349/1000000),(58833/100000)), ((170921/1000000),(626901/1000000)), ((3246/15625),(361541/500000)), ((815229/1000000),(1)), ((326231/1000000),(146571/200000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(87867289251/100000000000)⟩, ⟨areaIndex (2,5,7),false,(32645456473/50000000000)⟩, ⟨areaIndex (2,4,9),false,(80062383501/100000000000)⟩,
   ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (2,3,4),false,(430583717/500000000)⟩, ⟨areaIndex (1,5,9),false,(388619623/400000000)⟩,
   ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,4,5),false,(762957/1000000)⟩, ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩,
   ⟨areaIndex (1,3,4),false,(1787/2000)⟩, ⟨areaIndex (1,2,9),false,(53745680277/100000000000)⟩, ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩,
   ⟨areaIndex (0,5,9),false,(873189/1000000)⟩, ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩, ⟨areaIndex (0,3,9),false,(580769/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(830120078313/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(86797969569/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(76137920507/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(213/2000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13997/20000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(213/2000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(13997/20000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(30152764691/200000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(22355258047/100000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(213/2000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (87867289251/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (32645456473/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (80062383501/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478881467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (430583717/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (388619623/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (1787/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (762957/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1980191/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (1787/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (53745680277/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332585109/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (873189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (85195077/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (580769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (830120078313/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86797969569/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (76137920507/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (13997/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13997/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (30152764691/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22355258047/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,3) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 1 2 3 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 8 2 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 8 2 3 4 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 7 0 2 3 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 7 0 2 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 9 2 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 3 1 4 7 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 4 0 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 4 5 7 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 4 2 5 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 5 1 2 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 0 2 3 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 7 0 2 4 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 7 2 4 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 3 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 8 2 3 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 8 2 4 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 1 2 3

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,3,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,5,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,2,3,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,2,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,4,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,5,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,5,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (0,1,3) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,2,9) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,3,9) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (0,4,9) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (0,5,7) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (0,5,9) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (1,2,3) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,5,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (2,3,8) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (2,5,7) 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (2,8,9) 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 5 2 4 8 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 9 2 3 4 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 0 9 2 3 5 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 0 9 2 5 7 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 1 5 0 2 4 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 2 3 1 5 7 9

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 2 7 0 3 8 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 2 8 1 3 4 5

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 3 4 2 5 7 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 5 7 2 3 4 8

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 5 8 0 2 3 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 7 8 2 3 4 5

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 7 9 1 2 3 4

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (0,2,3,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (0,4,8,9)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (0,4,7) 8

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .fan (2,3,5) 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨9,0,1,3,7⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 0 2 1 3 7 9

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .six 0 3 1 2 7 9

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 0 8 1 2 3 9

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 0 8 1 2 7 9

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .six 0 8 2 3 5 7

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 0 9 2 3 4 5

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 0 9 2 3 7 8

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .six 0 9 2 4 5 8

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 0 9 2 4 7 8

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 0 9 3 4 5 7

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .six 1 5 0 3 7 9

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 1 8 0 3 7 9

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .six 1 9 2 3 5 7

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .six 1 9 2 4 5 8

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .six 3 7 1 2 4 5

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .six 3 7 2 4 5 8

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 3 8 1 2 4 9

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .six 3 8 1 2 7 9

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .affine (2,3,5,8)

def clause135 : Clause := [(relation135.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 51],⟨areaIndex (2,7,8),false,(26813/100000)⟩⟩, .regular ⟨.polynomial 1,[3, 20],⟨areaIndex (4,7,8),false,(100387/500000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 59, 42],⟨areaIndex (0,2,7),false,(24799/50000)⟩⟩, .regular ⟨.polynomial 3,[20, 59, 42],⟨areaIndex (0,2,8),false,(24799/50000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 44, 40],⟨areaIndex (3,4,7),false,(30573/62500)⟩⟩, .regular ⟨.polynomial 5,[7, 41, 36],⟨areaIndex (4,7,9),false,(26789/62500)⟩⟩,
   .regular ⟨.polynomial 6,[73, 64, 70, 68, 24],⟨areaIndex (0,2,5),true,(96129/1000000)⟩⟩, .regular ⟨.polynomial 7,[69, 57, 67, 63, 21],⟨areaIndex (0,2,8),true,(4869/31250)⟩⟩,
   .regular ⟨.polynomial 8,[75, 54, 74, 57, 19],⟨areaIndex (0,1,9),true,(65013/500000)⟩⟩, .regular ⟨.polynomial 9,[76, 47, 71, 58, 24],⟨areaIndex (1,2,3),true,(145731/500000)⟩⟩,
   .regular ⟨.polynomial 10,[77, 44, 71, 59, 25],⟨areaIndex (1,2,4),true,(22859/125000)⟩⟩, .regular ⟨.polynomial 11,[78, 44, 4, 60, 26],⟨areaIndex (1,2,5),true,(26329/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(26329/200000)⟩, ⟨areaIndex (1,2,4),true,(22859/125000)⟩, ⟨areaIndex (1,2,3),true,(145731/500000)⟩,
   ⟨areaIndex (0,1,9),true,(65013/500000)⟩, ⟨areaIndex (0,2,8),true,(4869/31250)⟩, ⟨areaIndex (0,2,5),true,(96129/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(26789/62500)⟩, ⟨areaIndex (3,4,7),false,(30573/62500)⟩, ⟨areaIndex (0,2,8),false,(24799/50000)⟩,
   ⟨areaIndex (0,2,7),false,(24799/50000)⟩, ⟨areaIndex (4,7,8),false,(100387/500000)⟩, ⟨areaIndex (2,7,8),false,(26813/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[74, 48, 73, 52, 16],⟨areaIndex (0,2,7),true,(248983/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 17, 74, 53, 75],⟨areaIndex (2,4,7),false,(146373/250000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 48, 52, 50, 18],⟨areaIndex (2,7,9),true,(105077/1000000)⟩⟩, .regular ⟨.polynomial 14,[52, 45, 50, 48, 17],⟨areaIndex (2,5,8),true,(117727/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[75, 56, 73, 58, 33],⟨areaIndex (3,4,7),true,(23923/100000)⟩⟩, .regular ⟨.polynomial 16,[7, 46, 65, 59, 20],⟨areaIndex (1,3,4),true,(66927/125000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 46, 0, 52, 22],⟨areaIndex (1,4,9),true,(451231/1000000)⟩⟩, .regular ⟨.polynomial 18,[83, 52, 71, 7, 24],⟨areaIndex (0,2,5),true,(26059/250000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 49, 74, 68, 27],⟨areaIndex (0,3,5),true,(96643/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 48, 69, 54, 24],⟨areaIndex (1,5,9),true,(519897/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 7, 65, 58, 16],⟨areaIndex (1,2,7),true,(32233/250000)⟩⟩, .regular ⟨.polynomial 22,[79, 53, 73, 62, 19],⟨areaIndex (3,8,9),true,(104629/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(104629/1000000)⟩, ⟨areaIndex (1,2,7),true,(32233/250000)⟩, ⟨areaIndex (1,5,9),true,(519897/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(96643/1000000)⟩, ⟨areaIndex (0,2,5),true,(26059/250000)⟩, ⟨areaIndex (1,4,9),true,(451231/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(66927/125000)⟩, ⟨areaIndex (3,4,7),true,(23923/100000)⟩, ⟨areaIndex (2,5,8),true,(117727/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(105077/1000000)⟩, ⟨areaIndex (2,4,7),false,(146373/250000)⟩, ⟨areaIndex (0,2,7),true,(248983/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[16, 44, 75, 8, 23],⟨areaIndex (0,5,8),true,(47437/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 63, 80, 74, 40],⟨areaIndex (1,3,9),true,(129587/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 11, 69, 59, 36],⟨areaIndex (5,7,9),true,(221731/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 94, 63, 93, 67, 92, 31],⟨areaIndex (0,1,7),true,(63863/500000)⟩⟩,
   .regular ⟨.polynomial 27,[70, 3, 57, 20, 65, 84, 31],⟨areaIndex (0,4,8),true,(11777/125000)⟩⟩, .regular ⟨.polynomial 28,[71, 80, 65, 85, 69, 0, 24],⟨areaIndex (0,2,8),true,(202897/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[92, 73, 68, 2, 85, 7, 45],⟨areaIndex (1,3,7),true,(40487/250000)⟩⟩, .regular ⟨.polynomial 30,[1, 74, 61, 3, 81, 8, 46],⟨areaIndex (1,7,8),true,(19163/200000)⟩⟩,
   .regular ⟨.polynomial 31,[74, 75, 68, 6, 72, 13, 27],⟨areaIndex (1,2,9),true,(7291/25000)⟩⟩, .regular ⟨.polynomial 32,[77, 71, 76, 75, 14, 73, 27],⟨areaIndex (1,2,3),true,(15451/50000)⟩⟩,
   .regular ⟨.polynomial 33,[87, 69, 54, 95, 85, 71, 20],⟨areaIndex (0,5,8),true,(48371/500000)⟩⟩, .regular ⟨.polynomial 34,[55, 69, 54, 72, 8, 70, 21],⟨areaIndex (5,8,9),true,(162371/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(162371/1000000)⟩, ⟨areaIndex (0,5,8),true,(48371/500000)⟩, ⟨areaIndex (1,2,3),true,(15451/50000)⟩,
   ⟨areaIndex (1,2,9),true,(7291/25000)⟩, ⟨areaIndex (1,7,8),true,(19163/200000)⟩, ⟨areaIndex (1,3,7),true,(40487/250000)⟩,
   ⟨areaIndex (0,2,8),true,(202897/1000000)⟩, ⟨areaIndex (0,4,8),true,(11777/125000)⟩, ⟨areaIndex (0,1,7),true,(63863/500000)⟩,
   ⟨areaIndex (5,7,9),true,(221731/1000000)⟩, ⟨areaIndex (1,3,9),true,(129587/1000000)⟩, ⟨areaIndex (0,5,8),true,(47437/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[20, 64, 0, 78, 66, 65, 36],⟨areaIndex (3,4,8),true,(34047/200000)⟩⟩, .regular ⟨.polynomial 36,[26, 64, 71, 85, 4, 66, 40],⟨areaIndex (1,4,9),true,(55319/100000)⟩⟩,
   .regular ⟨.polynomial 37,[100, 61, 17, 73, 18, 1, 41],⟨areaIndex (0,4,8),true,(95299/1000000)⟩⟩, .regular ⟨.polynomial 38,[101, 60, 79, 0, 96, 74, 36],⟨areaIndex (3,4,8),true,(100157/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 63, 88, 75, 28, 0, 43],⟨areaIndex (1,4,8),true,(25099/200000)⟩⟩, .regular ⟨.polynomial 40,[102, 61, 76, 94, 11, 65, 42],⟨areaIndex (0,4,8),true,(100483/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[77, 15, 72, 66, 76, 62, 43],⟨areaIndex (4,8,9),true,(2659/15625)⟩⟩, .regular ⟨.polynomial 42,[102, 63, 72, 94, 97, 69, 41],⟨areaIndex (0,3,5),true,(155991/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[86, 63, 72, 76, 82, 65, 46],⟨areaIndex (3,7,8),true,(5111/50000)⟩⟩, .regular ⟨.polynomial 44,[82, 64, 67, 77, 79, 65, 45],⟨areaIndex (4,7,8),true,(94569/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[113, 71, 108, 89, 112, 31, 57],⟨areaIndex (0,7,9),true,(154107/1000000)⟩⟩, .regular ⟨.polynomial 46,[88, 90, 95, 32, 35, 72, 58],⟨areaIndex (5,7,9),true,(226809/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(226809/1000000)⟩, ⟨areaIndex (0,7,9),true,(154107/1000000)⟩, ⟨areaIndex (4,7,8),true,(94569/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(5111/50000)⟩, ⟨areaIndex (0,3,5),true,(155991/1000000)⟩, ⟨areaIndex (4,8,9),true,(2659/15625)⟩,
   ⟨areaIndex (0,4,8),true,(100483/1000000)⟩, ⟨areaIndex (1,4,8),true,(25099/200000)⟩, ⟨areaIndex (3,4,8),true,(100157/500000)⟩,
   ⟨areaIndex (0,4,8),true,(95299/1000000)⟩, ⟨areaIndex (1,4,9),true,(55319/100000)⟩, ⟨areaIndex (3,4,8),true,(34047/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[104, 99, 3],⟨areaIndex (0,3,7),true,(14411/50000)⟩⟩, .regular ⟨.polynomial 48,[105, 99, 25],⟨areaIndex (0,3,9),true,(290629/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 101, 4],⟨areaIndex (0,4,7),true,(72013/250000)⟩⟩, .regular ⟨.polynomial 50,[16, 102, 71],⟨areaIndex (0,5,7),true,(141371/500000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 102, 16],⟨areaIndex (0,5,9),true,(352113/1000000)⟩⟩, .regular ⟨.polynomial 52,[30, 22, 93],⟨areaIndex (1,2,3),true,(9597/25000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 97, 39],⟨areaIndex (1,2,9),true,(327009/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 23, 9],⟨areaIndex (1,4,7),true,(315879/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[96, 88, 11],⟨areaIndex (2,3,8),true,(14411/50000)⟩⟩, .regular ⟨.polynomial 56,[92, 89, 11],⟨areaIndex (2,4,7),true,(280569/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[42, 90, 78],⟨areaIndex (2,5,7),true,(303727/1000000)⟩⟩, .regular ⟨.polynomial 58,[59, 44, 11],⟨areaIndex (2,5,7),false,(546787/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(546787/1000000)⟩, ⟨areaIndex (2,5,7),true,(303727/1000000)⟩, ⟨areaIndex (2,4,7),true,(280569/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(14411/50000)⟩, ⟨areaIndex (1,4,7),true,(315879/1000000)⟩, ⟨areaIndex (1,2,9),true,(327009/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(9597/25000)⟩, ⟨areaIndex (0,5,9),true,(352113/1000000)⟩, ⟨areaIndex (0,5,7),true,(141371/500000)⟩,
   ⟨areaIndex (0,4,7),true,(72013/250000)⟩, ⟨areaIndex (0,3,9),true,(290629/1000000)⟩, ⟨areaIndex (0,3,7),true,(14411/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 59,[92, 45, 79],⟨areaIndex (2,8,9),true,(291077/1000000)⟩⟩, .support 60 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [9, 1] ⟨areaIndex (0,2,5),true,(65809/500000)⟩,
   .regular ⟨.polynomial 61,[8],⟨areaIndex (1,2,5),true,(9597/25000)⟩⟩, .regular ⟨.polynomial 62,[92],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 63,[106],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[83, 112, 121, 128, 119, 110, 94],⟨areaIndex (4,5,8),true,(11831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[83, 106, 17, 53, 127, 70],⟨areaIndex (2,4,7),false,(458987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,4, false⟩,[82, 52, 20, 54, 83, 80],⟨areaIndex (0,4,7),false,(22441/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,2, false⟩,[83, 53, 21, 55, 135, 13],⟨areaIndex (1,2,7),true,(657/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 23, 120, 27, 19, 97, 94],⟨areaIndex (3,8,9),true,(4761/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,7, false⟩,[83, 27, 120, 28, 42, 14, 113],⟨areaIndex (1,7,8),true,(62133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[82, 111, 40, 2, 116, 108, 100],⟨areaIndex (4,5,7),true,(49087/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(49087/500000)⟩, ⟨areaIndex (1,7,8),true,(62133/500000)⟩, ⟨areaIndex (3,8,9),true,(4761/40000)⟩,
   ⟨areaIndex (1,2,7),true,(657/5000)⟩, ⟨areaIndex (0,4,7),false,(22441/31250)⟩, ⟨areaIndex (2,4,7),false,(458987/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11831/125000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(9597/25000)⟩, ⟨areaIndex (0,2,5),true,(65809/500000)⟩, ⟨areaIndex (2,8,9),true,(291077/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,2, true⟩,[82, 57, 115, 3, 139, 87],⟨areaIndex (0,2,7),false,(26253/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[83, 58, 116, 4, 139, 135, 23],⟨areaIndex (0,3,7),true,(353653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[84, 59, 117, 5, 137, 44, 124],⟨areaIndex (0,7,8),true,(7001/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[85, 60, 118, 6, 12, 75],⟨areaIndex (2,5,7),false,(479791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[86, 61, 119, 7, 58, 118, 104],⟨areaIndex (3,4,7),true,(283491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[87, 62, 120, 8, 125, 118, 104],⟨areaIndex (3,5,7),true,(316651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[88, 63, 121, 9, 125, 21, 8],⟨areaIndex (3,7,8),true,(133143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,9, true⟩,[89, 64, 122, 10, 41, 113],⟨areaIndex (4,7,9),true,(2853/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[89, 40, 39, 127, 123, 105, 0],⟨areaIndex (7,8,9),true,(26769/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[85, 4, 23, 121, 143, 142],⟨areaIndex (0,2,7),true,(250247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[86, 5, 24, 122, 120, 116],⟨areaIndex (2,7,9),true,(52623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[87, 6, 25, 123, 87],⟨areaIndex (3,4,7),false,(487599/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(487599/1000000)⟩, ⟨areaIndex (2,7,9),true,(52623/500000)⟩, ⟨areaIndex (0,2,7),true,(250247/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(26769/250000)⟩, ⟨areaIndex (4,7,9),true,(2853/12500)⟩, ⟨areaIndex (3,7,8),true,(133143/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(316651/1000000)⟩, ⟨areaIndex (3,4,7),true,(283491/1000000)⟩, ⟨areaIndex (2,5,7),false,(479791/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(7001/62500)⟩, ⟨areaIndex (0,3,7),true,(353653/1000000)⟩, ⟨areaIndex (0,2,7),false,(26253/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[88, 7, 26, 124, 20, 113],⟨areaIndex (3,5,7),false,(251753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[89, 45, 120, 28, 152, 151, 150],⟨areaIndex (0,1,8),true,(29401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[90, 46, 121, 29, 23, 134, 131],⟨areaIndex (1,5,8),true,(117549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[23, 9, 28, 127, 154, 153, 151],⟨areaIndex (0,1,7),true,(31057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[24, 10, 29, 128, 105, 44],⟨areaIndex (0,3,7),false,(236163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,9, false⟩,[25, 11, 30, 129, 104, 39, 36],⟨areaIndex (0,7,9),false,(128507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[26, 12, 31, 130, 36, 27],⟨areaIndex (1,2,7),true,(167911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[27, 13, 32, 131, 102, 139],⟨areaIndex (1,3,7),false,(151231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[25, 46, 124, 127, 153, 41],⟨areaIndex (0,4,8),true,(4177/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[26, 47, 125, 128, 31, 147, 41],⟨areaIndex (0,5,8),true,(69701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[27, 48, 126, 129, 128, 14],⟨areaIndex (4,8,9),true,(47309/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[97, 0, 34, 130, 132, 128],⟨areaIndex (2,5,8),true,(59667/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(59667/500000)⟩, ⟨areaIndex (4,8,9),true,(47309/250000)⟩, ⟨areaIndex (0,5,8),true,(69701/500000)⟩,
   ⟨areaIndex (0,4,8),true,(4177/40000)⟩, ⟨areaIndex (1,3,7),false,(151231/500000)⟩, ⟨areaIndex (1,2,7),true,(167911/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(128507/500000)⟩, ⟨areaIndex (0,3,7),false,(236163/500000)⟩, ⟨areaIndex (0,1,7),true,(31057/200000)⟩,
   ⟨areaIndex (1,5,8),true,(117549/500000)⟩, ⟨areaIndex (0,1,8),true,(29401/250000)⟩, ⟨areaIndex (3,5,7),false,(251753/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[20, 116, 128, 0, 130, 118, 16],⟨areaIndex (4,8,9),true,(243131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[21, 117, 129, 1, 130, 49],⟨areaIndex (5,8,9),true,(190933/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[23, 130],⟨areaIndex (0,2,3),true,(355933/500000)⟩⟩, .regular ⟨.polynomial 64,[20, 53],⟨areaIndex (2,3,4),true,(367281/500000)⟩⟩,
   .regular ⟨.polynomial 65,[21, 120],⟨areaIndex (2,3,5),true,(732993/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 20],⟨areaIndex (2,4,9),true,(141699/200000)⟩⟩,
   .regular ⟨.polynomial 66,[122, 21],⟨areaIndex (2,5,9),true,(353463/500000)⟩⟩, .regular ⟨.polynomial 67,[17, 159, 150],⟨areaIndex (0,1,3),true,(75901/250000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 57, 21],⟨areaIndex (0,2,9),true,(637/1250)⟩⟩, .regular ⟨.polynomial 69,[161, 155, 35],⟨areaIndex (0,3,9),true,(12201/40000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 156, 9],⟨areaIndex (0,4,9),true,(110139/250000)⟩⟩, .regular ⟨.polynomial 71,[13, 32, 127],⟨areaIndex (0,5,7),true,(172209/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(172209/500000)⟩, ⟨areaIndex (0,4,9),true,(110139/250000)⟩, ⟨areaIndex (0,3,9),true,(12201/40000)⟩,
   ⟨areaIndex (0,2,9),true,(637/1250)⟩, ⟨areaIndex (0,1,3),true,(75901/250000)⟩, ⟨areaIndex (2,5,9),true,(353463/500000)⟩,
   ⟨areaIndex (2,4,9),true,(141699/200000)⟩, ⟨areaIndex (2,3,5),true,(732993/1000000)⟩, ⟨areaIndex (2,3,4),true,(367281/500000)⟩,
   ⟨areaIndex (0,2,3),true,(355933/500000)⟩, ⟨areaIndex (5,8,9),true,(190933/1000000)⟩, ⟨areaIndex (4,8,9),true,(243131/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[14, 158, 10],⟨areaIndex (0,5,9),true,(84667/200000)⟩⟩, .regular ⟨.polynomial 73,[18, 78, 149],⟨areaIndex (1,2,3),true,(422859/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[23, 39, 130],⟨areaIndex (1,5,7),true,(113091/250000)⟩⟩, .regular ⟨.polynomial 75,[151, 143, 32],⟨areaIndex (2,3,8),true,(319143/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[16, 144, 132],⟨areaIndex (2,5,7),true,(152667/500000)⟩⟩, .regular ⟨.polynomial 77,[145, 30, 32],⟨areaIndex (2,8,9),true,(152661/500000)⟩⟩,
   .regular ⟨.polynomial 78,[15, 39, 32, 170, 25],⟨areaIndex (0,2,8),true,(218097/1000000)⟩⟩, .regular ⟨.polynomial 79,[5, 152, 52, 15, 51],⟨areaIndex (1,2,4),true,(360549/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[6, 20, 53, 4, 52],⟨areaIndex (1,2,8),true,(19071/100000)⟩⟩, .regular ⟨.polynomial 13,[157, 15, 155, 59, 121],⟨areaIndex (2,7,9),true,(106811/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[155, 4, 153, 15, 120],⟨areaIndex (2,5,8),true,(12273/100000)⟩⟩, .regular ⟨.polynomial 16,[9, 148, 167, 19, 55],⟨areaIndex (1,3,4),true,(610153/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(610153/1000000)⟩, ⟨areaIndex (2,5,8),true,(12273/100000)⟩, ⟨areaIndex (2,7,9),true,(106811/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(19071/100000)⟩, ⟨areaIndex (1,2,4),true,(360549/1000000)⟩, ⟨areaIndex (0,2,8),true,(218097/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(152661/500000)⟩, ⟨areaIndex (2,5,7),true,(152667/500000)⟩, ⟨areaIndex (2,3,8),true,(319143/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(113091/250000)⟩, ⟨areaIndex (1,2,3),true,(422859/1000000)⟩, ⟨areaIndex (0,5,9),true,(84667/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 81,[4, 149, 165, 20, 129],⟨areaIndex (2,4,5),true,(125083/1000000)⟩⟩, .regular ⟨.polynomial 18,[185, 18, 12, 58, 126],⟨areaIndex (0,2,5),true,(117469/500000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 151, 176, 21, 57],⟨areaIndex (0,3,5),true,(11767/40000)⟩⟩, .regular ⟨.polynomial 20,[60, 150, 171, 20, 59],⟨areaIndex (1,5,9),true,(9138/15625)⟩⟩,
   .regular ⟨.polynomial 83,[36, 149, 50, 167, 32],⟨areaIndex (0,7,9),true,(78243/500000)⟩⟩, .regular ⟨.polynomial 83,[37, 150, 51, 168, 35],⟨areaIndex (1,3,7),true,(92079/500000)⟩⟩,
   .regular ⟨.polynomial 84,[52, 13, 18, 166, 41],⟨areaIndex (0,2,7),true,(69519/250000)⟩⟩, .regular ⟨.polynomial 85,[1, 14, 16, 167, 42],⟨areaIndex (1,2,7),true,(19523/100000)⟩⟩,
   .regular ⟨.polynomial 86,[163, 19, 31, 6, 14, 182, 130],⟨areaIndex (0,5,8),true,(31197/200000)⟩⟩, .regular ⟨.polynomial 27,[29, 0, 158, 14, 8, 185, 65],⟨areaIndex (0,4,8),true,(161517/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[30, 55, 72, 186, 170, 0, 46],⟨areaIndex (0,2,8),true,(25307/100000)⟩⟩, .regular ⟨.polynomial 87,[31, 6, 73, 25, 171, 24, 146],⟨areaIndex (3,4,7),true,(21749/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(21749/62500)⟩, ⟨areaIndex (0,2,8),true,(25307/100000)⟩, ⟨areaIndex (0,4,8),true,(161517/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31197/200000)⟩, ⟨areaIndex (1,2,7),true,(19523/100000)⟩, ⟨areaIndex (0,2,7),true,(69519/250000)⟩,
   ⟨areaIndex (1,3,7),true,(92079/500000)⟩, ⟨areaIndex (0,7,9),true,(78243/500000)⟩, ⟨areaIndex (1,5,9),true,(9138/15625)⟩,
   ⟨areaIndex (0,3,5),true,(11767/40000)⟩, ⟨areaIndex (0,2,5),true,(117469/500000)⟩, ⟨areaIndex (2,4,5),true,(125083/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 88,[31, 7, 19, 26, 172, 23, 147],⟨areaIndex (3,5,7),true,(356207/1000000)⟩⟩, .regular ⟨.polynomial 89,[20, 183, 153, 28, 14, 8, 145],⟨areaIndex (2,7,8),true,(10879/100000)⟩⟩,
   .regular ⟨.polynomial 90,[32, 198, 27, 71, 29, 179, 139],⟨areaIndex (0,2,4),true,(148877/500000)⟩⟩, .regular ⟨.polynomial 29,[36, 178, 173, 47, 29, 7, 150],⟨areaIndex (1,3,7),true,(20201/100000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 179, 22, 48, 186, 8, 151],⟨areaIndex (1,7,8),true,(128391/1000000)⟩⟩, .regular ⟨.polynomial 91,[26, 175, 180, 36, 13, 177, 148],⟨areaIndex (5,7,9),true,(30937/125000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 173, 158, 3, 63, 17, 71],⟨areaIndex (0,5,8),true,(160643/1000000)⟩⟩, .regular ⟨.polynomial 92,[195, 21, 189, 179, 33, 5, 66],⟨areaIndex (3,8,9),true,(61619/500000)⟩⟩,
   .regular ⟨.polynomial 93,[169, 23, 185, 28, 188, 175, 149],⟨areaIndex (2,5,8),true,(130733/1000000)⟩⟩, .regular ⟨.polynomial 94,[161, 41, 7, 170, 0, 9, 65],⟨areaIndex (3,4,8),true,(16143/62500)⟩⟩,
   .regular ⟨.polynomial 37,[43, 76, 19, 177, 20, 0, 78],⟨areaIndex (0,4,8),true,(21419/125000)⟩⟩, .regular ⟨.polynomial 38,[44, 97, 183, 0, 69, 178, 70],⟨areaIndex (3,4,8),true,(138253/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(138253/500000)⟩, ⟨areaIndex (0,4,8),true,(21419/125000)⟩, ⟨areaIndex (3,4,8),true,(16143/62500)⟩,
   ⟨areaIndex (2,5,8),true,(130733/1000000)⟩, ⟨areaIndex (3,8,9),true,(61619/500000)⟩, ⟨areaIndex (0,5,8),true,(160643/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(30937/125000)⟩, ⟨areaIndex (1,7,8),true,(128391/1000000)⟩, ⟨areaIndex (1,3,7),true,(20201/100000)⟩,
   ⟨areaIndex (0,2,4),true,(148877/500000)⟩, ⟨areaIndex (2,7,8),true,(10879/100000)⟩, ⟨areaIndex (3,5,7),true,(356207/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[34, 78, 192, 179, 81, 0, 80],⟨areaIndex (1,4,8),true,(46583/200000)⟩⟩, .regular ⟨.polynomial 40,[10, 165, 180, 37, 14, 73, 69],⟨areaIndex (0,4,8),true,(176257/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[46, 166, 181, 13, 34, 74, 70],⟨areaIndex (3,4,8),true,(276731/1000000)⟩⟩, .regular ⟨.polynomial 41,[182, 9, 33, 75, 45, 167, 71],⟨areaIndex (4,8,9),true,(123889/500000)⟩⟩,
   .regular ⟨.polynomial 96,[49, 168, 188, 9, 74, 7, 75],⟨areaIndex (3,5,8),true,(75811/250000)⟩⟩, .regular ⟨.polynomial 97,[49, 169, 178, 15, 28, 70, 85],⟨areaIndex (4,7,8),true,(20967/200000)⟩⟩,
   .regular ⟨.polynomial 45,[217, 175, 51, 193, 46, 32, 161],⟨areaIndex (0,7,9),true,(161283/1000000)⟩⟩, .regular ⟨.polynomial 98,[51, 194, 31, 33, 35, 176, 162],⟨areaIndex (4,7,9),true,(15693/62500)⟩⟩,
   .regular ⟨.polynomial 46,[51, 195, 200, 34, 89, 177, 163],⟨areaIndex (5,7,9),true,(134267/500000)⟩⟩, .regular ⟨.polynomial 99,[26, 79, 193],⟨areaIndex (0,2,3),true,(724729/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[210, 204, 14],⟨areaIndex (0,3,9),true,(154619/500000)⟩⟩, .regular ⟨.polynomial 100,[9, 205, 7],⟨areaIndex (0,4,9),true,(103407/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(103407/200000)⟩, ⟨areaIndex (0,3,9),true,(154619/500000)⟩, ⟨areaIndex (0,2,3),true,(724729/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(134267/500000)⟩, ⟨areaIndex (4,7,9),true,(15693/62500)⟩, ⟨areaIndex (0,7,9),true,(161283/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20967/200000)⟩, ⟨areaIndex (3,5,8),true,(75811/250000)⟩, ⟨areaIndex (4,8,9),true,(123889/500000)⟩,
   ⟨areaIndex (3,4,8),true,(276731/1000000)⟩, ⟨areaIndex (0,4,8),true,(176257/1000000)⟩, ⟨areaIndex (1,4,8),true,(46583/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[17, 81, 176],⟨areaIndex (0,5,7),true,(365659/1000000)⟩⟩, .regular ⟨.polynomial 52,[29, 21, 197],⟨areaIndex (1,2,3),true,(1532/3125)⟩⟩,
   .regular ⟨.polynomial 54,[13, 21, 8],⟨areaIndex (1,4,7),true,(466141/1000000)⟩⟩, .regular ⟨.polynomial 55,[199, 25, 80],⟨areaIndex (2,3,8),true,(334933/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[195, 26, 10],⟨areaIndex (2,4,7),true,(2453/8000)⟩⟩, .regular ⟨.polynomial 57,[20, 27, 181],⟨areaIndex (2,5,7),true,(332523/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 44, 9],⟨areaIndex (2,5,9),true,(176967/250000)⟩⟩, .regular ⟨.polynomial 59,[29, 45, 82],⟨areaIndex (2,8,9),true,(322677/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[6],⟨areaIndex (1,2,5),true,(1532/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[182, 205, 91, 38, 30, 169],⟨areaIndex (2,4,7),false,(386117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[183, 206, 92, 39, 44, 102],⟨areaIndex (2,5,7),false,(51887/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[184, 7, 223, 36, 12, 205],⟨areaIndex (3,8,9),true,(32323/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32323/250000)⟩, ⟨areaIndex (2,5,7),false,(51887/125000)⟩, ⟨areaIndex (2,4,7),false,(386117/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(1532/3125)⟩, ⟨areaIndex (2,8,9),true,(322677/1000000)⟩, ⟨areaIndex (2,5,9),true,(176967/250000)⟩,
   ⟨areaIndex (2,5,7),true,(332523/1000000)⟩, ⟨areaIndex (2,4,7),true,(2453/8000)⟩, ⟨areaIndex (2,3,8),true,(334933/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(466141/1000000)⟩, ⟨areaIndex (1,2,3),true,(1532/3125)⟩, ⟨areaIndex (0,5,7),true,(365659/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[185, 8, 224, 37, 222, 47, 197],⟨areaIndex (4,5,8),true,(96437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,7, false⟩,[182, 21, 219, 23, 81, 10, 212],⟨areaIndex (1,7,8),true,(151847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[180, 52, 213, 42, 66, 16, 15],⟨areaIndex (0,3,7),true,(9463/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[181, 53, 214, 43, 85, 40, 221],⟨areaIndex (0,7,8),true,(125587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[182, 54, 215, 44, 219, 12, 4],⟨areaIndex (3,7,8),true,(74023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[181, 24, 86, 220, 216, 198, 20],⟨areaIndex (7,8,9),true,(109487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[178, 42, 13, 214, 20, 39],⟨areaIndex (0,2,7),true,(1451/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, false⟩,[179, 43, 14, 215, 190, 20, 19],⟨areaIndex (0,7,9),false,(206007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[180, 44, 15, 216, 11, 224, 221],⟨areaIndex (1,5,7),true,(472829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[181, 45, 16, 217, 215, 75],⟨areaIndex (2,7,9),true,(877/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[182, 46, 17, 218, 182],⟨areaIndex (3,4,7),false,(461543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[183, 47, 18, 219, 115, 208],⟨areaIndex (3,5,7),false,(14877/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(14877/31250)⟩, ⟨areaIndex (3,4,7),false,(461543/1000000)⟩, ⟨areaIndex (2,7,9),true,(877/8000)⟩,
   ⟨areaIndex (1,5,7),true,(472829/1000000)⟩, ⟨areaIndex (0,7,9),false,(206007/1000000)⟩, ⟨areaIndex (0,2,7),true,(1451/5000)⟩,
   ⟨areaIndex (7,8,9),true,(109487/1000000)⟩, ⟨areaIndex (3,7,8),true,(74023/500000)⟩, ⟨areaIndex (0,7,8),true,(125587/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(9463/25000)⟩, ⟨areaIndex (1,7,8),true,(151847/1000000)⟩, ⟨areaIndex (4,5,8),true,(96437/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[184, 33, 215, 20, 184],⟨areaIndex (3,4,8),false,(86647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[185, 34, 216, 21, 117, 210],⟨areaIndex (3,5,8),false,(210061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[118, 49, 20, 222, 249, 78, 246],⟨areaIndex (0,1,7),true,(170211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[119, 50, 21, 223, 200, 60],⟨areaIndex (0,3,7),false,(2153/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[120, 51, 22, 224, 26, 19],⟨areaIndex (1,2,7),true,(114999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[121, 52, 23, 225, 196, 233],⟨areaIndex (1,3,7),false,(4396/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[122, 37, 45, 26, 253, 82, 250],⟨areaIndex (0,1,8),true,(30839/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[21, 37, 53, 222, 65, 241, 30],⟨areaIndex (0,5,8),true,(19721/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,5, true⟩,[22, 38, 54, 223, 23, 233, 11],⟨areaIndex (1,5,8),true,(298923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[23, 39, 55, 224, 87, 37],⟨areaIndex (4,8,9),true,(252841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[192, 0, 26, 225, 69, 27],⟨areaIndex (2,5,8),true,(132637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[24, 211, 57, 0, 231, 11],⟨areaIndex (3,7,8),false,(196451/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(196451/1000000)⟩, ⟨areaIndex (2,5,8),true,(132637/1000000)⟩, ⟨areaIndex (4,8,9),true,(252841/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(298923/1000000)⟩, ⟨areaIndex (0,5,8),true,(19721/100000)⟩, ⟨areaIndex (0,1,8),true,(30839/250000)⟩,
   ⟨areaIndex (1,3,7),false,(4396/15625)⟩, ⟨areaIndex (1,2,7),true,(114999/500000)⟩, ⟨areaIndex (0,3,7),false,(2153/5000)⟩,
   ⟨areaIndex (0,1,7),true,(170211/1000000)⟩, ⟨areaIndex (3,5,8),false,(210061/500000)⟩, ⟨areaIndex (3,4,8),false,(86647/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[25, 212, 58, 1, 29, 39],⟨areaIndex (5,8,9),true,(244399/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 43],⟨areaIndex (2,3,4),true,(759731/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[44, 20],⟨areaIndex (2,4,9),true,(180293/250000)⟩⟩, .regular ⟨.polynomial 67,[8, 251, 242],⟨areaIndex (0,1,3),true,(77339/250000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 25, 236],⟨areaIndex (0,2,3),true,(19043/25000)⟩⟩, .regular ⟨.polynomial 2,[214, 26, 237],⟨areaIndex (0,2,7),false,(19823/50000)⟩⟩,
   .regular ⟨.polynomial 69,[254, 248, 30],⟨areaIndex (0,3,9),true,(78823/250000)⟩⟩, .regular ⟨.polynomial 101,[53, 27, 49],⟨areaIndex (0,4,7),true,(406679/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[12, 28, 220],⟨areaIndex (0,5,7),true,(415797/1000000)⟩⟩, .regular ⟨.polynomial 72,[13, 251, 8],⟨areaIndex (0,5,9),true,(534609/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 66, 242],⟨areaIndex (1,2,3),true,(32813/62500)⟩⟩, .regular ⟨.polynomial 74,[14, 33, 223],⟨areaIndex (1,5,7),true,(54377/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(54377/100000)⟩, ⟨areaIndex (1,2,3),true,(32813/62500)⟩, ⟨areaIndex (0,5,9),true,(534609/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(415797/1000000)⟩, ⟨areaIndex (0,4,7),true,(406679/1000000)⟩, ⟨areaIndex (0,3,9),true,(78823/250000)⟩,
   ⟨areaIndex (0,2,7),false,(19823/50000)⟩, ⟨areaIndex (0,2,3),true,(19043/25000)⟩, ⟨areaIndex (0,1,3),true,(77339/250000)⟩,
   ⟨areaIndex (2,4,9),true,(180293/250000)⟩, ⟨areaIndex (2,3,4),true,(759731/1000000)⟩, ⟨areaIndex (5,8,9),true,(244399/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 102,[244, 42, 71],⟨areaIndex (2,3,5),true,(78173/100000)⟩⟩, .regular ⟨.polynomial 75,[245, 71, 32],⟨areaIndex (2,3,8),true,(87459/250000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 72, 226],⟨areaIndex (2,5,7),true,(334427/1000000)⟩⟩, .regular ⟨.polynomial 77,[73, 29, 33],⟨areaIndex (2,8,9),true,(163951/500000)⟩⟩,
   .regular ⟨.polynomial 103,[12, 57, 25, 9, 24],⟨areaIndex (0,1,9),true,(240501/1000000)⟩⟩, .regular ⟨.polynomial 78,[12, 37, 34, 265, 25],⟨areaIndex (0,2,8),true,(71209/250000)⟩⟩,
   .regular ⟨.polynomial 79,[7, 89, 45, 16, 146],⟨areaIndex (1,2,4),true,(483043/1000000)⟩⟩, .regular ⟨.polynomial 104,[6, 246, 5, 90, 215],⟨areaIndex (2,5,8),true,(67617/500000)⟩⟩,
   .regular ⟨.polynomial 105,[89, 252, 41, 7, 229],⟨areaIndex (3,5,7),true,(186213/500000)⟩⟩, .regular ⟨.polynomial 81,[2, 242, 258, 19, 222],⟨areaIndex (2,4,5),true,(140833/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[243, 234, 1, 45, 32],⟨areaIndex (4,5,7),true,(4243/40000)⟩⟩, .regular ⟨.polynomial 83,[32, 240, 44, 258, 29],⟨areaIndex (0,7,9),true,(90693/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(90693/500000)⟩, ⟨areaIndex (4,5,7),true,(4243/40000)⟩, ⟨areaIndex (2,4,5),true,(140833/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(186213/500000)⟩, ⟨areaIndex (2,5,8),true,(67617/500000)⟩, ⟨areaIndex (1,2,4),true,(483043/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(71209/250000)⟩, ⟨areaIndex (0,1,9),true,(240501/1000000)⟩, ⟨areaIndex (2,8,9),true,(163951/500000)⟩,
   ⟨areaIndex (2,5,7),true,(334427/1000000)⟩, ⟨areaIndex (2,3,8),true,(87459/250000)⟩, ⟨areaIndex (2,3,5),true,(78173/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 83,[33, 241, 45, 259, 40],⟨areaIndex (1,3,7),true,(247719/1000000)⟩⟩, .regular ⟨.polynomial 107,[46, 56, 17, 257, 19],⟨areaIndex (3,4,7),true,(388147/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[20, 39, 18, 258, 47],⟨areaIndex (2,4,7),false,(767/2000)⟩⟩, .regular ⟨.polynomial 84,[48, 12, 18, 259, 39],⟨areaIndex (0,2,7),true,(34713/100000)⟩⟩,
   .regular ⟨.polynomial 84,[49, 13, 19, 260, 22],⟨areaIndex (3,5,7),true,(41683/100000)⟩⟩, .regular ⟨.polynomial 84,[23, 41, 20, 261, 50],⟨areaIndex (2,5,7),false,(396469/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[24, 30, 50, 262, 51],⟨areaIndex (2,7,8),false,(87453/500000)⟩⟩, .regular ⟨.polynomial 109,[52, 243, 51, 2, 31],⟨areaIndex (0,5,7),true,(222831/500000)⟩⟩,
   .regular ⟨.polynomial 85,[7, 17, 20, 264, 44],⟨areaIndex (1,2,7),true,(70061/250000)⟩⟩, .regular ⟨.polynomial 110,[21, 250, 268, 4, 39],⟨areaIndex (5,7,9),true,(79383/250000)⟩⟩,
   .regular ⟨.polynomial 111,[266, 0, 19, 251, 46],⟨areaIndex (2,7,9),true,(127361/1000000)⟩⟩, .regular ⟨.polynomial 112,[9, 247, 54, 12, 47],⟨areaIndex (4,7,8),true,(27203/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(27203/250000)⟩, ⟨areaIndex (2,7,9),true,(127361/1000000)⟩, ⟨areaIndex (5,7,9),true,(79383/250000)⟩,
   ⟨areaIndex (1,2,7),true,(70061/250000)⟩, ⟨areaIndex (0,5,7),true,(222831/500000)⟩, ⟨areaIndex (2,7,8),false,(87453/500000)⟩,
   ⟨areaIndex (2,5,7),false,(396469/1000000)⟩, ⟨areaIndex (3,5,7),true,(41683/100000)⟩, ⟨areaIndex (0,2,7),true,(34713/100000)⟩,
   ⟨areaIndex (2,4,7),false,(767/2000)⟩, ⟨areaIndex (3,4,7),true,(388147/1000000)⟩, ⟨areaIndex (1,3,7),true,(247719/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 113,[284, 58, 56, 275, 36],⟨areaIndex (0,1,8),true,(131337/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 249, 57, 17, 6],⟨areaIndex (0,5,8),true,(31069/125000)⟩⟩,
   .regular ⟨.polynomial 114,[24, 61, 265, 81, 49],⟨areaIndex (2,5,8),true,(17871/125000)⟩⟩, .regular ⟨.polynomial 115,[25, 251, 0, 58, 49],⟨areaIndex (2,7,8),true,(127821/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[23, 257, 33, 275, 56],⟨areaIndex (1,3,9),true,(250907/1000000)⟩⟩, .regular ⟨.polynomial 117,[258, 300, 276, 36, 0, 13, 47],⟨areaIndex (0,2,9),true,(148027/250000)⟩⟩,
   .regular ⟨.polynomial 117,[48, 249, 259, 301, 277, 37, 14],⟨areaIndex (1,3,9),false,(333489/1000000)⟩⟩, .regular ⟨.polynomial 118,[10, 36, 8, 39, 278, 38, 51],⟨areaIndex (1,2,9),true,(461213/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[33, 286, 274, 7, 0, 292, 1],⟨areaIndex (0,2,8),true,(311653/1000000)⟩⟩, .regular ⟨.polynomial 120,[12, 287, 10, 8, 280, 0, 247],⟨areaIndex (0,7,8),true,(133543/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[33, 0, 31, 294, 278, 8, 58],⟨areaIndex (0,2,8),true,(83293/250000)⟩⟩, .regular ⟨.polynomial 122,[45, 37, 268, 5, 25, 40, 175],⟨areaIndex (0,4,9),true,(557473/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(557473/1000000)⟩, ⟨areaIndex (0,2,8),true,(83293/250000)⟩, ⟨areaIndex (0,7,8),true,(133543/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(311653/1000000)⟩, ⟨areaIndex (1,2,9),true,(461213/1000000)⟩, ⟨areaIndex (1,3,9),false,(333489/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(148027/250000)⟩, ⟨areaIndex (1,3,9),true,(250907/1000000)⟩, ⟨areaIndex (2,7,8),true,(127821/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(17871/125000)⟩, ⟨areaIndex (0,5,8),true,(31069/125000)⟩, ⟨areaIndex (0,1,8),true,(131337/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 87,[46, 24, 79, 41, 280, 0, 255],⟨areaIndex (3,4,7),true,(412573/1000000)⟩⟩, .regular ⟨.polynomial 88,[36, 25, 34, 42, 281, 39, 256],⟨areaIndex (3,5,7),true,(42789/100000)⟩⟩,
   .regular ⟨.polynomial 88,[37, 26, 35, 43, 282, 40, 62],⟨areaIndex (0,2,9),true,(155943/250000)⟩⟩, .regular ⟨.polynomial 123,[283, 293, 11, 44, 37, 27, 258],⟨areaIndex (3,7,8),true,(161967/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[30, 294, 75, 1, 279, 42, 257],⟨areaIndex (2,5,8),true,(7217/50000)⟩⟩, .regular ⟨.polynomial 125,[84, 295, 17, 2, 280, 29, 258],⟨areaIndex (2,7,8),true,(6647/50000)⟩⟩,
   .regular ⟨.polynomial 89,[39, 296, 266, 3, 1, 30, 23],⟨areaIndex (0,5,9),true,(26367/40000)⟩⟩, .regular ⟨.polynomial 126,[276, 31, 32, 48, 6, 0, 67],⟨areaIndex (0,4,9),true,(676949/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[53, 312, 0, 83, 5, 293, 253],⟨areaIndex (0,2,4),true,(119749/250000)⟩⟩, .regular ⟨.polynomial 127,[274, 313, 33, 297, 50, 45, 65],⟨areaIndex (1,5,9),true,(713047/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[53, 293, 288, 67, 51, 25, 265],⟨areaIndex (1,3,7),true,(126101/500000)⟩⟩, .regular ⟨.polynomial 30,[12, 294, 43, 68, 301, 26, 266],⟨areaIndex (1,7,8),true,(81311/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(81311/500000)⟩, ⟨areaIndex (1,3,7),true,(126101/500000)⟩, ⟨areaIndex (1,5,9),true,(713047/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(119749/250000)⟩, ⟨areaIndex (0,4,9),true,(676949/1000000)⟩, ⟨areaIndex (0,5,9),true,(26367/40000)⟩,
   ⟨areaIndex (2,7,8),true,(6647/50000)⟩, ⟨areaIndex (2,5,8),true,(7217/50000)⟩, ⟨areaIndex (3,7,8),true,(161967/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(155943/250000)⟩, ⟨areaIndex (3,5,7),true,(42789/100000)⟩, ⟨areaIndex (3,4,7),true,(412573/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 128,[277, 23, 36, 299, 53, 0, 68],⟨areaIndex (1,8,9),true,(37323/200000)⟩⟩, .regular ⟨.polynomial 129,[48, 296, 46, 20, 293, 3, 73],⟨areaIndex (1,2,9),true,(93653/200000)⟩⟩,
   .regular ⟨.polynomial 130,[40, 1, 85, 0, 289, 4, 260],⟨areaIndex (2,5,8),true,(38543/250000)⟩⟩, .regular ⟨.polynomial 33,[31, 290, 275, 6, 17, 41, 36],⟨areaIndex (0,5,8),true,(273273/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[312, 29, 306, 296, 57, 10, 58],⟨areaIndex (3,8,9),true,(78707/500000)⟩⟩, .regular ⟨.polynomial 94,[277, 63, 11, 286, 2, 16, 35],⟨areaIndex (3,4,8),true,(92457/250000)⟩⟩,
   .regular ⟨.polynomial 131,[44, 7, 303, 298, 93, 17, 78],⟨areaIndex (1,2,4),true,(520271/1000000)⟩⟩, .regular ⟨.polynomial 132,[45, 15, 90, 299, 294, 17, 80],⟨areaIndex (2,5,8),true,(2423/15625)⟩⟩,
   .regular ⟨.polynomial 133,[1, 3, 65, 307, 6, 2, 266],⟨areaIndex (2,3,8),true,(180271/500000)⟩⟩, .regular ⟨.polynomial 134,[36, 4, 34, 308, 304, 0, 271],⟨areaIndex (3,7,8),true,(33301/200000)⟩⟩,
   .regular ⟨.polynomial 96,[65, 282, 302, 6, 91, 2, 64],⟨areaIndex (3,5,8),true,(390839/1000000)⟩⟩, .regular ⟨.polynomial 135,[199, 3, 0],⟨areaIndex (2,3,8),false,(361089/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(361089/1000000)⟩, ⟨areaIndex (3,5,8),true,(390839/1000000)⟩, ⟨areaIndex (3,7,8),true,(33301/200000)⟩,
   ⟨areaIndex (2,3,8),true,(180271/500000)⟩, ⟨areaIndex (2,5,8),true,(2423/15625)⟩, ⟨areaIndex (1,2,4),true,(520271/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(92457/250000)⟩, ⟨areaIndex (3,8,9),true,(78707/500000)⟩, ⟨areaIndex (0,5,8),true,(273273/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(38543/250000)⟩, ⟨areaIndex (1,2,9),true,(93653/200000)⟩, ⟨areaIndex (1,8,9),true,(37323/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 55,[0, 18, 2],⟨areaIndex (2,3,7),false,(15411/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(15411/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  exact false_of_endpoints (l := 305) (u := 0)
    (index := areaIndex (2,3,7)) (low := (93/1000))
    (high := (15411/250000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmmpStage0
