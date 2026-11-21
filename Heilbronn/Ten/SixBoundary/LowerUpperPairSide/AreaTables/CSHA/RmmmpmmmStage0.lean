module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmmmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (0,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(87867289251/100000000000)⟩, ⟨areaIndex (2,5,7),false,(32645456473/50000000000)⟩, ⟨areaIndex (2,4,9),false,(80062383501/100000000000)⟩,
   ⟨areaIndex (2,3,9),false,(158502894711/500000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (2,3,4),false,(430583717/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(388619623/400000000)⟩, ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,3,9),false,(1037834203/2000000000)⟩,
   ⟨areaIndex (1,3,4),false,(1787/2000)⟩, ⟨areaIndex (0,5,9),false,(873189/1000000)⟩, ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩,
   ⟨areaIndex (0,3,9),false,(580769/1000000)⟩, ⟨areaIndex (0,3,4),false,(1624320693/2000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(86797969569/100000000000)⟩, ⟨areaIndex (0,1,9),false,(17282485647/25000000000)⟩, ⟨areaIndex (0,1,5),false,(175695231879/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(76137920507/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(213/2000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13997/20000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(213/2000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(13997/20000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(30152764691/200000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(22355258047/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(213/2000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (158502894711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1037834203/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1624320693/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86797969569/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (17282485647/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (175695231879/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13997/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation5 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 2 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 9 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 1 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 0 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 1 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 5 7 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 7 0 2 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 2 4 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 3 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 1 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 2 4 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,5,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,1,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,4,9) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,5,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,5,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,5,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,8,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 9 2 3 4 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 5 0 2 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 3 4 7 8 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 3 5 7 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 8 1 3 4 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 4 8 0 2 3 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 4 8 1 2 3 5

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (1,5,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,7,8,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def terms75 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .fan (1,5,9) 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 9 2 5 7 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 8 1 4 5 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,4,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,4,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,4,9) 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨9,1,5,7,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 7 8 2 3 4 5

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (2,3,5) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 0 8 2 3 5 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,2,4,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (1,5,7,8)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (1,5,7,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 1 9 2 4 5 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (1,4,7,8)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (1,5,7) 8

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .fan (1,8,9) 7

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 5 8 0 1 7 9

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (2,3,4,7)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (3,4,7,9)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨9,1,4,5,8⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 53],⟨areaIndex (2,7,8),false,(26813/100000)⟩⟩, .regular ⟨.polynomial 1,[3, 20],⟨areaIndex (4,7,8),false,(100387/500000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 61, 39],⟨areaIndex (0,2,7),false,(24799/50000)⟩⟩, .regular ⟨.polynomial 3,[18, 61, 39],⟨areaIndex (0,2,8),false,(24799/50000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 41, 37],⟨areaIndex (3,4,7),false,(30573/62500)⟩⟩, .regular ⟨.polynomial 5,[68, 56, 66, 63, 17],⟨areaIndex (0,2,8),true,(4869/31250)⟩⟩,
   .regular ⟨.polynomial 6,[74, 45, 68, 56, 21],⟨areaIndex (1,2,4),true,(18277/125000)⟩⟩, .regular ⟨.polynomial 7,[70, 40, 69, 44, 12],⟨areaIndex (0,2,7),true,(248983/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 13, 70, 45, 71],⟨areaIndex (2,4,7),false,(146373/250000)⟩⟩, .regular ⟨.polynomial 8,[59, 42, 2, 46, 14],⟨areaIndex (1,2,7),true,(5309/50000)⟩⟩,
   .regular ⟨.polynomial 9,[47, 41, 45, 43, 15],⟨areaIndex (2,7,9),true,(105077/1000000)⟩⟩, .regular ⟨.polynomial 10,[45, 38, 43, 40, 13],⟨areaIndex (2,5,8),true,(117727/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(117727/1000000)⟩, ⟨areaIndex (2,7,9),true,(105077/1000000)⟩, ⟨areaIndex (1,2,7),true,(5309/50000)⟩,
   ⟨areaIndex (2,4,7),false,(146373/250000)⟩, ⟨areaIndex (0,2,7),true,(248983/1000000)⟩, ⟨areaIndex (1,2,4),true,(18277/125000)⟩,
   ⟨areaIndex (0,2,8),true,(4869/31250)⟩, ⟨areaIndex (3,4,7),false,(30573/62500)⟩, ⟨areaIndex (0,2,8),false,(24799/50000)⟩,
   ⟨areaIndex (0,2,7),false,(24799/50000)⟩, ⟨areaIndex (4,7,8),false,(100387/500000)⟩, ⟨areaIndex (2,7,8),false,(26813/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[61, 37, 58, 38, 21],⟨areaIndex (3,5,9),true,(101883/1000000)⟩⟩, .regular ⟨.polynomial 12,[71, 40, 64, 49, 9],⟨areaIndex (3,8,9),true,(104629/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 34, 67, 2, 13],⟨areaIndex (0,5,8),true,(47437/500000)⟩⟩, .regular ⟨.polynomial 14,[3, 34, 42, 35, 14],⟨areaIndex (5,8,9),true,(137603/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 5, 68, 45, 30],⟨areaIndex (5,7,9),true,(67621/500000)⟩⟩, .regular ⟨.polynomial 16,[56, 2, 43, 11, 51, 75, 21],⟨areaIndex (0,4,8),true,(11777/125000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 71, 51, 76, 55, 0, 13],⟨areaIndex (0,2,8),true,(202897/1000000)⟩⟩, .regular ⟨.polynomial 18,[57, 71, 49, 76, 56, 73, 33],⟨areaIndex (3,5,7),true,(121667/500000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 82, 72, 13, 84, 53, 22],⟨areaIndex (0,1,7),true,(140177/1000000)⟩⟩, .regular ⟨.polynomial 20,[76, 53, 41, 83, 74, 55, 12],⟨areaIndex (0,5,8),true,(48371/500000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 15, 62, 56, 65, 54, 24],⟨areaIndex (1,5,8),true,(142857/1000000)⟩⟩, .regular ⟨.polynomial 22,[43, 54, 42, 57, 6, 55, 14],⟨areaIndex (5,8,9),true,(148633/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(148633/1000000)⟩, ⟨areaIndex (1,5,8),true,(142857/1000000)⟩, ⟨areaIndex (0,5,8),true,(48371/500000)⟩,
   ⟨areaIndex (0,1,7),true,(140177/1000000)⟩, ⟨areaIndex (3,5,7),true,(121667/500000)⟩, ⟨areaIndex (0,2,8),true,(202897/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(11777/125000)⟩, ⟨areaIndex (5,7,9),true,(67621/500000)⟩, ⟨areaIndex (5,8,9),true,(137603/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47437/500000)⟩, ⟨areaIndex (3,8,9),true,(104629/1000000)⟩, ⟨areaIndex (3,5,9),true,(101883/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[86, 44, 56, 79, 5, 46, 25],⟨areaIndex (0,4,8),true,(100483/1000000)⟩⟩, .regular ⟨.polynomial 24,[57, 8, 52, 47, 56, 45, 26],⟨areaIndex (4,8,9),true,(157857/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 46, 52, 79, 82, 50, 24],⟨areaIndex (0,3,5),true,(155991/1000000)⟩⟩, .regular ⟨.polynomial 26,[76, 46, 14, 69, 73, 47, 33],⟨areaIndex (3,7,8),true,(103451/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[62, 47, 49, 56, 59, 48, 28],⟨areaIndex (4,7,8),true,(94569/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 81, 70],⟨areaIndex (0,1,9),true,(326177/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[88, 83, 2],⟨areaIndex (0,3,7),true,(289451/1000000)⟩⟩, .regular ⟨.polynomial 30,[89, 82, 17],⟨areaIndex (0,3,9),true,(290629/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 85, 3],⟨areaIndex (0,4,7),true,(72013/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 84, 7],⟨areaIndex (0,4,9),true,(17567/50000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 87, 54],⟨areaIndex (0,5,7),true,(141371/500000)⟩⟩, .regular ⟨.polynomial 34,[13, 86, 11],⟨areaIndex (0,5,9),true,(2707/8000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(2707/8000)⟩, ⟨areaIndex (0,5,7),true,(141371/500000)⟩, ⟨areaIndex (0,4,9),true,(17567/50000)⟩,
   ⟨areaIndex (0,4,7),true,(72013/250000)⟩, ⟨areaIndex (0,3,9),true,(290629/1000000)⟩, ⟨areaIndex (0,3,7),true,(289451/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(326177/1000000)⟩, ⟨areaIndex (4,7,8),true,(94569/1000000)⟩, ⟨areaIndex (3,7,8),true,(103451/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(155991/1000000)⟩, ⟨areaIndex (4,8,9),true,(157857/1000000)⟩, ⟨areaIndex (0,4,8),true,(100483/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[26, 84, 73],⟨areaIndex (1,2,3),true,(14609/50000)⟩⟩, .regular ⟨.polynomial 36,[41, 74, 17],⟨areaIndex (2,5,7),false,(621429/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[75, 66, 10],⟨areaIndex (2,3,8),true,(289451/1000000)⟩⟩, .regular ⟨.polynomial 38,[71, 67, 10],⟨areaIndex (2,4,7),true,(280569/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 68, 60],⟨areaIndex (2,5,7),true,(303727/1000000)⟩⟩, .regular ⟨.polynomial 40,[69, 30, 60],⟨areaIndex (2,8,9),true,(291077/1000000)⟩⟩,
   .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [7, 4] ⟨areaIndex (0,2,5),true,(27747/250000)⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (1,2,5),true,(14609/50000)⟩⟩,
   .regular ⟨.polynomial 43,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 44,[84],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[64, 93, 104, 111, 102, 91, 72],⟨areaIndex (4,5,8),true,(11831/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[63, 88, 99, 26, 64, 57],⟨areaIndex (0,5,7),false,(685523/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(685523/1000000)⟩, ⟨areaIndex (4,5,8),true,(11831/125000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(14609/50000)⟩, ⟨areaIndex (0,2,5),true,(27747/250000)⟩,
   ⟨areaIndex (2,8,9),true,(291077/1000000)⟩, ⟨areaIndex (2,5,7),true,(303727/1000000)⟩, ⟨areaIndex (2,4,7),true,(280569/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(289451/1000000)⟩, ⟨areaIndex (2,5,7),false,(621429/1000000)⟩, ⟨areaIndex (1,2,3),true,(14609/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[64, 89, 100, 27, 114, 54],⟨areaIndex (1,5,7),false,(139527/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[64, 86, 18, 41, 111, 54],⟨areaIndex (2,4,7),false,(228883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[65, 87, 19, 42, 7, 5],⟨areaIndex (2,5,7),false,(61933/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[66, 88, 20, 43, 111, 90],⟨areaIndex (3,4,7),true,(123793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[67, 89, 21, 44, 25, 90],⟨areaIndex (3,5,7),true,(250097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[68, 90, 22, 45, 109, 87, 79],⟨areaIndex (4,5,7),true,(97501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[69, 15, 112, 35, 22, 89],⟨areaIndex (3,8,9),true,(53441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,9, true⟩,[69, 44, 107, 47, 21, 86],⟨areaIndex (4,7,9),true,(29239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[70, 45, 108, 48, 20, 85],⟨areaIndex (5,7,9),true,(18029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[69, 2, 108, 115, 73, 65],⟨areaIndex (1,8,9),false,(138249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[70, 3, 109, 116, 72, 61],⟨areaIndex (2,8,9),false,(209/400)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[11, 79, 112, 37, 27, 46, 82],⟨areaIndex (3,8,9),true,(15127/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15127/125000)⟩, ⟨areaIndex (2,8,9),false,(209/400)⟩, ⟨areaIndex (1,8,9),false,(138249/250000)⟩,
   ⟨areaIndex (5,7,9),true,(18029/125000)⟩, ⟨areaIndex (4,7,9),true,(29239/200000)⟩, ⟨areaIndex (3,8,9),true,(53441/500000)⟩,
   ⟨areaIndex (4,5,7),true,(97501/1000000)⟩, ⟨areaIndex (3,5,7),true,(250097/1000000)⟩, ⟨areaIndex (3,4,7),true,(123793/500000)⟩,
   ⟨areaIndex (2,5,7),false,(61933/125000)⟩, ⟨areaIndex (2,4,7),false,(228883/500000)⟩, ⟨areaIndex (1,5,7),false,(139527/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[11, 80, 102, 37, 104, 81, 4],⟨areaIndex (4,8,9),true,(18401/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[3, 80, 102, 103, 105, 0],⟨areaIndex (4,7,9),true,(147659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[67, 10, 22, 99, 125, 124],⟨areaIndex (0,2,7),true,(250247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[68, 11, 23, 100, 98, 94],⟨areaIndex (2,7,9),true,(52623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[69, 12, 24, 101, 69],⟨areaIndex (3,4,7),false,(487599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[20, 12, 24, 102, 28, 21],⟨areaIndex (1,2,7),true,(127801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[16, 37, 94, 98, 128, 33],⟨areaIndex (0,4,8),true,(1636/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[17, 38, 95, 99, 24, 123, 32],⟨areaIndex (0,5,8),true,(4227/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[70, 6, 4, 28, 136, 135, 38],⟨areaIndex (0,1,7),true,(22061/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[71, 8, 27, 101, 25, 114, 112],⟨areaIndex (1,5,8),true,(217419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[72, 9, 28, 102, 104, 99],⟨areaIndex (2,5,8),true,(59667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[73, 10, 29, 103, 71, 92],⟨areaIndex (5,8,9),false,(423343/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(423343/1000000)⟩, ⟨areaIndex (2,5,8),true,(59667/500000)⟩, ⟨areaIndex (1,5,8),true,(217419/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(22061/125000)⟩, ⟨areaIndex (0,5,8),true,(4227/31250)⟩, ⟨areaIndex (0,4,8),true,(1636/15625)⟩,
   ⟨areaIndex (1,2,7),true,(127801/1000000)⟩, ⟨areaIndex (3,4,7),false,(487599/1000000)⟩, ⟨areaIndex (2,7,9),true,(52623/500000)⟩,
   ⟨areaIndex (0,2,7),true,(250247/1000000)⟩, ⟨areaIndex (4,7,9),true,(147659/1000000)⟩, ⟨areaIndex (4,8,9),true,(18401/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[21, 92, 100, 1, 111, 98, 20],⟨areaIndex (3,4,8),true,(243041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[22, 93, 101, 2, 104, 94, 11],⟨areaIndex (4,8,9),true,(109487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[23, 94, 102, 3, 103, 17],⟨areaIndex (5,8,9),true,(41251/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[16, 94, 11, 103, 104, 0],⟨areaIndex (5,7,9),true,(156761/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 47],⟨areaIndex (2,3,4),true,(70487/100000)⟩⟩, .regular ⟨.polynomial 46,[49, 97],⟨areaIndex (2,3,5),true,(703301/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[49, 97],⟨areaIndex (2,4,9),true,(694419/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 131, 120],⟨areaIndex (0,1,9),true,(45311/125000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 132, 16],⟨areaIndex (0,2,9),true,(448493/1000000)⟩⟩, .regular ⟨.polynomial 49,[139, 132, 21],⟨areaIndex (0,3,9),true,(38377/125000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 133, 8],⟨areaIndex (0,4,9),true,(208339/500000)⟩⟩, .regular ⟨.polynomial 51,[15, 136, 103],⟨areaIndex (0,5,7),true,(20079/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(20079/62500)⟩, ⟨areaIndex (0,4,9),true,(208339/500000)⟩, ⟨areaIndex (0,3,9),true,(38377/125000)⟩,
   ⟨areaIndex (0,2,9),true,(448493/1000000)⟩, ⟨areaIndex (0,1,9),true,(45311/125000)⟩, ⟨areaIndex (2,4,9),true,(694419/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703301/1000000)⟩, ⟨areaIndex (2,3,4),true,(70487/100000)⟩, ⟨areaIndex (5,7,9),true,(156761/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(41251/250000)⟩, ⟨areaIndex (4,8,9),true,(109487/500000)⟩, ⟨areaIndex (3,4,8),true,(243041/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[16, 135, 9],⟨areaIndex (0,5,9),true,(98317/250000)⟩⟩, .regular ⟨.polynomial 53,[19, 133, 122],⟨areaIndex (1,2,3),true,(313801/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[91, 118, 13],⟨areaIndex (2,3,8),false,(525127/1000000)⟩⟩, .regular ⟨.polynomial 55,[16, 115, 107],⟨areaIndex (2,5,7),true,(152667/500000)⟩⟩,
   .regular ⟨.polynomial 56,[116, 24, 107],⟨areaIndex (2,8,9),true,(145623/500000)⟩⟩, .regular ⟨.polynomial 57,[3, 123, 45, 12, 44],⟨areaIndex (1,2,4),true,(32989/125000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 2, 46, 127, 45],⟨areaIndex (1,2,7),true,(135597/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 20, 47, 52, 46],⟨areaIndex (1,2,8),true,(13453/100000)⟩⟩,
   .regular ⟨.polynomial 9,[129, 13, 127, 52, 97],⟨areaIndex (2,7,9),true,(105291/1000000)⟩⟩, .regular ⟨.polynomial 10,[127, 4, 125, 122, 95],⟨areaIndex (2,5,8),true,(29839/250000)⟩⟩,
   .regular ⟨.polynomial 60,[107, 48, 156, 120, 17],⟨areaIndex (0,4,5),false,(161541/500000)⟩⟩, .regular ⟨.polynomial 61,[5, 121, 140, 18, 104],⟨areaIndex (2,4,5),true,(22297/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(22297/200000)⟩, ⟨areaIndex (0,4,5),false,(161541/500000)⟩, ⟨areaIndex (2,5,8),true,(29839/250000)⟩,
   ⟨areaIndex (2,7,9),true,(105291/1000000)⟩, ⟨areaIndex (1,2,8),true,(13453/100000)⟩, ⟨areaIndex (1,2,7),true,(135597/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(32989/125000)⟩, ⟨areaIndex (2,8,9),true,(145623/500000)⟩, ⟨areaIndex (2,5,7),true,(152667/500000)⟩,
   ⟨areaIndex (2,3,8),false,(525127/1000000)⟩, ⟨areaIndex (1,2,3),true,(313801/1000000)⟩, ⟨areaIndex (0,5,9),true,(98317/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[162, 125, 11, 52, 102],⟨areaIndex (0,2,5),true,(184701/1000000)⟩⟩, .regular ⟨.polynomial 63,[0, 123, 153, 19, 51],⟨areaIndex (0,3,5),true,(134941/500000)⟩⟩,
   .regular ⟨.polynomial 64,[4, 22, 127, 118, 47],⟨areaIndex (5,8,9),true,(168029/1000000)⟩⟩, .regular ⟨.polynomial 65,[29, 118, 139, 119, 27],⟨areaIndex (1,7,8),true,(109053/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 32, 126, 81, 4, 158, 55],⟨areaIndex (0,4,8),true,(27471/200000)⟩⟩, .regular ⟨.polynomial 17,[24, 154, 61, 159, 138, 0, 36],⟨areaIndex (0,2,8),true,(214151/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 154, 62, 20, 139, 19, 116],⟨areaIndex (3,4,7),true,(274413/1000000)⟩⟩, .regular ⟨.polynomial 18,[25, 155, 15, 21, 140, 18, 117],⟨areaIndex (3,5,7),true,(141011/500000)⟩⟩,
   .regular ⟨.polynomial 67,[25, 170, 21, 60, 23, 149, 110],⟨areaIndex (0,2,4),true,(48189/200000)⟩⟩, .regular ⟨.polynomial 68,[76, 140, 124, 28, 31, 142, 18],⟨areaIndex (4,7,9),true,(4509/25000)⟩⟩,
   .regular ⟨.polynomial 69,[126, 141, 125, 28, 7, 143, 19],⟨areaIndex (5,7,9),true,(85391/500000)⟩⟩, .regular ⟨.polynomial 19,[148, 2, 159, 17, 27, 67, 109],⟨areaIndex (0,1,7),true,(185673/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(185673/1000000)⟩, ⟨areaIndex (5,7,9),true,(85391/500000)⟩, ⟨areaIndex (4,7,9),true,(4509/25000)⟩,
   ⟨areaIndex (0,2,4),true,(48189/200000)⟩, ⟨areaIndex (3,5,7),true,(141011/500000)⟩, ⟨areaIndex (3,4,7),true,(274413/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(214151/1000000)⟩, ⟨areaIndex (0,4,8),true,(27471/200000)⟩, ⟨areaIndex (1,7,8),true,(109053/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(168029/1000000)⟩, ⟨areaIndex (0,3,5),true,(134941/500000)⟩, ⟨areaIndex (0,2,5),true,(184701/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[24, 140, 128, 3, 161, 12, 58],⟨areaIndex (0,5,8),true,(34217/250000)⟩⟩, .regular ⟨.polynomial 22,[129, 30, 128, 13, 2, 141, 59],⟨areaIndex (5,8,9),true,(24803/125000)⟩⟩,
   .regular ⟨.polynomial 70,[136, 18, 155, 71, 159, 142, 119],⟨areaIndex (2,5,8),true,(121347/1000000)⟩⟩, .regular ⟨.polynomial 71,[174, 64, 13, 143, 14, 38, 66],⟨areaIndex (0,4,8),true,(74793/500000)⟩⟩,
   .regular ⟨.polynomial 72,[26, 65, 161, 144, 68, 39, 67],⟨areaIndex (1,4,8),true,(91399/500000)⟩⟩, .regular ⟨.polynomial 24,[145, 6, 24, 59, 34, 133, 62],⟨areaIndex (4,8,9),true,(109857/500000)⟩⟩,
   .regular ⟨.polynomial 26,[163, 133, 101, 14, 160, 134, 120],⟨areaIndex (3,7,8),true,(52567/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 134, 136, 143, 36, 135, 115],⟨areaIndex (4,7,8),true,(95141/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 168, 157],⟨areaIndex (0,1,9),true,(371673/1000000)⟩⟩, .regular ⟨.polynomial 29,[175, 170, 2],⟨areaIndex (0,3,7),true,(145567/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 169, 8],⟨areaIndex (0,5,9),true,(107073/250000)⟩⟩, .regular ⟨.polynomial 35,[28, 167, 156],⟨areaIndex (1,2,3),true,(321597/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(321597/1000000)⟩, ⟨areaIndex (0,5,9),true,(107073/250000)⟩, ⟨areaIndex (0,3,7),true,(145567/500000)⟩,
   ⟨areaIndex (0,1,9),true,(371673/1000000)⟩, ⟨areaIndex (4,7,8),true,(95141/1000000)⟩, ⟨areaIndex (3,7,8),true,(52567/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109857/500000)⟩, ⟨areaIndex (1,4,8),true,(91399/500000)⟩, ⟨areaIndex (0,4,8),true,(74793/500000)⟩,
   ⟨areaIndex (2,5,8),true,(121347/1000000)⟩, ⟨areaIndex (5,8,9),true,(24803/125000)⟩, ⟨areaIndex (0,5,8),true,(34217/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 73,[50, 160, 10],⟨areaIndex (1,5,9),true,(694843/1000000)⟩⟩, .regular ⟨.polynomial 74,[21, 162, 140],⟨areaIndex (1,8,9),true,(295053/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[159, 150, 7],⟨areaIndex (2,3,8),true,(145567/500000)⟩⟩, .regular ⟨.polynomial 38,[155, 151, 7],⟨areaIndex (2,4,7),true,(281141/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 152, 144],⟨areaIndex (2,5,7),true,(307347/1000000)⟩⟩, .regular ⟨.polynomial 40,[153, 32, 144],⟨areaIndex (2,8,9),true,(291291/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (1,2,5),true,(321597/1000000)⟩⟩, .regular ⟨.polynomial 75,[32],⟨areaIndex (0,1,5),false,(161541/500000)⟩⟩,
   .regular ⟨.polynomial 44,[51],⟨areaIndex (2,4,5),false,(29513/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[145, 170, 181, 21, 1, 139],⟨areaIndex (0,5,7),false,(136343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[145, 167, 12, 67, 25, 135],⟨areaIndex (2,4,7),false,(454233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[146, 168, 13, 68, 34, 86],⟨areaIndex (2,5,7),false,(30363/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(30363/62500)⟩, ⟨areaIndex (2,4,7),false,(454233/1000000)⟩, ⟨areaIndex (0,5,7),false,(136343/200000)⟩,
   ⟨areaIndex (2,4,5),false,(29513/100000)⟩, ⟨areaIndex (0,1,5),false,(161541/500000)⟩, ⟨areaIndex (1,2,5),true,(321597/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(291291/1000000)⟩, ⟨areaIndex (2,5,7),true,(307347/1000000)⟩, ⟨areaIndex (2,4,7),true,(281141/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(145567/500000)⟩, ⟨areaIndex (1,8,9),true,(295053/1000000)⟩, ⟨areaIndex (1,5,9),true,(694843/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[147, 169, 14, 69, 188, 36, 158],⟨areaIndex (4,5,7),true,(62/625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[148, 10, 191, 31, 189, 37, 159],⟨areaIndex (4,5,8),true,(4749/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[4, 154, 187, 25, 52, 121, 157],⟨areaIndex (3,8,9),true,(7713/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[142, 21, 13, 22, 201, 191, 16],⟨areaIndex (0,5,8),true,(40399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[143, 22, 14, 23, 142, 157],⟨areaIndex (5,8,9),false,(421247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[142, 34, 13, 174, 172, 58],⟨areaIndex (2,7,9),true,(105353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[143, 35, 14, 175, 143],⟨areaIndex (3,4,7),false,(487027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[94, 35, 14, 176, 202, 42],⟨areaIndex (0,2,7),true,(63527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[95, 36, 15, 177, 20, 13],⟨areaIndex (1,2,7),true,(141951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[143, 35, 3, 17, 209, 208, 24],⟨areaIndex (0,1,7),true,(192633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[144, 28, 16, 174, 15, 187, 21],⟨areaIndex (1,5,8),true,(23387/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 163, 171, 32, 66, 169, 40],⟨areaIndex (3,4,8),true,(127723/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(127723/500000)⟩, ⟨areaIndex (1,5,8),true,(23387/100000)⟩, ⟨areaIndex (0,1,7),true,(192633/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(141951/1000000)⟩, ⟨areaIndex (0,2,7),true,(63527/250000)⟩, ⟨areaIndex (3,4,7),false,(487027/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(105353/1000000)⟩, ⟨areaIndex (5,8,9),false,(421247/1000000)⟩, ⟨areaIndex (0,5,8),true,(40399/250000)⟩,
   ⟨areaIndex (3,8,9),true,(7713/62500)⟩, ⟨areaIndex (4,5,8),true,(4749/50000)⟩, ⟨areaIndex (4,5,7),true,(62/625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[12, 164, 172, 33, 65, 165, 38],⟨areaIndex (4,8,9),true,(3593/15625)⟩⟩, .regular ⟨.polynomial 45,[30, 29],⟨areaIndex (2,3,4),true,(5657/8000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 166],⟨areaIndex (2,3,5),true,(88123/125000)⟩⟩, .regular ⟨.polynomial 1,[31, 166],⟨areaIndex (2,4,9),true,(694991/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 200, 189],⟨areaIndex (0,1,9),true,(378633/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 201, 11],⟨areaIndex (0,2,9),true,(452461/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[208, 201, 15],⟨areaIndex (0,3,9),true,(9669/31250)⟩⟩, .regular ⟨.polynomial 50,[39, 202, 6],⟨areaIndex (0,4,9),true,(236269/500000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 205, 172],⟨areaIndex (0,5,7),true,(86899/250000)⟩⟩, .regular ⟨.polynomial 52,[17, 204, 43],⟨areaIndex (0,5,9),true,(22651/50000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 202, 191],⟨areaIndex (1,2,3),true,(327951/1000000)⟩⟩, .regular ⟨.polynomial 76,[12, 33, 45],⟨areaIndex (1,5,9),true,(727347/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(727347/1000000)⟩, ⟨areaIndex (1,2,3),true,(327951/1000000)⟩, ⟨areaIndex (0,5,9),true,(22651/50000)⟩,
   ⟨areaIndex (0,5,7),true,(86899/250000)⟩, ⟨areaIndex (0,4,9),true,(236269/500000)⟩, ⟨areaIndex (0,3,9),true,(9669/31250)⟩,
   ⟨areaIndex (0,2,9),true,(452461/1000000)⟩, ⟨areaIndex (0,1,9),true,(378633/1000000)⟩, ⟨areaIndex (2,4,9),true,(694991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(88123/125000)⟩, ⟨areaIndex (2,3,4),true,(5657/8000)⟩, ⟨areaIndex (4,8,9),true,(3593/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[161, 188, 12],⟨areaIndex (2,3,8),false,(256361/500000)⟩⟩, .regular ⟨.polynomial 56,[185, 19, 176],⟨areaIndex (2,8,9),true,(291353/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 62, 31, 12, 113],⟨areaIndex (1,2,4),true,(291037/1000000)⟩⟩, .regular ⟨.polynomial 58,[4, 34, 32, 196, 114],⟨areaIndex (1,2,7),true,(28821/200000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 49, 33, 37, 115],⟨areaIndex (1,2,8),true,(4597/31250)⟩⟩, .regular ⟨.polynomial 9,[198, 13, 196, 37, 166],⟨areaIndex (2,7,9),true,(21083/200000)⟩⟩,
   .regular ⟨.polynomial 60,[175, 33, 57, 188, 16],⟨areaIndex (0,4,5),false,(3841/12500)⟩⟩, .regular ⟨.polynomial 61,[4, 189, 208, 17, 172],⟨areaIndex (2,4,5),true,(114577/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[230, 193, 10, 37, 170],⟨areaIndex (0,2,5),true,(54097/250000)⟩⟩, .regular ⟨.polynomial 65,[22, 184, 43, 185, 28],⟨areaIndex (1,7,8),true,(116771/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[212, 187, 10, 191, 173],⟨areaIndex (3,5,9),true,(20949/200000)⟩⟩, .regular ⟨.polynomial 16,[21, 31, 193, 65, 3, 225, 122],⟨areaIndex (0,4,8),true,(159691/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(159691/1000000)⟩, ⟨areaIndex (3,5,9),true,(20949/200000)⟩, ⟨areaIndex (1,7,8),true,(116771/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54097/250000)⟩, ⟨areaIndex (2,4,5),true,(114577/1000000)⟩, ⟨areaIndex (0,4,5),false,(3841/12500)⟩,
   ⟨areaIndex (2,7,9),true,(21083/200000)⟩, ⟨areaIndex (1,2,8),true,(4597/31250)⟩, ⟨areaIndex (1,2,7),true,(28821/200000)⟩,
   ⟨areaIndex (1,2,4),true,(291037/1000000)⟩, ⟨areaIndex (2,8,9),true,(291353/1000000)⟩, ⟨areaIndex (2,3,8),false,(256361/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[22, 221, 44, 226, 205, 0, 29],⟨areaIndex (0,2,8),true,(219207/1000000)⟩⟩, .regular ⟨.polynomial 66,[23, 221, 45, 18, 206, 17, 183],⟨areaIndex (3,4,7),true,(283423/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 222, 45, 19, 207, 16, 184],⟨areaIndex (3,5,7),true,(73051/250000)⟩⟩, .regular ⟨.polynomial 78,[46, 222, 191, 21, 60, 223, 181],⟨areaIndex (2,7,8),true,(11731/125000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 238, 20, 45, 22, 217, 178],⟨areaIndex (0,2,4),true,(136271/500000)⟩⟩, .regular ⟨.polynomial 68,[57, 208, 192, 27, 28, 210, 16],⟨areaIndex (4,7,9),true,(46807/250000)⟩⟩,
   .regular ⟨.polynomial 69,[194, 209, 193, 27, 64, 211, 17],⟨areaIndex (5,7,9),true,(180733/1000000)⟩⟩, .regular ⟨.polynomial 19,[216, 2, 227, 16, 26, 51, 177],⟨areaIndex (0,1,7),true,(99211/500000)⟩⟩,
   .regular ⟨.polynomial 22,[196, 28, 195, 12, 1, 208, 45],⟨areaIndex (5,8,9),true,(101377/500000)⟩⟩, .regular ⟨.polynomial 79,[222, 19, 198, 16, 21, 209, 184],⟨areaIndex (2,5,8),true,(7859/62500)⟩⟩,
   .regular ⟨.polynomial 72,[23, 44, 227, 210, 51, 34, 133],⟨areaIndex (1,4,8),true,(49169/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 199, 211, 26, 10, 46, 47],⟨areaIndex (0,4,8),true,(40869/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(40869/250000)⟩, ⟨areaIndex (1,4,8),true,(49169/250000)⟩, ⟨areaIndex (2,5,8),true,(7859/62500)⟩,
   ⟨areaIndex (5,8,9),true,(101377/500000)⟩, ⟨areaIndex (0,1,7),true,(99211/500000)⟩, ⟨areaIndex (5,7,9),true,(180733/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(46807/250000)⟩, ⟨areaIndex (0,2,4),true,(136271/500000)⟩, ⟨areaIndex (2,7,8),true,(11731/125000)⟩,
   ⟨areaIndex (3,5,7),true,(73051/250000)⟩, ⟨areaIndex (3,4,7),true,(283423/1000000)⟩, ⟨areaIndex (0,2,8),true,(219207/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[229, 199, 13, 14, 226, 200, 186],⟨areaIndex (3,7,8),true,(6643/62500)⟩⟩, .regular ⟨.polynomial 27,[17, 200, 202, 9, 33, 201, 181],⟨areaIndex (4,7,8),true,(47809/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 234, 223],⟨areaIndex (0,1,9),true,(192211/500000)⟩⟩, .regular ⟨.polynomial 29,[241, 236, 2],⟨areaIndex (0,3,7),true,(4567/15625)⟩⟩,
   .regular ⟨.polynomial 35,[24, 232, 221],⟨areaIndex (1,2,3),true,(66021/200000)⟩⟩, .regular ⟨.polynomial 80,[192, 226, 11],⟨areaIndex (1,4,7),false,(76659/125000)⟩⟩,
   .regular ⟨.polynomial 81,[7, 193, 41],⟨areaIndex (1,8,9),false,(58359/125000)⟩⟩, .regular ⟨.polynomial 81,[8, 65, 42],⟨areaIndex (1,4,9),true,(721681/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[45, 66, 11],⟨areaIndex (1,5,9),true,(731677/1000000)⟩⟩, .regular ⟨.polynomial 74,[23, 230, 208],⟨areaIndex (1,8,9),true,(302771/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[227, 18, 9],⟨areaIndex (2,3,8),true,(18321/62500)⟩⟩, .regular ⟨.polynomial 38,[223, 19, 9],⟨areaIndex (2,4,7),true,(141233/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(141233/500000)⟩, ⟨areaIndex (2,3,8),true,(18321/62500)⟩, ⟨areaIndex (1,8,9),true,(302771/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(731677/1000000)⟩, ⟨areaIndex (1,4,9),true,(721681/1000000)⟩, ⟨areaIndex (1,8,9),false,(58359/125000)⟩,
   ⟨areaIndex (1,4,7),false,(76659/125000)⟩, ⟨areaIndex (1,2,3),true,(66021/200000)⟩, ⟨areaIndex (0,3,7),true,(4567/15625)⟩,
   ⟨areaIndex (0,1,9),true,(192211/500000)⟩, ⟨areaIndex (4,7,8),true,(47809/500000)⟩, ⟨areaIndex (3,7,8),true,(6643/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 39,[14, 20, 212],⟨areaIndex (2,5,7),true,(19537/62500)⟩⟩, .regular ⟨.polynomial 40,[21, 31, 212],⟨areaIndex (2,8,9),true,(292263/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(66021/200000)⟩⟩, .regular ⟨.polynomial 75,[32],⟨areaIndex (0,1,5),false,(3841/12500)⟩⟩,
   .regular ⟨.polynomial 44,[50],⟨areaIndex (2,4,5),false,(2343/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[213, 238, 249, 21, 1, 207],⟨areaIndex (0,5,7),false,(679589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[213, 235, 14, 58, 25, 203],⟨areaIndex (2,4,7),false,(224851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[214, 236, 15, 59, 34, 154],⟨areaIndex (2,5,7),false,(481207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[215, 237, 16, 60, 256, 36, 226],⟨areaIndex (4,5,7),true,(20053/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[216, 10, 259, 32, 257, 37, 227],⟨areaIndex (4,5,8),true,(95311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[4, 222, 255, 66, 51, 35, 225],⟨areaIndex (3,8,9),true,(62111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[17, 21, 37, 24, 269, 259, 50],⟨areaIndex (0,5,8),true,(21831/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21831/125000)⟩, ⟨areaIndex (3,8,9),true,(62111/500000)⟩, ⟨areaIndex (4,5,8),true,(95311/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(20053/200000)⟩, ⟨areaIndex (2,5,7),false,(481207/1000000)⟩, ⟨areaIndex (2,4,7),false,(224851/500000)⟩,
   ⟨areaIndex (0,5,7),false,(679589/1000000)⟩, ⟨areaIndex (2,4,5),false,(2343/8000)⟩, ⟨areaIndex (0,1,5),false,(3841/12500)⟩,
   ⟨areaIndex (1,2,5),true,(66021/200000)⟩, ⟨areaIndex (2,8,9),true,(292263/1000000)⟩, ⟨areaIndex (2,5,7),true,(19537/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[211, 59, 14, 25, 210, 225],⟨areaIndex (5,8,9),false,(396961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[18, 224, 246, 39, 17, 60],⟨areaIndex (4,7,9),true,(189563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[211, 36, 14, 243, 241, 58],⟨areaIndex (2,7,9),true,(52779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[212, 37, 15, 244, 212],⟨areaIndex (3,4,7),false,(242851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[163, 37, 15, 245, 271, 43],⟨areaIndex (0,2,7),true,(26137/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[164, 38, 16, 246, 24, 14],⟨areaIndex (1,2,7),true,(4613/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[212, 65, 16, 242, 15, 255, 21],⟨areaIndex (1,5,8),true,(243343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 231, 39, 33, 65, 237, 41],⟨areaIndex (3,4,8),true,(261447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[12, 232, 40, 34, 64, 233, 6],⟨areaIndex (4,8,9),true,(14661/62500)⟩⟩, .regular ⟨.polynomial 45,[32, 31],⟨areaIndex (2,3,4),true,(177189/250000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 234],⟨areaIndex (2,3,5),true,(353069/500000)⟩⟩, .regular ⟨.polynomial 1,[33, 234],⟨areaIndex (2,4,9),true,(173867/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(173867/250000)⟩, ⟨areaIndex (2,3,5),true,(353069/500000)⟩, ⟨areaIndex (2,3,4),true,(177189/250000)⟩,
   ⟨areaIndex (4,8,9),true,(14661/62500)⟩, ⟨areaIndex (3,4,8),true,(261447/1000000)⟩, ⟨areaIndex (1,5,8),true,(243343/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4613/31250)⟩, ⟨areaIndex (0,2,7),true,(26137/100000)⟩, ⟨areaIndex (3,4,7),false,(242851/500000)⟩,
   ⟨areaIndex (2,7,9),true,(52779/500000)⟩, ⟨areaIndex (4,7,9),true,(189563/1000000)⟩, ⟨areaIndex (5,8,9),false,(396961/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[7, 268, 9],⟨areaIndex (0,2,9),true,(57491/125000)⟩⟩, .regular ⟨.polynomial 49,[275, 268, 14],⟨areaIndex (0,3,9),true,(155111/500000)⟩⟩,
   .regular ⟨.polynomial 50,[38, 269, 5],⟨areaIndex (0,4,9),true,(122763/250000)⟩⟩, .regular ⟨.polynomial 51,[15, 272, 239],⟨areaIndex (0,5,7),true,(45081/125000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 271, 43],⟨areaIndex (0,5,9),true,(235201/500000)⟩⟩, .regular ⟨.polynomial 53,[11, 269, 258],⟨areaIndex (1,2,3),true,(20851/62500)⟩⟩,
   .regular ⟨.polynomial 82,[43, 32, 9],⟨areaIndex (1,4,9),true,(734023/1000000)⟩⟩, .regular ⟨.polynomial 82,[230, 44, 10],⟨areaIndex (1,8,9),false,(57781/125000)⟩⟩,
   .regular ⟨.polynomial 76,[13, 34, 47],⟨areaIndex (1,5,9),true,(187217/250000)⟩⟩, .regular ⟨.polynomial 56,[53, 18, 244],⟨areaIndex (2,8,9),true,(146203/500000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 62, 31, 12, 181],⟨areaIndex (1,2,4),true,(300097/1000000)⟩⟩, .regular ⟨.polynomial 58,[5, 34, 32, 264, 182],⟨areaIndex (1,2,7),true,(74413/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(74413/500000)⟩, ⟨areaIndex (1,2,4),true,(300097/1000000)⟩, ⟨areaIndex (2,8,9),true,(146203/500000)⟩,
   ⟨areaIndex (1,5,9),true,(187217/250000)⟩, ⟨areaIndex (1,8,9),false,(57781/125000)⟩, ⟨areaIndex (1,4,9),true,(734023/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(20851/62500)⟩, ⟨areaIndex (0,5,9),true,(235201/500000)⟩, ⟨areaIndex (0,5,7),true,(45081/125000)⟩,
   ⟨areaIndex (0,4,9),true,(122763/250000)⟩, ⟨areaIndex (0,3,9),true,(155111/500000)⟩, ⟨areaIndex (0,2,9),true,(57491/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 59,[6, 50, 33, 37, 183],⟨areaIndex (1,2,8),true,(152939/1000000)⟩⟩, .regular ⟨.polynomial 9,[266, 13, 264, 37, 234],⟨areaIndex (2,7,9),true,(105609/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[243, 33, 57, 256, 16],⟨areaIndex (0,4,5),false,(299843/1000000)⟩⟩, .regular ⟨.polynomial 61,[4, 257, 276, 17, 240],⟨areaIndex (2,4,5),true,(23143/200000)⟩⟩,
   .regular ⟨.polynomial 62,[298, 261, 11, 37, 238],⟨areaIndex (0,2,5),true,(226261/1000000)⟩⟩, .regular ⟨.polynomial 65,[22, 252, 43, 253, 28],⟨areaIndex (1,7,8),true,(127943/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 253, 8, 254, 29],⟨areaIndex (2,7,8),true,(24491/250000)⟩⟩, .regular ⟨.polynomial 77,[281, 256, 10, 260, 242],⟨areaIndex (3,5,9),true,(21397/200000)⟩⟩,
   .regular ⟨.polynomial 83,[13, 255, 277, 23, 12],⟨areaIndex (4,7,9),true,(194873/1000000)⟩⟩, .regular ⟨.polynomial 84,[12, 256, 278, 60, 13],⟨areaIndex (5,7,9),true,(191457/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 34, 264, 69, 6, 296, 193],⟨areaIndex (0,4,8),true,(2669/15625)⟩⟩, .regular ⟨.polynomial 17,[25, 292, 47, 297, 276, 0, 31],⟨areaIndex (0,2,8),true,(222501/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(222501/1000000)⟩, ⟨areaIndex (0,4,8),true,(2669/15625)⟩, ⟨areaIndex (5,7,9),true,(191457/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(194873/1000000)⟩, ⟨areaIndex (3,5,9),true,(21397/200000)⟩, ⟨areaIndex (2,7,8),true,(24491/250000)⟩,
   ⟨areaIndex (1,7,8),true,(127943/1000000)⟩, ⟨areaIndex (0,2,5),true,(226261/1000000)⟩, ⟨areaIndex (2,4,5),true,(23143/200000)⟩,
   ⟨areaIndex (0,4,5),false,(299843/1000000)⟩, ⟨areaIndex (2,7,9),true,(105609/1000000)⟩, ⟨areaIndex (1,2,8),true,(152939/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 66,[26, 292, 48, 22, 277, 21, 254],⟨areaIndex (3,4,7),true,(57409/200000)⟩⟩, .regular ⟨.polynomial 18,[26, 293, 48, 23, 278, 20, 255],⟨areaIndex (3,5,7),true,(297393/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[26, 308, 23, 47, 25, 287, 248],⟨areaIndex (0,2,4),true,(141917/500000)⟩⟩, .regular ⟨.polynomial 19,[284, 0, 295, 16, 60, 51, 245],⟨areaIndex (0,1,7),true,(3179/15625)⟩⟩,
   .regular ⟨.polynomial 22,[264, 28, 263, 12, 6, 276, 45],⟨areaIndex (5,8,9),true,(207349/1000000)⟩⟩, .regular ⟨.polynomial 79,[290, 19, 266, 16, 20, 277, 252],⟨areaIndex (2,5,8),true,(128717/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[24, 44, 295, 278, 51, 34, 201],⟨areaIndex (1,4,8),true,(201971/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 267, 279, 27, 7, 46, 47],⟨areaIndex (0,4,8),true,(34183/200000)⟩⟩,
   .regular ⟨.polynomial 26,[297, 267, 12, 14, 294, 268, 254],⟨areaIndex (3,7,8),true,(107787/1000000)⟩⟩, .regular ⟨.polynomial 85,[35, 269, 275, 14, 17, 0, 204],⟨areaIndex (4,7,8),true,(96469/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 302, 291],⟨areaIndex (0,1,9),true,(24341/62500)⟩⟩, .regular ⟨.polynomial 29,[309, 304, 2],⟨areaIndex (0,3,7),true,(293787/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(293787/1000000)⟩, ⟨areaIndex (0,1,9),true,(24341/62500)⟩, ⟨areaIndex (4,7,8),true,(96469/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(107787/1000000)⟩, ⟨areaIndex (0,4,8),true,(34183/200000)⟩, ⟨areaIndex (1,4,8),true,(201971/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(128717/1000000)⟩, ⟨areaIndex (5,8,9),true,(207349/1000000)⟩, ⟨areaIndex (0,1,7),true,(3179/15625)⟩,
   ⟨areaIndex (0,2,4),true,(141917/500000)⟩, ⟨areaIndex (3,5,7),true,(297393/1000000)⟩, ⟨areaIndex (3,4,7),true,(57409/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[24, 300, 289],⟨areaIndex (1,2,3),true,(167413/500000)⟩⟩, .regular ⟨.polynomial 80,[260, 294, 16],⟨areaIndex (1,4,7),false,(605627/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[7, 261, 41],⟨areaIndex (1,8,9),false,(456953/1000000)⟩⟩, .regular ⟨.polynomial 81,[8, 65, 42],⟨areaIndex (1,4,9),true,(369659/500000)⟩⟩,
   .regular ⟨.polynomial 73,[45, 66, 11],⟨areaIndex (1,5,9),true,(753463/1000000)⟩⟩, .regular ⟨.polynomial 74,[23, 298, 276],⟨areaIndex (1,8,9),true,(313943/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[295, 23, 9],⟨areaIndex (2,3,8),true,(298751/1000000)⟩⟩, .regular ⟨.polynomial 38,[291, 24, 9],⟨areaIndex (2,4,7),true,(287433/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 25, 280],⟨areaIndex (2,5,7),true,(319681/1000000)⟩⟩, .regular ⟨.polynomial 40,[26, 31, 280],⟨areaIndex (2,8,9),true,(296573/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(167413/500000)⟩⟩, .regular ⟨.polynomial 75,[32],⟨areaIndex (0,1,5),false,(299843/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,5),false,(299843/1000000)⟩, ⟨areaIndex (1,2,5),true,(167413/500000)⟩, ⟨areaIndex (2,8,9),true,(296573/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(319681/1000000)⟩, ⟨areaIndex (2,4,7),true,(287433/1000000)⟩, ⟨areaIndex (2,3,8),true,(298751/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(313943/1000000)⟩, ⟨areaIndex (1,5,9),true,(753463/1000000)⟩, ⟨areaIndex (1,4,9),true,(369659/500000)⟩,
   ⟨areaIndex (1,8,9),false,(456953/1000000)⟩, ⟨areaIndex (1,4,7),false,(605627/1000000)⟩, ⟨areaIndex (1,2,3),true,(167413/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[50],⟨areaIndex (2,4,5),false,(72811/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[281, 306, 317, 21, 1, 275],⟨areaIndex (0,5,7),false,(169647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[281, 303, 14, 57, 23, 271],⟨areaIndex (2,4,7),false,(89401/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[282, 304, 15, 58, 34, 222],⟨areaIndex (2,5,7),false,(478583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[283, 9, 326, 28, 324, 36, 294],⟨areaIndex (4,5,8),true,(95433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[3, 289, 322, 65, 51, 33, 292],⟨areaIndex (3,8,9),true,(62343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[16, 20, 36, 23, 336, 326, 50],⟨areaIndex (0,5,8),true,(91129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[278, 58, 13, 24, 277, 292],⟨areaIndex (5,8,9),false,(377893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,5, false⟩,[278, 27, 14, 61, 8, 282],⟨areaIndex (0,5,8),false,(234333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, false⟩,[18, 292, 314, 39, 9, 0, 283],⟨areaIndex (0,5,7),false,(168543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[19, 293, 315, 40, 18, 61],⟨areaIndex (4,7,9),true,(3097/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[280, 34, 15, 312, 310, 59],⟨areaIndex (2,7,9),true,(53073/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(53073/500000)⟩, ⟨areaIndex (4,7,9),true,(3097/15625)⟩, ⟨areaIndex (0,5,7),false,(168543/250000)⟩,
   ⟨areaIndex (0,5,8),false,(234333/500000)⟩, ⟨areaIndex (5,8,9),false,(377893/1000000)⟩, ⟨areaIndex (0,5,8),true,(91129/500000)⟩,
   ⟨areaIndex (3,8,9),true,(62343/500000)⟩, ⟨areaIndex (4,5,8),true,(95433/1000000)⟩, ⟨areaIndex (2,5,7),false,(478583/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(89401/200000)⟩, ⟨areaIndex (0,5,7),false,(169647/250000)⟩, ⟨areaIndex (2,4,5),false,(72811/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[231, 34, 15, 313, 339, 43],⟨areaIndex (0,2,7),true,(133903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[232, 35, 16, 314, 24, 14],⟨areaIndex (1,2,7),true,(19043/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[233, 36, 17, 315, 233],⟨areaIndex (3,5,7),false,(494319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[281, 66, 17, 311, 16, 324, 22],⟨areaIndex (1,5,8),true,(62137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 300, 45, 34, 66, 306, 39],⟨areaIndex (3,4,8),true,(52969/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[13, 301, 46, 35, 65, 302, 6],⟨areaIndex (4,8,9),true,(238369/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[335, 47],⟨areaIndex (0,2,3),true,(348907/500000)⟩⟩, .regular ⟨.polynomial 45,[34, 33],⟨areaIndex (2,3,4),true,(355553/500000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 303],⟨areaIndex (2,4,9),true,(696319/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 337, 9],⟨areaIndex (0,2,9),true,(58369/125000)⟩⟩,
   .regular ⟨.polynomial 49,[344, 337, 16],⟨areaIndex (0,3,9),true,(155343/500000)⟩⟩, .regular ⟨.polynomial 50,[39, 338, 5],⟨areaIndex (0,4,9),true,(125571/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(125571/250000)⟩, ⟨areaIndex (0,3,9),true,(155343/500000)⟩, ⟨areaIndex (0,2,9),true,(58369/125000)⟩,
   ⟨areaIndex (2,4,9),true,(696319/1000000)⟩, ⟨areaIndex (2,3,4),true,(355553/500000)⟩, ⟨areaIndex (0,2,3),true,(348907/500000)⟩,
   ⟨areaIndex (4,8,9),true,(238369/1000000)⟩, ⟨areaIndex (3,4,8),true,(52969/200000)⟩, ⟨areaIndex (1,5,8),true,(62137/250000)⟩,
   ⟨areaIndex (3,5,7),false,(494319/1000000)⟩, ⟨areaIndex (1,2,7),true,(19043/125000)⟩, ⟨areaIndex (0,2,7),true,(133903/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[17, 341, 308],⟨areaIndex (0,5,7),true,(184129/500000)⟩⟩, .regular ⟨.polynomial 52,[18, 340, 44],⟨areaIndex (0,5,9),true,(482607/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 338, 327],⟨areaIndex (1,2,3),true,(42293/125000)⟩⟩, .regular ⟨.polynomial 82,[44, 33, 9],⟨areaIndex (1,4,9),true,(754283/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[299, 45, 10],⟨areaIndex (1,8,9),false,(11329/25000)⟩⟩, .regular ⟨.polynomial 76,[13, 35, 48],⟨areaIndex (1,5,9),true,(9623/12500)⟩⟩,
   .regular ⟨.polynomial 86,[331, 33, 52],⟨areaIndex (2,3,5),true,(355037/500000)⟩⟩, .regular ⟨.polynomial 56,[60, 19, 314],⟨areaIndex (2,8,9),true,(29711/100000)⟩⟩,
   .regular ⟨.polynomial 87,[13, 35, 63, 333, 251],⟨areaIndex (0,2,7),true,(269151/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 65, 34, 13, 252],⟨areaIndex (1,2,4),true,(76419/250000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 37, 35, 335, 253],⟨areaIndex (1,2,7),true,(9599/62500)⟩⟩, .regular ⟨.polynomial 59,[8, 53, 36, 40, 254],⟨areaIndex (1,2,8),true,(79151/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(79151/500000)⟩, ⟨areaIndex (1,2,7),true,(9599/62500)⟩, ⟨areaIndex (1,2,4),true,(76419/250000)⟩,
   ⟨areaIndex (0,2,7),true,(269151/1000000)⟩, ⟨areaIndex (2,8,9),true,(29711/100000)⟩, ⟨areaIndex (2,3,5),true,(355037/500000)⟩,
   ⟨areaIndex (1,5,9),true,(9623/12500)⟩, ⟨areaIndex (1,8,9),false,(11329/25000)⟩, ⟨areaIndex (1,4,9),true,(754283/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(42293/125000)⟩, ⟨areaIndex (0,5,9),true,(482607/1000000)⟩, ⟨areaIndex (0,5,7),true,(184129/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 9,[337, 15, 335, 40, 305],⟨areaIndex (2,7,9),true,(53119/500000)⟩⟩, .regular ⟨.polynomial 60,[314, 36, 58, 327, 17],⟨areaIndex (0,4,5),false,(36939/125000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 328, 347, 18, 311],⟨areaIndex (2,4,5),true,(3643/31250)⟩⟩, .regular ⟨.polynomial 62,[369, 332, 13, 40, 309],⟨areaIndex (0,2,5),true,(232753/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 323, 46, 324, 32],⟨areaIndex (1,7,8),true,(138429/1000000)⟩⟩, .regular ⟨.polynomial 14,[59, 324, 9, 325, 33],⟨areaIndex (2,7,8),true,(26199/250000)⟩⟩,
   .regular ⟨.polynomial 77,[352, 327, 12, 331, 313],⟨areaIndex (3,5,9),true,(6823/62500)⟩⟩, .regular ⟨.polynomial 83,[15, 326, 348, 25, 14],⟨areaIndex (4,7,9),true,(203717/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[14, 327, 349, 63, 15],⟨areaIndex (5,7,9),true,(6267/31250)⟩⟩, .regular ⟨.polynomial 16,[25, 38, 335, 69, 6, 367, 264],⟨areaIndex (0,4,8),true,(177661/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[15, 363, 49, 368, 347, 39, 31],⟨areaIndex (0,2,8),true,(9121/40000)⟩⟩, .regular ⟨.polynomial 66,[27, 363, 51, 24, 348, 23, 325],⟨areaIndex (3,4,7),true,(291277/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(291277/1000000)⟩, ⟨areaIndex (0,2,8),true,(9121/40000)⟩, ⟨areaIndex (0,4,8),true,(177661/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(6267/31250)⟩, ⟨areaIndex (4,7,9),true,(203717/1000000)⟩, ⟨areaIndex (3,5,9),true,(6823/62500)⟩,
   ⟨areaIndex (2,7,8),true,(26199/250000)⟩, ⟨areaIndex (1,7,8),true,(138429/1000000)⟩, ⟨areaIndex (0,2,5),true,(232753/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(3643/31250)⟩, ⟨areaIndex (0,4,5),false,(36939/125000)⟩, ⟨areaIndex (2,7,9),true,(53119/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 18,[17, 364, 51, 25, 349, 22, 326],⟨areaIndex (3,5,7),true,(302939/1000000)⟩⟩, .regular ⟨.polynomial 67,[28, 379, 25, 50, 27, 358, 319],⟨areaIndex (0,2,4),true,(290943/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[355, 0, 366, 16, 63, 54, 316],⟨areaIndex (0,1,7),true,(104561/500000)⟩⟩, .regular ⟨.polynomial 22,[335, 30, 334, 12, 6, 347, 48],⟨areaIndex (5,8,9),true,(210847/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[361, 20, 337, 16, 22, 348, 323],⟨areaIndex (2,5,8),true,(132019/1000000)⟩⟩, .regular ⟨.polynomial 72,[26, 48, 366, 349, 54, 36, 272],⟨areaIndex (1,4,8),true,(205129/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[367, 337, 11, 13, 364, 338, 324],⟨areaIndex (3,7,8),true,(109253/1000000)⟩⟩, .regular ⟨.polynomial 85,[35, 339, 345, 13, 16, 0, 274],⟨areaIndex (4,7,8),true,(97701/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 372, 361],⟨areaIndex (0,1,9),true,(197561/500000)⟩⟩, .regular ⟨.polynomial 29,[379, 374, 2],⟨areaIndex (0,3,7),true,(295253/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 370, 359],⟨areaIndex (1,2,3),true,(5306/15625)⟩⟩, .regular ⟨.polynomial 89,[25, 330, 38],⟨areaIndex (1,2,9),true,(21699/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(21699/200000)⟩, ⟨areaIndex (1,2,3),true,(5306/15625)⟩, ⟨areaIndex (0,3,7),true,(295253/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(197561/500000)⟩, ⟨areaIndex (4,7,8),true,(97701/1000000)⟩, ⟨areaIndex (3,7,8),true,(109253/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(205129/1000000)⟩, ⟨areaIndex (2,5,8),true,(132019/1000000)⟩, ⟨areaIndex (5,8,9),true,(210847/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(104561/500000)⟩, ⟨areaIndex (0,2,4),true,(290943/1000000)⟩, ⟨areaIndex (3,5,7),true,(302939/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 80,[331, 365, 16],⟨areaIndex (1,4,7),false,(596783/1000000)⟩⟩, .regular ⟨.polynomial 81,[7, 332, 43],⟨areaIndex (1,8,9),false,(225001/500000)⟩⟩,
   .regular ⟨.polynomial 81,[8, 68, 44],⟨areaIndex (1,4,9),true,(757441/1000000)⟩⟩, .regular ⟨.polynomial 90,[47, 22, 347],⟨areaIndex (1,5,7),true,(479977/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[0, 369, 19],⟨areaIndex (1,5,9),true,(773521/1000000)⟩⟩, .regular ⟨.polynomial 74,[24, 370, 348],⟨areaIndex (1,8,9),true,(324429/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[367, 24, 11],⟨areaIndex (2,3,8),true,(307049/1000000)⟩⟩, .regular ⟨.polynomial 38,[363, 25, 11],⟨areaIndex (2,4,7),true,(295497/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 26, 352],⟨areaIndex (2,5,7),true,(65963/200000)⟩⟩, .regular ⟨.polynomial 40,[27, 32, 352],⟨areaIndex (2,8,9),true,(152017/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11],⟨areaIndex (1,2,5),true,(5306/15625)⟩⟩, .regular ⟨.polynomial 75,[33],⟨areaIndex (0,1,5),false,(36939/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,5),false,(36939/125000)⟩, ⟨areaIndex (1,2,5),true,(5306/15625)⟩, ⟨areaIndex (2,8,9),true,(152017/500000)⟩,
   ⟨areaIndex (2,5,7),true,(65963/200000)⟩, ⟨areaIndex (2,4,7),true,(295497/1000000)⟩, ⟨areaIndex (2,3,8),true,(307049/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(324429/1000000)⟩, ⟨areaIndex (1,5,9),true,(773521/1000000)⟩, ⟨areaIndex (1,5,7),true,(479977/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(757441/1000000)⟩, ⟨areaIndex (1,8,9),false,(225001/500000)⟩, ⟨areaIndex (1,4,7),false,(596783/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[351, 373, 14, 39, 22, 341],⟨areaIndex (2,4,7),false,(444789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[352, 374, 15, 40, 33, 292],⟨areaIndex (2,5,7),false,(95271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[353, 7, 396, 27, 394, 35, 364],⟨areaIndex (4,5,8),true,(47763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[65, 359, 392, 68, 52, 32, 362],⟨areaIndex (3,8,9),true,(125259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[15, 20, 35, 22, 406, 396, 51],⟨areaIndex (0,5,8),true,(46903/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[348, 59, 11, 23, 348],⟨areaIndex (4,8,9),false,(181971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[349, 60, 12, 24, 348, 363],⟨areaIndex (5,8,9),false,(72393/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,0,5, false⟩,[349, 27, 13, 63, 7, 353],⟨areaIndex (0,5,8),false,(228119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[350, 28, 14, 64, 350],⟨areaIndex (1,5,8),false,(218137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, false⟩,[19, 364, 386, 40, 9, 1, 355],⟨areaIndex (0,5,7),false,(333817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,5, false⟩,[20, 365, 387, 41, 1, 352],⟨areaIndex (1,5,7),false,(660141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[21, 366, 388, 42, 20, 65],⟨areaIndex (4,7,9),true,(205799/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(205799/1000000)⟩, ⟨areaIndex (1,5,7),false,(660141/1000000)⟩, ⟨areaIndex (0,5,7),false,(333817/500000)⟩,
   ⟨areaIndex (1,5,8),false,(218137/500000)⟩, ⟨areaIndex (0,5,8),false,(228119/500000)⟩, ⟨areaIndex (5,8,9),false,(72393/200000)⟩,
   ⟨areaIndex (4,8,9),false,(181971/500000)⟩, ⟨areaIndex (0,5,8),true,(46903/250000)⟩, ⟨areaIndex (3,8,9),true,(125259/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47763/500000)⟩, ⟨areaIndex (2,5,7),false,(95271/200000)⟩, ⟨areaIndex (2,4,7),false,(444789/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[353, 36, 16, 385, 383, 63],⟨areaIndex (2,7,9),true,(107109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[304, 36, 16, 386, 66, 45],⟨areaIndex (0,2,7),true,(277613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[305, 37, 17, 387, 27, 15],⟨areaIndex (1,2,7),true,(158303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[306, 38, 18, 388, 306],⟨areaIndex (3,5,7),false,(96837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[354, 70, 18, 384, 17, 397, 23],⟨areaIndex (1,5,8),true,(3959/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 373, 47, 36, 69, 379, 41],⟨areaIndex (3,4,8),true,(2149/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[16, 374, 48, 37, 69, 375, 6],⟨areaIndex (4,8,9),true,(242049/1000000)⟩⟩, .regular ⟨.polynomial 0,[408, 49],⟨areaIndex (0,2,3),true,(352323/500000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 36],⟨areaIndex (2,3,4),true,(178451/250000)⟩⟩, .regular ⟨.polynomial 1,[37, 376],⟨areaIndex (2,4,9),true,(697551/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 410, 9],⟨areaIndex (0,2,9),true,(238861/500000)⟩⟩, .regular ⟨.polynomial 49,[417, 410, 19],⟨areaIndex (0,3,9),true,(311259/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(311259/1000000)⟩, ⟨areaIndex (0,2,9),true,(238861/500000)⟩, ⟨areaIndex (2,4,9),true,(697551/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(178451/250000)⟩, ⟨areaIndex (0,2,3),true,(352323/500000)⟩, ⟨areaIndex (4,8,9),true,(242049/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(2149/8000)⟩, ⟨areaIndex (1,5,8),true,(3959/15625)⟩, ⟨areaIndex (3,5,7),false,(96837/200000)⟩,
   ⟨areaIndex (1,2,7),true,(158303/1000000)⟩, ⟨areaIndex (0,2,7),true,(277613/1000000)⟩, ⟨areaIndex (2,7,9),true,(107109/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[50, 411, 5],⟨areaIndex (0,4,9),true,(51271/100000)⟩⟩, .regular ⟨.polynomial 51,[20, 414, 381],⟨areaIndex (0,5,7),true,(93403/250000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 413, 46],⟨areaIndex (0,5,9),true,(491459/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 411, 400],⟨areaIndex (1,2,3),true,(344303/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[46, 34, 9],⟨areaIndex (1,4,9),true,(771607/1000000)⟩⟩, .regular ⟨.polynomial 82,[372, 35, 10],⟨areaIndex (1,4,8),false,(163511/500000)⟩⟩,
   .regular ⟨.polynomial 82,[373, 48, 11],⟨areaIndex (1,8,9),false,(223161/500000)⟩⟩, .regular ⟨.polynomial 76,[14, 37, 51],⟨areaIndex (1,5,9),true,(197163/250000)⟩⟩,
   .regular ⟨.polynomial 86,[405, 35, 55],⟨areaIndex (2,3,5),true,(362877/500000)⟩⟩, .regular ⟨.polynomial 56,[63, 20, 388],⟨areaIndex (2,8,9),true,(60981/200000)⟩⟩,
   .regular ⟨.polynomial 92,[436, 5, 49, 415, 376],⟨areaIndex (0,1,4),true,(117173/1000000)⟩⟩, .regular ⟨.polynomial 87,[15, 38, 67, 408, 326],⟨areaIndex (0,2,7),true,(280097/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(280097/1000000)⟩, ⟨areaIndex (0,1,4),true,(117173/1000000)⟩, ⟨areaIndex (2,8,9),true,(60981/200000)⟩,
   ⟨areaIndex (2,3,5),true,(362877/500000)⟩, ⟨areaIndex (1,5,9),true,(197163/250000)⟩, ⟨areaIndex (1,8,9),false,(223161/500000)⟩,
   ⟨areaIndex (1,4,8),false,(163511/500000)⟩, ⟨areaIndex (1,4,9),true,(771607/1000000)⟩, ⟨areaIndex (1,2,3),true,(344303/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(491459/1000000)⟩, ⟨areaIndex (0,5,7),true,(93403/250000)⟩, ⟨areaIndex (0,4,9),true,(51271/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[8, 69, 37, 15, 327],⟨areaIndex (1,2,4),true,(311503/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 40, 38, 410, 328],⟨areaIndex (1,2,7),true,(160019/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[411, 16, 409, 42, 379],⟨areaIndex (2,7,9),true,(53621/500000)⟩⟩, .regular ⟨.polynomial 93,[2, 36, 420, 407, 9],⟨areaIndex (2,4,5),true,(121279/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[442, 43, 14, 41, 29],⟨areaIndex (0,2,5),true,(119327/500000)⟩⟩, .regular ⟨.polynomial 65,[24, 396, 47, 397, 34],⟨areaIndex (1,7,8),true,(29691/200000)⟩⟩,
   .regular ⟨.polynomial 95,[410, 62, 8, 39, 36],⟨areaIndex (2,5,8),true,(133909/1000000)⟩⟩, .regular ⟨.polynomial 14,[0, 398, 9, 399, 36],⟨areaIndex (2,7,8),true,(14093/125000)⟩⟩,
   .regular ⟨.polynomial 77,[426, 401, 12, 405, 387],⟨areaIndex (3,5,9),true,(55563/500000)⟩⟩, .regular ⟨.polynomial 83,[16, 400, 422, 26, 14],⟨areaIndex (4,7,9),true,(42243/200000)⟩⟩,
   .regular ⟨.polynomial 84,[14, 401, 423, 66, 15],⟨areaIndex (5,7,9),true,(41653/200000)⟩⟩, .regular ⟨.polynomial 16,[26, 42, 409, 72, 7, 441, 338],⟨areaIndex (0,4,8),true,(36693/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(36693/200000)⟩, ⟨areaIndex (5,7,9),true,(41653/200000)⟩, ⟨areaIndex (4,7,9),true,(42243/200000)⟩,
   ⟨areaIndex (3,5,9),true,(55563/500000)⟩, ⟨areaIndex (2,7,8),true,(14093/125000)⟩, ⟨areaIndex (2,5,8),true,(133909/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(29691/200000)⟩, ⟨areaIndex (0,2,5),true,(119327/500000)⟩, ⟨areaIndex (2,4,5),true,(121279/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(53621/500000)⟩, ⟨areaIndex (1,2,7),true,(160019/1000000)⟩, ⟨areaIndex (1,2,4),true,(311503/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 88,[15, 437, 51, 442, 421, 43, 32],⟨areaIndex (0,2,8),true,(3731/15625)⟩⟩, .regular ⟨.polynomial 66,[28, 437, 53, 25, 422, 24, 399],⟨areaIndex (3,4,7),true,(29689/100000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 438, 53, 26, 423, 23, 400],⟨areaIndex (3,5,7),true,(62207/200000)⟩⟩, .regular ⟨.polynomial 67,[29, 453, 26, 52, 28, 432, 393],⟨areaIndex (0,2,4),true,(59669/200000)⟩⟩,
   .regular ⟨.polynomial 96,[12, 58, 49, 64, 420, 20, 395],⟨areaIndex (2,5,8),true,(68861/500000)⟩⟩, .regular ⟨.polynomial 19,[430, 1, 441, 16, 68, 57, 391],⟨areaIndex (0,1,7),true,(6771/31250)⟩⟩,
   .regular ⟨.polynomial 22,[410, 32, 409, 14, 7, 422, 53],⟨areaIndex (5,8,9),true,(214753/1000000)⟩⟩, .regular ⟨.polynomial 72,[27, 52, 440, 423, 56, 37, 346],⟨areaIndex (1,4,8),true,(52149/250000)⟩⟩,
   .regular ⟨.polynomial 26,[441, 411, 11, 14, 438, 412, 398],⟨areaIndex (3,7,8),true,(110679/1000000)⟩⟩, .regular ⟨.polynomial 85,[36, 413, 419, 13, 17, 0, 348],⟨areaIndex (4,7,8),true,(1991/20000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 446, 435],⟨areaIndex (0,1,9),true,(25167/62500)⟩⟩, .regular ⟨.polynomial 29,[453, 448, 2],⟨areaIndex (0,3,7),true,(296679/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(296679/1000000)⟩, ⟨areaIndex (0,1,9),true,(25167/62500)⟩, ⟨areaIndex (4,7,8),true,(1991/20000)⟩,
   ⟨areaIndex (3,7,8),true,(110679/1000000)⟩, ⟨areaIndex (1,4,8),true,(52149/250000)⟩, ⟨areaIndex (5,8,9),true,(214753/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(6771/31250)⟩, ⟨areaIndex (2,5,8),true,(68861/500000)⟩, ⟨areaIndex (0,2,4),true,(59669/200000)⟩,
   ⟨areaIndex (3,5,7),true,(62207/200000)⟩, ⟨areaIndex (3,4,7),true,(29689/100000)⟩, ⟨areaIndex (0,2,8),true,(3731/15625)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 35,[22, 444, 433],⟨areaIndex (1,2,3),true,(346019/1000000)⟩⟩, .regular ⟨.polynomial 89,[24, 404, 39],⟨areaIndex (1,2,9),true,(57777/500000)⟩⟩,
   .regular ⟨.polynomial 97,[6, 20, 4],⟨areaIndex (1,4,7),true,(456601/1000000)⟩⟩, .regular ⟨.polynomial 80,[406, 440, 17],⟨areaIndex (1,4,7),false,(117857/200000)⟩⟩,
   .regular ⟨.polynomial 81,[8, 407, 45],⟨areaIndex (1,8,9),false,(88571/200000)⟩⟩, .regular ⟨.polynomial 81,[9, 71, 46],⟨areaIndex (1,4,9),true,(387537/500000)⟩⟩,
   .regular ⟨.polynomial 90,[49, 24, 422],⟨areaIndex (1,5,7),true,(494831/1000000)⟩⟩, .regular ⟨.polynomial 90,[56, 25, 423],⟨areaIndex (1,5,8),false,(209343/500000)⟩⟩,
   .regular ⟨.polynomial 91,[1, 445, 21],⟨areaIndex (1,5,9),true,(12439/15625)⟩⟩, .regular ⟨.polynomial 74,[27, 446, 424],⟨areaIndex (1,8,9),true,(66891/200000)⟩⟩,
   .regular ⟨.polynomial 37,[443, 26, 13],⟨areaIndex (2,3,8),true,(316423/1000000)⟩⟩, .regular ⟨.polynomial 38,[439, 27, 13],⟨areaIndex (2,4,7),true,(152647/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(152647/500000)⟩, ⟨areaIndex (2,3,8),true,(316423/1000000)⟩, ⟨areaIndex (1,8,9),true,(66891/200000)⟩,
   ⟨areaIndex (1,5,9),true,(12439/15625)⟩, ⟨areaIndex (1,5,8),false,(209343/500000)⟩, ⟨areaIndex (1,5,7),true,(494831/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(387537/500000)⟩, ⟨areaIndex (1,8,9),false,(88571/200000)⟩, ⟨areaIndex (1,4,7),false,(117857/200000)⟩,
   ⟨areaIndex (1,4,7),true,(456601/1000000)⟩, ⟨areaIndex (1,2,9),true,(57777/500000)⟩, ⟨areaIndex (1,2,3),true,(346019/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 39,[19, 28, 428],⟨areaIndex (2,5,7),true,(171733/500000)⟩⟩, .regular ⟨.polynomial 40,[29, 34, 428],⟨areaIndex (2,8,9),true,(156493/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13],⟨areaIndex (1,2,5),true,(346019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[426, 448, 15, 39, 34, 366],⟨areaIndex (2,5,7),false,(474233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[427, 449, 16, 40, 468, 36, 438],⟨areaIndex (4,5,7),true,(20533/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[428, 6, 471, 28, 428],⟨areaIndex (0,2,8),false,(458557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[429, 7, 472, 29, 470, 38, 440],⟨areaIndex (4,5,8),true,(96029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[69, 435, 468, 74, 55, 34, 438],⟨areaIndex (3,8,9),true,(125927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[16, 22, 38, 24, 482, 472, 54],⟨areaIndex (0,5,8),true,(192331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[424, 35, 458, 18, 46, 22],⟨areaIndex (0,1,7),true,(217971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[425, 63, 12, 26, 45, 420],⟨areaIndex (2,4,8),false,(9983/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[426, 64, 13, 27, 426],⟨areaIndex (4,8,9),false,(350449/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(350449/1000000)⟩, ⟨areaIndex (2,4,8),false,(9983/50000)⟩, ⟨areaIndex (0,1,7),true,(217971/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(192331/1000000)⟩, ⟨areaIndex (3,8,9),true,(125927/1000000)⟩, ⟨areaIndex (4,5,8),true,(96029/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(458557/1000000)⟩, ⟨areaIndex (4,5,7),true,(20533/200000)⟩, ⟨areaIndex (2,5,7),false,(474233/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(346019/1000000)⟩, ⟨areaIndex (2,8,9),true,(156493/500000)⟩, ⟨areaIndex (2,5,7),true,(171733/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[427, 65, 14, 28, 426, 441],⟨areaIndex (5,8,9),false,(277/800)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,5, false⟩,[20, 440, 462, 43, 17, 427],⟨areaIndex (1,5,7),false,(651421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,4, false⟩,[21, 441, 463, 44, 49, 3, 424],⟨areaIndex (2,4,7),false,(220437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[22, 442, 464, 45, 21, 68],⟨areaIndex (4,7,9),true,(53399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[429, 38, 16, 461, 459, 66],⟨areaIndex (2,7,9),true,(1083/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[380, 38, 16, 462, 28, 14],⟨areaIndex (1,2,7),true,(166511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[381, 39, 17, 463, 381],⟨areaIndex (3,5,7),false,(235267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[429, 72, 17, 459, 16, 472, 22],⟨areaIndex (1,5,8),true,(51803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 448, 48, 39, 71, 454, 42],⟨areaIndex (3,4,8),true,(54791/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[17, 449, 49, 40, 71, 450, 5],⟨areaIndex (4,8,9),true,(123289/500000)⟩⟩,
   .regular ⟨.polynomial 0,[483, 50],⟨areaIndex (0,2,3),true,(356297/500000)⟩⟩, .regular ⟨.polynomial 45,[38, 37],⟨areaIndex (2,3,4),true,(717079/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(717079/1000000)⟩, ⟨areaIndex (0,2,3),true,(356297/500000)⟩, ⟨areaIndex (4,8,9),true,(123289/500000)⟩,
   ⟨areaIndex (3,4,8),true,(54791/200000)⟩, ⟨areaIndex (1,5,8),true,(51803/200000)⟩, ⟨areaIndex (3,5,7),false,(235267/500000)⟩,
   ⟨areaIndex (1,2,7),true,(166511/1000000)⟩, ⟨areaIndex (2,7,9),true,(1083/10000)⟩, ⟨areaIndex (4,7,9),true,(53399/250000)⟩,
   ⟨areaIndex (2,4,7),false,(220437/500000)⟩, ⟨areaIndex (1,5,7),false,(651421/1000000)⟩, ⟨areaIndex (5,8,9),false,(277/800)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 1,[38, 451],⟨areaIndex (2,4,9),true,(3497/5000)⟩⟩, .regular ⟨.polynomial 47,[15, 485, 474],⟨areaIndex (0,1,9),true,(403971/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[492, 485, 18],⟨areaIndex (0,3,9),true,(311927/1000000)⟩⟩, .regular ⟨.polynomial 50,[51, 486, 5],⟨areaIndex (0,4,9),true,(523043/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 489, 456],⟨areaIndex (0,5,7),true,(378331/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 488, 46],⟨areaIndex (0,5,9),true,(125021/250000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 486, 475],⟨areaIndex (1,2,3),true,(352511/1000000)⟩⟩, .regular ⟨.polynomial 82,[47, 33, 9],⟨areaIndex (1,4,9),true,(789629/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[447, 34, 10],⟨areaIndex (1,4,8),false,(312467/1000000)⟩⟩, .regular ⟨.polynomial 82,[448, 49, 11],⟨areaIndex (1,8,9),false,(219163/500000)⟩⟩,
   .regular ⟨.polynomial 98,[14, 64, 462],⟨areaIndex (1,5,7),true,(50047/100000)⟩⟩, .regular ⟨.polynomial 76,[15, 37, 52],⟨areaIndex (1,5,9),true,(808223/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(808223/1000000)⟩, ⟨areaIndex (1,5,7),true,(50047/100000)⟩, ⟨areaIndex (1,8,9),false,(219163/500000)⟩,
   ⟨areaIndex (1,4,8),false,(312467/1000000)⟩, ⟨areaIndex (1,4,9),true,(789629/1000000)⟩, ⟨areaIndex (1,2,3),true,(352511/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(125021/250000)⟩, ⟨areaIndex (0,5,7),true,(378331/1000000)⟩, ⟨areaIndex (0,4,9),true,(523043/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(311927/1000000)⟩, ⟨areaIndex (0,1,9),true,(403971/1000000)⟩, ⟨areaIndex (2,4,9),true,(3497/5000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 99,[2, 485, 463],⟨areaIndex (1,7,8),false,(126163/500000)⟩⟩, .regular ⟨.polynomial 86,[482, 36, 58],⟨areaIndex (2,3,5),true,(747501/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[66, 21, 465],⟨areaIndex (2,8,9),true,(78511/250000)⟩⟩, .regular ⟨.polynomial 92,[513, 7, 13, 492, 453],⟨areaIndex (0,1,4),true,(29967/250000)⟩⟩,
   .regular ⟨.polynomial 87,[17, 39, 71, 485, 403],⟨areaIndex (0,2,7),true,(147159/500000)⟩⟩, .regular ⟨.polynomial 57,[10, 73, 38, 17, 404],⟨areaIndex (1,2,4),true,(3207/10000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 41, 39, 487, 405],⟨areaIndex (1,2,7),true,(168969/1000000)⟩⟩, .regular ⟨.polynomial 93,[1, 36, 496, 483, 10],⟨areaIndex (2,4,5),true,(8141/62500)⟩⟩,
   .regular ⟨.polynomial 100,[497, 477, 12, 478, 461],⟨areaIndex (4,5,9),true,(93273/1000000)⟩⟩, .regular ⟨.polynomial 94,[519, 44, 16, 42, 31],⟨areaIndex (0,2,5),true,(49999/200000)⟩⟩,
   .regular ⟨.polynomial 101,[11, 473, 495, 474, 9],⟨areaIndex (5,7,9),true,(43747/200000)⟩⟩, .regular ⟨.polynomial 102,[492, 0, 46, 478, 28],⟨areaIndex (2,7,9),true,(111117/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(111117/1000000)⟩, ⟨areaIndex (5,7,9),true,(43747/200000)⟩, ⟨areaIndex (0,2,5),true,(49999/200000)⟩,
   ⟨areaIndex (4,5,9),true,(93273/1000000)⟩, ⟨areaIndex (2,4,5),true,(8141/62500)⟩, ⟨areaIndex (1,2,7),true,(168969/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(3207/10000)⟩, ⟨areaIndex (0,2,7),true,(147159/500000)⟩, ⟨areaIndex (0,1,4),true,(29967/250000)⟩,
   ⟨areaIndex (2,8,9),true,(78511/250000)⟩, ⟨areaIndex (2,3,5),true,(747501/1000000)⟩, ⟨areaIndex (1,7,8),false,(126163/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 12,[514, 9, 507, 49, 42],⟨areaIndex (3,8,9),true,(25573/200000)⟩⟩, .regular ⟨.polynomial 65,[29, 476, 51, 477, 36],⟨areaIndex (1,7,8),true,(159401/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 477, 52, 478, 13],⟨areaIndex (5,8,9),true,(43747/200000)⟩⟩, .regular ⟨.polynomial 95,[491, 0, 12, 44, 39],⟨areaIndex (2,5,8),true,(144099/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 479, 13, 480, 39],⟨areaIndex (2,7,8),true,(123053/1000000)⟩⟩, .regular ⟨.polynomial 77,[507, 8, 17, 486, 468],⟨areaIndex (3,5,9),true,(3539/31250)⟩⟩,
   .regular ⟨.polynomial 83,[22, 481, 503, 32, 20],⟨areaIndex (4,7,9),true,(54963/250000)⟩⟩, .regular ⟨.polynomial 16,[31, 46, 489, 78, 11, 521, 418],⟨areaIndex (0,4,8),true,(189897/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[18, 517, 55, 522, 501, 47, 37],⟨areaIndex (0,2,8),true,(6341/25000)⟩⟩, .regular ⟨.polynomial 66,[33, 517, 57, 30, 502, 29, 479],⟨areaIndex (3,4,7),true,(303401/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 518, 57, 31, 503, 28, 480],⟨areaIndex (3,5,7),true,(160779/500000)⟩⟩, .regular ⟨.polynomial 96,[15, 61, 52, 69, 499, 23, 474],⟨areaIndex (2,5,8),true,(1453/10000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1453/10000)⟩, ⟨areaIndex (3,5,7),true,(160779/500000)⟩, ⟨areaIndex (3,4,7),true,(303401/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(6341/25000)⟩, ⟨areaIndex (0,4,8),true,(189897/1000000)⟩, ⟨areaIndex (4,7,9),true,(54963/250000)⟩,
   ⟨areaIndex (3,5,9),true,(3539/31250)⟩, ⟨areaIndex (2,7,8),true,(123053/1000000)⟩, ⟨areaIndex (2,5,8),true,(144099/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(43747/200000)⟩, ⟨areaIndex (1,7,8),true,(159401/1000000)⟩, ⟨areaIndex (3,8,9),true,(25573/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 22,[488, 35, 487, 16, 13, 500, 45],⟨areaIndex (5,8,9),true,(6911/31250)⟩⟩, .regular ⟨.polynomial 72,[30, 54, 518, 501, 58, 40, 424],⟨areaIndex (1,4,8),true,(42719/200000)⟩⟩,
   .regular ⟨.polynomial 24,[502, 15, 23, 57, 37, 490, 58],⟨areaIndex (4,8,9),true,(124019/500000)⟩⟩, .regular ⟨.polynomial 103,[512, 54, 523, 43, 37, 491, 50],⟨areaIndex (0,1,7),true,(229731/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[521, 491, 10, 14, 518, 492, 478],⟨areaIndex (3,7,8),true,(112279/1000000)⟩⟩, .regular ⟨.polynomial 85,[41, 493, 499, 12, 21, 0, 428],⟨areaIndex (4,7,8),true,(25567/250000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 526, 515],⟨areaIndex (0,1,9),true,(415731/1000000)⟩⟩, .regular ⟨.polynomial 29,[533, 528, 2],⟨areaIndex (0,3,7),true,(298279/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[534, 527, 19],⟨areaIndex (0,3,9),true,(62773/200000)⟩⟩, .regular ⟨.polynomial 35,[26, 525, 514],⟨areaIndex (1,2,3),true,(354969/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[8, 20, 4],⟨areaIndex (1,4,7),true,(7426/15625)⟩⟩, .regular ⟨.polynomial 80,[486, 520, 16],⟨areaIndex (1,4,7),false,(72581/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(72581/125000)⟩, ⟨areaIndex (1,4,7),true,(7426/15625)⟩, ⟨areaIndex (1,2,3),true,(354969/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(62773/200000)⟩, ⟨areaIndex (0,3,7),true,(298279/1000000)⟩, ⟨areaIndex (0,1,9),true,(415731/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25567/250000)⟩, ⟨areaIndex (3,7,8),true,(112279/1000000)⟩, ⟨areaIndex (0,1,7),true,(229731/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(124019/500000)⟩, ⟨areaIndex (1,4,8),true,(42719/200000)⟩, ⟨areaIndex (5,8,9),true,(6911/31250)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 81,[10, 487, 9],⟨areaIndex (1,8,9),false,(431867/1000000)⟩⟩, .regular ⟨.polynomial 81,[11, 75, 10],⟨areaIndex (1,4,9),true,(99511/125000)⟩⟩,
   .regular ⟨.polynomial 90,[54, 24, 502],⟨areaIndex (1,5,7),true,(63927/125000)⟩⟩, .regular ⟨.polynomial 90,[61, 25, 503],⟨areaIndex (1,5,8),false,(19951/50000)⟩⟩,
   .regular ⟨.polynomial 91,[1, 525, 29],⟨areaIndex (1,5,9),true,(823151/1000000)⟩⟩, .regular ⟨.polynomial 74,[27, 526, 504],⟨areaIndex (1,8,9),true,(345401/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[523, 25, 13],⟨areaIndex (2,3,8),true,(82083/250000)⟩⟩, .regular ⟨.polynomial 38,[519, 26, 13],⟨areaIndex (2,4,7),true,(318321/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 27, 508],⟨areaIndex (2,5,7),true,(361353/1000000)⟩⟩, .regular ⟨.polynomial 40,[28, 33, 508],⟨areaIndex (2,8,9),true,(32717/100000)⟩⟩,
   .regular ⟨.polynomial 42,[12],⟨areaIndex (1,2,5),true,(354969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[506, 528, 15, 42, 37, 446],⟨areaIndex (2,5,7),false,(235673/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(235673/500000)⟩, ⟨areaIndex (1,2,5),true,(354969/1000000)⟩, ⟨areaIndex (2,8,9),true,(32717/100000)⟩,
   ⟨areaIndex (2,5,7),true,(361353/1000000)⟩, ⟨areaIndex (2,4,7),true,(318321/1000000)⟩, ⟨areaIndex (2,3,8),true,(82083/250000)⟩,
   ⟨areaIndex (1,8,9),true,(345401/1000000)⟩, ⟨areaIndex (1,5,9),true,(823151/1000000)⟩, ⟨areaIndex (1,5,8),false,(19951/50000)⟩,
   ⟨areaIndex (1,5,7),true,(63927/125000)⟩, ⟨areaIndex (1,4,9),true,(99511/125000)⟩, ⟨areaIndex (1,8,9),false,(431867/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[507, 529, 16, 43, 548, 40, 518],⟨areaIndex (4,5,7),true,(52901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[508, 6, 551, 28, 508],⟨areaIndex (0,2,8),false,(55831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[509, 7, 552, 29, 17, 529],⟨areaIndex (3,8,9),true,(12869/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[510, 8, 553, 30, 551, 43, 521],⟨areaIndex (4,5,8),true,(96991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[16, 22, 38, 26, 562, 552, 59],⟨areaIndex (0,5,8),true,(4949/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[504, 34, 538, 18, 49, 22],⟨areaIndex (0,1,7),true,(233609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[505, 27, 12, 28, 505],⟨areaIndex (4,8,9),false,(41813/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[506, 28, 13, 29, 505, 46],⟨areaIndex (5,8,9),false,(327667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,5, false⟩,[19, 519, 541, 42, 16, 506],⟨areaIndex (1,5,7),false,(639041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[20, 520, 542, 43, 19, 30],⟨areaIndex (4,7,9),true,(112423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[457, 35, 13, 539, 24, 11],⟨areaIndex (1,2,7),true,(88909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[458, 36, 14, 540, 458],⟨areaIndex (3,5,7),false,(452647/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(452647/1000000)⟩, ⟨areaIndex (1,2,7),true,(88909/500000)⟩, ⟨areaIndex (4,7,9),true,(112423/500000)⟩,
   ⟨areaIndex (1,5,7),false,(639041/1000000)⟩, ⟨areaIndex (5,8,9),false,(327667/1000000)⟩, ⟨areaIndex (4,8,9),false,(41813/125000)⟩,
   ⟨areaIndex (0,1,7),true,(233609/1000000)⟩, ⟨areaIndex (0,5,8),true,(4949/25000)⟩, ⟨areaIndex (4,5,8),true,(96991/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(12869/100000)⟩, ⟨areaIndex (0,2,8),false,(55831/125000)⟩, ⟨areaIndex (4,5,7),true,(52901/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[506, 33, 14, 536, 13, 549, 19],⟨areaIndex (1,5,8),true,(133361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 525, 44, 37, 73, 531, 39],⟨areaIndex (3,4,8),true,(140497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[14, 526, 45, 38, 73, 53, 4],⟨areaIndex (4,8,9),true,(10137/40000)⟩⟩, .regular ⟨.polynomial 45,[34, 33],⟨areaIndex (2,3,4),true,(721397/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 527],⟨areaIndex (2,4,9),true,(351059/500000)⟩⟩, .regular ⟨.polynomial 47,[11, 561, 550],⟨areaIndex (0,1,9),true,(419609/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[568, 561, 15],⟨areaIndex (0,3,9),true,(31469/100000)⟩⟩, .regular ⟨.polynomial 50,[47, 562, 4],⟨areaIndex (0,4,9),true,(268161/500000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 565, 532],⟨areaIndex (0,5,7),true,(9599/25000)⟩⟩, .regular ⟨.polynomial 52,[16, 564, 44],⟨areaIndex (0,5,9),true,(32007/62500)⟩⟩,
   .regular ⟨.polynomial 53,[11, 562, 551],⟨areaIndex (1,2,3),true,(181909/500000)⟩⟩, .regular ⟨.polynomial 82,[45, 29, 8],⟨areaIndex (1,4,9),true,(812421/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(812421/1000000)⟩, ⟨areaIndex (1,2,3),true,(181909/500000)⟩, ⟨areaIndex (0,5,9),true,(32007/62500)⟩,
   ⟨areaIndex (0,5,7),true,(9599/25000)⟩, ⟨areaIndex (0,4,9),true,(268161/500000)⟩, ⟨areaIndex (0,3,9),true,(31469/100000)⟩,
   ⟨areaIndex (0,1,9),true,(419609/1000000)⟩, ⟨areaIndex (2,4,9),true,(351059/500000)⟩, ⟨areaIndex (2,3,4),true,(721397/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(10137/40000)⟩, ⟨areaIndex (3,4,8),true,(140497/500000)⟩, ⟨areaIndex (1,5,8),true,(133361/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 82,[523, 30, 9],⟨areaIndex (1,4,8),false,(147337/500000)⟩⟩, .regular ⟨.polynomial 82,[524, 47, 10],⟨areaIndex (1,8,9),false,(5331/12500)⟩⟩,
   .regular ⟨.polynomial 98,[13, 60, 538],⟨areaIndex (1,5,7),true,(519123/1000000)⟩⟩, .regular ⟨.polynomial 99,[1, 560, 538],⟨areaIndex (1,7,8),false,(1503/6250)⟩⟩,
   .regular ⟨.polynomial 86,[557, 31, 53],⟨areaIndex (2,3,5),true,(775911/1000000)⟩⟩, .regular ⟨.polynomial 92,[587, 5, 11, 566, 527],⟨areaIndex (0,1,4),true,(30941/250000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 70, 31, 14, 477],⟨areaIndex (1,2,4),true,(167289/500000)⟩⟩, .regular ⟨.polynomial 58,[8, 34, 32, 560, 478],⟨areaIndex (1,2,7),true,(181343/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[1, 28, 569, 556, 7],⟨areaIndex (2,4,5),true,(17967/125000)⟩⟩, .regular ⟨.polynomial 100,[570, 550, 9, 551, 534],⟨areaIndex (4,5,9),true,(19129/200000)⟩⟩,
   .regular ⟨.polynomial 94,[592, 37, 13, 35, 25],⟨areaIndex (0,2,5),true,(132933/500000)⟩⟩, .regular ⟨.polynomial 104,[51, 38, 14, 564, 23],⟨areaIndex (0,2,7),true,(317007/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(317007/1000000)⟩, ⟨areaIndex (0,2,5),true,(132933/500000)⟩, ⟨areaIndex (4,5,9),true,(19129/200000)⟩,
   ⟨areaIndex (2,4,5),true,(17967/125000)⟩, ⟨areaIndex (1,2,7),true,(181343/1000000)⟩, ⟨areaIndex (1,2,4),true,(167289/500000)⟩,
   ⟨areaIndex (0,1,4),true,(30941/250000)⟩, ⟨areaIndex (2,3,5),true,(775911/1000000)⟩, ⟨areaIndex (1,7,8),false,(1503/6250)⟩,
   ⟨areaIndex (1,5,7),true,(519123/1000000)⟩, ⟨areaIndex (1,8,9),false,(5331/12500)⟩, ⟨areaIndex (1,4,8),false,(147337/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 101,[9, 547, 569, 548, 8],⟨areaIndex (5,7,9),true,(59181/250000)⟩⟩, .regular ⟨.polynomial 102,[566, 0, 40, 552, 25],⟨areaIndex (2,7,9),true,(122879/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[588, 40, 581, 43, 36],⟨areaIndex (3,8,9),true,(136487/1000000)⟩⟩, .regular ⟨.polynomial 65,[26, 550, 45, 551, 31],⟨areaIndex (1,7,8),true,(34747/200000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 551, 46, 552, 12],⟨areaIndex (5,8,9),true,(59181/250000)⟩⟩, .regular ⟨.polynomial 95,[565, 0, 43, 37, 34],⟨areaIndex (2,5,8),true,(160679/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 553, 44, 554, 34],⟨areaIndex (2,7,8),true,(138463/1000000)⟩⟩, .regular ⟨.polynomial 105,[29, 554, 4, 61, 36],⟨areaIndex (3,7,8),true,(119851/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[20, 555, 577, 29, 18],⟨areaIndex (4,7,9),true,(116211/500000)⟩⟩, .regular ⟨.polynomial 88,[16, 590, 48, 595, 574, 40, 33],⟨areaIndex (0,2,8),true,(68583/250000)⟩⟩,
   .regular ⟨.polynomial 66,[30, 590, 50, 27, 575, 26, 552],⟨areaIndex (3,4,7),true,(156441/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 591, 50, 28, 576, 25, 553],⟨areaIndex (3,5,7),true,(67291/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(67291/200000)⟩, ⟨areaIndex (3,4,7),true,(156441/500000)⟩, ⟨areaIndex (0,2,8),true,(68583/250000)⟩,
   ⟨areaIndex (4,7,9),true,(116211/500000)⟩, ⟨areaIndex (3,7,8),true,(119851/1000000)⟩, ⟨areaIndex (2,7,8),true,(138463/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(160679/1000000)⟩, ⟨areaIndex (5,8,9),true,(59181/250000)⟩, ⟨areaIndex (1,7,8),true,(34747/200000)⟩,
   ⟨areaIndex (3,8,9),true,(136487/1000000)⟩, ⟨areaIndex (2,7,9),true,(122879/1000000)⟩, ⟨areaIndex (5,7,9),true,(59181/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 72,[25, 44, 589, 572, 49, 34, 495],⟨areaIndex (1,4,8),true,(55159/250000)⟩⟩, .regular ⟨.polynomial 24,[573, 12, 51, 48, 32, 561, 49],⟨areaIndex (4,8,9),true,(258679/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[583, 45, 594, 37, 32, 562, 42],⟨areaIndex (0,1,7),true,(250983/1000000)⟩⟩, .regular ⟨.polynomial 85,[35, 563, 569, 8, 18, 7, 498],⟨areaIndex (4,7,8),true,(107159/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 596, 585],⟨areaIndex (0,1,9),true,(436983/1000000)⟩⟩, .regular ⟨.polynomial 29,[603, 598, 9],⟨areaIndex (0,3,7),true,(305851/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 594, 583],⟨areaIndex (1,2,3),true,(367343/1000000)⟩⟩, .regular ⟨.polynomial 97,[6, 15, 3],⟨areaIndex (1,4,7),true,(50153/100000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 589, 11],⟨areaIndex (1,4,9),true,(103369/125000)⟩⟩, .regular ⟨.polynomial 80,[1, 556, 590],⟨areaIndex (4,7,9),false,(29897/100000)⟩⟩,
   .regular ⟨.polynomial 81,[9, 557, 8],⟨areaIndex (1,8,9),false,(82837/200000)⟩⟩, .regular ⟨.polynomial 90,[46, 19, 571],⟨areaIndex (1,5,7),true,(533457/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(533457/1000000)⟩, ⟨areaIndex (1,8,9),false,(82837/200000)⟩, ⟨areaIndex (4,7,9),false,(29897/100000)⟩,
   ⟨areaIndex (1,4,9),true,(103369/125000)⟩, ⟨areaIndex (1,4,7),true,(50153/100000)⟩, ⟨areaIndex (1,2,3),true,(367343/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(305851/1000000)⟩, ⟨areaIndex (0,1,9),true,(436983/1000000)⟩, ⟨areaIndex (4,7,8),true,(107159/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(250983/1000000)⟩, ⟨areaIndex (4,8,9),true,(258679/1000000)⟩, ⟨areaIndex (1,4,8),true,(55159/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 91,[0, 593, 23],⟨areaIndex (1,5,9),true,(863181/1000000)⟩⟩, .regular ⟨.polynomial 74,[21, 594, 572],⟨areaIndex (1,8,9),true,(71947/200000)⟩⟩,
   .regular ⟨.polynomial 106,[591, 66, 15],⟨areaIndex (2,3,4),true,(724203/1000000)⟩⟩, .regular ⟨.polynomial 37,[592, 20, 19],⟨areaIndex (2,3,8),true,(175657/500000)⟩⟩,
   .regular ⟨.polynomial 38,[588, 21, 12],⟨areaIndex (2,4,7),true,(169311/500000)⟩⟩, .regular ⟨.polynomial 39,[23, 22, 577],⟨areaIndex (2,5,7),true,(196071/500000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 28, 577],⟨areaIndex (2,8,9),true,(177171/500000)⟩⟩, .regular ⟨.polynomial 107,[20, 582, 9],⟨areaIndex (3,4,9),true,(3341/31250)⟩⟩,
   .regular ⟨.polynomial 42,[13],⟨areaIndex (1,2,5),true,(367343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[576, 598, 15, 33, 34, 516],⟨areaIndex (2,5,7),false,(461733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[577, 6, 620, 24, 618, 37, 588],⟨areaIndex (4,5,8),true,(24609/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[570, 26, 604, 15, 41, 18],⟨areaIndex (0,1,7),true,(64541/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64541/250000)⟩, ⟨areaIndex (4,5,8),true,(24609/250000)⟩, ⟨areaIndex (2,5,7),false,(461733/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(367343/1000000)⟩, ⟨areaIndex (3,4,9),true,(3341/31250)⟩, ⟨areaIndex (2,8,9),true,(177171/500000)⟩,
   ⟨areaIndex (2,5,7),true,(196071/500000)⟩, ⟨areaIndex (2,4,7),true,(169311/500000)⟩, ⟨areaIndex (2,3,8),true,(175657/500000)⟩,
   ⟨areaIndex (2,3,4),true,(724203/1000000)⟩, ⟨areaIndex (1,8,9),true,(71947/200000)⟩, ⟨areaIndex (1,5,9),true,(863181/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[571, 27, 605, 16, 570, 38],⟨areaIndex (5,7,9),false,(315131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[572, 23, 11, 24, 572],⟨areaIndex (1,4,8),false,(137543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[573, 24, 12, 25, 573],⟨areaIndex (4,8,9),false,(313129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[574, 25, 13, 26, 573, 41],⟨areaIndex (5,8,9),false,(150987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[67, 588, 36, 63, 7, 6],⟨areaIndex (2,5,8),false,(215547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[68, 589, 37, 64, 20, 43, 32],⟨areaIndex (4,8,9),true,(6479/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,4, false⟩,[19, 589, 611, 38, 4, 577],⟨areaIndex (1,4,7),false,(554019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[20, 590, 612, 39, 10, 2, 571],⟨areaIndex (2,5,7),false,(9/20)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,8, true⟩,[21, 591, 613, 40, 31, 5],⟨areaIndex (4,7,8),false,(12297/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[22, 592, 614, 41, 24, 3],⟨areaIndex (4,7,9),true,(7621/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[529, 34, 16, 611, 27, 13],⟨areaIndex (1,2,7),true,(98243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[530, 35, 17, 612, 530],⟨areaIndex (3,5,7),false,(210929/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(210929/500000)⟩, ⟨areaIndex (1,2,7),true,(98243/500000)⟩, ⟨areaIndex (4,7,9),true,(7621/31250)⟩,
   ⟨areaIndex (4,7,8),false,(12297/100000)⟩, ⟨areaIndex (2,5,7),false,(9/20)⟩, ⟨areaIndex (1,4,7),false,(554019/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(6479/25000)⟩, ⟨areaIndex (2,5,8),false,(215547/1000000)⟩, ⟨areaIndex (5,8,9),false,(150987/500000)⟩,
   ⟨areaIndex (4,8,9),false,(313129/1000000)⟩, ⟨areaIndex (1,4,8),false,(137543/500000)⟩, ⟨areaIndex (5,7,9),false,(315131/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[578, 6, 17, 608, 15, 621, 23],⟨areaIndex (1,5,8),true,(278829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 597, 42, 43, 22, 603, 38],⟨areaIndex (3,4,8),true,(7549/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[6, 598, 43, 44, 69, 52, 4],⟨areaIndex (4,8,9),true,(273909/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 631, 620],⟨areaIndex (0,1,9),true,(111041/250000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 628, 617],⟨areaIndex (1,2,3),true,(191243/500000)⟩⟩, .regular ⟨.polynomial 82,[40, 27, 2],⟨areaIndex (1,4,9),true,(21357/25000)⟩⟩,
   .regular ⟨.polynomial 82,[589, 41, 3],⟨areaIndex (1,8,9),false,(79791/200000)⟩⟩, .regular ⟨.polynomial 98,[6, 51, 603],⟨areaIndex (1,5,7),true,(136391/250000)⟩⟩,
   .regular ⟨.polynomial 99,[1, 625, 603],⟨areaIndex (1,7,8),false,(42591/200000)⟩⟩, .regular ⟨.polynomial 54,[29, 617, 7],⟨areaIndex (2,3,4),true,(373137/500000)⟩⟩,
   .regular ⟨.polynomial 92,[652, 4, 6, 631, 592],⟨areaIndex (0,1,4),true,(130463/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 62, 26, 1, 542],⟨areaIndex (1,2,4),true,(362861/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(362861/1000000)⟩, ⟨areaIndex (0,1,4),true,(130463/1000000)⟩, ⟨areaIndex (2,3,4),true,(373137/500000)⟩,
   ⟨areaIndex (1,7,8),false,(42591/200000)⟩, ⟨areaIndex (1,5,7),true,(136391/250000)⟩, ⟨areaIndex (1,8,9),false,(79791/200000)⟩,
   ⟨areaIndex (1,4,9),true,(21357/25000)⟩, ⟨areaIndex (1,2,3),true,(191243/500000)⟩, ⟨areaIndex (0,1,9),true,(111041/250000)⟩,
   ⟨areaIndex (4,8,9),true,(273909/1000000)⟩, ⟨areaIndex (3,4,8),true,(7549/25000)⟩, ⟨areaIndex (1,5,8),true,(278829/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 59,[7, 54, 27, 32, 543],⟨areaIndex (1,2,8),true,(52511/250000)⟩⟩, .regular ⟨.polynomial 108,[2, 63, 645, 7, 600],⟨areaIndex (1,4,5),true,(1079/10000)⟩⟩,
   .regular ⟨.polynomial 109,[2, 11, 8, 622, 592],⟨areaIndex (1,4,8),true,(111687/500000)⟩⟩, .regular ⟨.polynomial 100,[1, 31, 9, 617, 600],⟨areaIndex (4,5,9),true,(25457/250000)⟩⟩,
   .regular ⟨.polynomial 110,[640, 34, 8, 629, 16],⟨areaIndex (1,2,7),true,(646/3125)⟩⟩, .regular ⟨.polynomial 111,[0, 49, 61, 36, 22],⟨areaIndex (2,7,8),true,(36543/250000)⟩⟩,
   .regular ⟨.polynomial 112,[1, 613, 635, 0, 9],⟨areaIndex (2,7,9),true,(2408/15625)⟩⟩, .regular ⟨.polynomial 113,[47, 614, 636, 51, 45],⟨areaIndex (1,7,8),true,(189343/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[38, 615, 1, 616, 31],⟨areaIndex (2,7,8),true,(161207/1000000)⟩⟩, .regular ⟨.polynomial 115,[8, 616, 43, 0, 12],⟨areaIndex (2,8,9),true,(22753/62500)⟩⟩,
   .regular ⟨.polynomial 116,[7, 618, 2, 35, 25],⟨areaIndex (1,5,8),true,(641/2000)⟩⟩, .regular ⟨.polynomial 65,[0, 618, 45, 619, 14],⟨areaIndex (5,8,9),true,(148533/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(148533/500000)⟩, ⟨areaIndex (1,5,8),true,(641/2000)⟩, ⟨areaIndex (2,8,9),true,(22753/62500)⟩,
   ⟨areaIndex (2,7,8),true,(161207/1000000)⟩, ⟨areaIndex (1,7,8),true,(189343/1000000)⟩, ⟨areaIndex (2,7,9),true,(2408/15625)⟩,
   ⟨areaIndex (2,7,8),true,(36543/250000)⟩, ⟨areaIndex (1,2,7),true,(646/3125)⟩, ⟨areaIndex (4,5,9),true,(25457/250000)⟩,
   ⟨areaIndex (1,4,8),true,(111687/500000)⟩, ⟨areaIndex (1,4,5),true,(1079/10000)⟩, ⟨areaIndex (1,2,8),true,(52511/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 65,[15, 32, 1, 619, 620],⟨areaIndex (1,8,9),false,(92743/250000)⟩⟩, .regular ⟨.polynomial 95,[633, 1, 3, 38, 32],⟨areaIndex (4,8,9),true,(11777/40000)⟩⟩,
   .regular ⟨.polynomial 117,[39, 621, 0, 622, 29],⟨areaIndex (5,8,9),true,(297113/1000000)⟩⟩, .regular ⟨.polynomial 117,[30, 35, 40, 622, 623],⟨areaIndex (4,8,9),false,(75213/250000)⟩⟩,
   .regular ⟨.polynomial 118,[22, 1, 50, 12, 0],⟨areaIndex (1,5,9),true,(48271/50000)⟩⟩, .regular ⟨.polynomial 84,[0, 624, 646, 2, 40],⟨areaIndex (1,8,9),true,(23287/62500)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(23287/62500)⟩, ⟨areaIndex (1,5,9),true,(48271/50000)⟩, ⟨areaIndex (4,8,9),false,(75213/250000)⟩,
   ⟨areaIndex (5,8,9),true,(297113/1000000)⟩, ⟨areaIndex (4,8,9),true,(11777/40000)⟩, ⟨areaIndex (1,8,9),false,(92743/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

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
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (1,8,9)) (low := (23287/62500))
    (high := (92743/250000)) hb51
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmmmStage0
