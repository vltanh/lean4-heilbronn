module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmmStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (0,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(87867289251/100000000000)⟩, ⟨areaIndex (2,3,9),false,(158502894711/500000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(388619623/400000000)⟩, ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,3,9),false,(1037834203/2000000000)⟩,
   ⟨areaIndex (1,3,4),false,(1787/2000)⟩, ⟨areaIndex (0,5,9),false,(873189/1000000)⟩, ⟨areaIndex (0,3,9),false,(580769/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(873189/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(830120078313/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(86797969569/100000000000)⟩, ⟨areaIndex (0,1,9),false,(17282485647/25000000000)⟩, ⟨areaIndex (0,1,5),false,(175695231879/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(76137920507/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13997/20000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(13997/20000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(30152764691/200000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(213/2000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (580769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (873189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (13997/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 1 2 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 1 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,5,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,3,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,5,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 3 5 7 8 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 8 0 2 3 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 45],⟨areaIndex (2,7,8),false,(26813/100000)⟩⟩, .regular ⟨.polynomial 1,[13, 53, 31],⟨areaIndex (0,2,8),false,(24799/50000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 33, 28],⟨areaIndex (3,5,7),false,(585763/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 57, 60, 59, 18],⟨areaIndex (0,2,5),true,(96129/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 54, 0, 59, 15],⟨areaIndex (0,3,5),true,(11901/125000)⟩⟩, .regular ⟨.polynomial 5,[61, 31, 1, 36, 7],⟨areaIndex (0,2,7),true,(211499/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 37, 59, 38, 18],⟨areaIndex (3,5,7),true,(117579/500000)⟩⟩, .regular ⟨.polynomial 7,[48, 27, 46, 28, 13],⟨areaIndex (3,5,9),true,(101883/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 0, 32, 29, 10],⟨areaIndex (4,5,9),true,(97067/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 31, 52, 39, 7],⟨areaIndex (3,8,9),true,(104629/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 26, 32, 27, 9],⟨areaIndex (5,8,9),true,(64513/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 2, 47, 31, 15],⟨areaIndex (3,5,9),true,(6409/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(6409/62500)⟩, ⟨areaIndex (5,8,9),true,(64513/500000)⟩, ⟨areaIndex (3,8,9),true,(104629/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(97067/1000000)⟩, ⟨areaIndex (3,5,9),true,(101883/1000000)⟩, ⟨areaIndex (3,5,7),true,(117579/500000)⟩,
   ⟨areaIndex (0,2,7),true,(211499/1000000)⟩, ⟨areaIndex (0,3,5),true,(11901/125000)⟩, ⟨areaIndex (0,2,5),true,(96129/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(585763/1000000)⟩, ⟨areaIndex (0,2,8),false,(24799/50000)⟩, ⟨areaIndex (2,7,8),false,(26813/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 72, 38, 71, 43, 69, 14],⟨areaIndex (0,1,7),true,(56569/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 58, 39, 65, 44, 60, 10],⟨areaIndex (0,2,8),true,(85087/500000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 58, 40, 65, 45, 60, 24],⟨areaIndex (3,5,7),true,(121667/500000)⟩⟩, .regular ⟨.polynomial 15,[56, 31, 3, 50, 54, 32, 18],⟨areaIndex (3,7,8),true,(51757/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 60, 50],⟨areaIndex (0,1,9),true,(149569/500000)⟩⟩, .regular ⟨.polynomial 17,[69, 62, 1],⟨areaIndex (0,3,7),true,(144757/500000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 61, 8],⟨areaIndex (0,3,9),true,(290629/1000000)⟩⟩, .regular ⟨.polynomial 19,[66, 62, 8],⟨areaIndex (0,5,9),true,(157513/500000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 51, 5],⟨areaIndex (2,5,7),false,(621429/1000000)⟩⟩, .regular ⟨.polynomial 21,[52, 44, 5],⟨areaIndex (2,3,8),true,(144757/500000)⟩⟩,
   .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [70, 1] ⟨areaIndex (0,2,5),true,(109519/1000000)⟩, .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [3, 31] ⟨areaIndex (0,3,5),true,(68091/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(68091/500000)⟩, ⟨areaIndex (0,2,5),true,(109519/1000000)⟩, ⟨areaIndex (2,3,8),true,(144757/500000)⟩,
   ⟨areaIndex (2,5,7),false,(621429/1000000)⟩, ⟨areaIndex (0,5,9),true,(157513/500000)⟩, ⟨areaIndex (0,3,9),true,(290629/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(144757/500000)⟩, ⟨areaIndex (0,1,9),true,(149569/500000)⟩, ⟨areaIndex (3,7,8),true,(51757/500000)⟩,
   ⟨areaIndex (3,5,7),true,(121667/500000)⟩, ⟨areaIndex (0,2,8),true,(85087/500000)⟩, ⟨areaIndex (0,1,7),true,(56569/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 25,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[40, 61, 71, 14, 41, 34],⟨areaIndex (0,5,7),false,(685523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[41, 62, 72, 15, 86, 32],⟨areaIndex (1,4,7),false,(638769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[41, 60, 11, 23, 6, 3],⟨areaIndex (2,5,7),false,(123889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[42, 61, 12, 24, 6, 62],⟨areaIndex (3,5,7),true,(9921/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[43, 9, 83, 17, 81, 59, 52],⟨areaIndex (4,5,8),true,(112929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[43, 59, 81, 18, 13, 61, 52],⟨areaIndex (3,8,9),true,(5757/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[41, 0, 76, 85, 46, 38],⟨areaIndex (1,8,9),false,(138249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[42, 1, 77, 86, 46, 63],⟨areaIndex (2,3,8),false,(8986/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[43, 2, 78, 87, 45, 36],⟨areaIndex (2,8,9),false,(209/400)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(209/400)⟩, ⟨areaIndex (2,3,8),false,(8986/15625)⟩, ⟨areaIndex (1,8,9),false,(138249/250000)⟩,
   ⟨areaIndex (3,8,9),true,(5757/50000)⟩, ⟨areaIndex (4,5,8),true,(112929/1000000)⟩, ⟨areaIndex (3,5,7),true,(9921/40000)⟩,
   ⟨areaIndex (2,5,7),false,(123889/250000)⟩, ⟨areaIndex (1,4,7),false,(638769/1000000)⟩, ⟨areaIndex (0,5,7),false,(685523/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[8, 53, 81, 83, 17, 24, 55],⟨areaIndex (3,8,9),true,(24221/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 55, 72, 75, 94, 87, 85],⟨areaIndex (0,5,8),true,(1501/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[4, 54, 72, 73, 74, 27],⟨areaIndex (5,7,9),true,(34603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[13, 8, 65, 70, 95, 16],⟨areaIndex (0,2,7),true,(224709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[14, 9, 66, 71, 82, 15],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[15, 10, 67, 72, 70, 65],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[16, 11, 68, 73, 16],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 60, 66, 68, 67, 4],⟨areaIndex (5,8,9),true,(156217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[44, 5, 2, 70, 104, 101, 27],⟨areaIndex (0,1,7),true,(158453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 61, 3, 68, 69, 1],⟨areaIndex (5,7,9),true,(153353/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 63],⟨areaIndex (2,3,5),true,(175841/250000)⟩⟩, .regular ⟨.polynomial 28,[2, 91, 81],⟨areaIndex (0,1,9),true,(344453/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(344453/1000000)⟩, ⟨areaIndex (2,3,5),true,(175841/250000)⟩, ⟨areaIndex (5,7,9),true,(153353/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(158453/1000000)⟩, ⟨areaIndex (5,8,9),true,(156217/1000000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (0,2,7),true,(224709/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(34603/250000)⟩, ⟨areaIndex (0,5,8),true,(1501/12500)⟩, ⟨areaIndex (3,8,9),true,(24221/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[100, 91, 11],⟨areaIndex (0,3,9),true,(61421/200000)⟩⟩, .regular ⟨.polynomial 30,[11, 94, 66],⟨areaIndex (0,5,7),true,(1913/6250)⟩⟩,
   .regular ⟨.polynomial 31,[12, 93, 6],⟨areaIndex (0,5,9),true,(369297/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 91, 82],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[79, 77, 20],⟨areaIndex (2,4,5),true,(298929/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 79, 28, 84, 27],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 74, 83, 75, 27],⟨areaIndex (3,5,9),true,(102721/1000000)⟩⟩, .regular ⟨.polynomial 36,[112, 79, 4, 30, 58],⟨areaIndex (0,2,5),true,(172483/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 1, 80, 77, 30],⟨areaIndex (4,5,9),true,(52507/500000)⟩⟩, .regular ⟨.polynomial 37,[82, 11, 81, 74, 27],⟨areaIndex (5,8,9),true,(159021/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[97, 1, 94, 78, 62],⟨areaIndex (3,5,9),true,(52513/500000)⟩⟩, .regular ⟨.polynomial 13,[12, 104, 85, 111, 90, 21, 16],⟨areaIndex (0,2,8),true,(191639/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(191639/1000000)⟩, ⟨areaIndex (3,5,9),true,(52513/500000)⟩, ⟨areaIndex (5,8,9),true,(159021/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(52507/500000)⟩, ⟨areaIndex (0,2,5),true,(172483/1000000)⟩, ⟨areaIndex (3,5,9),true,(102721/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121021/1000000)⟩, ⟨areaIndex (2,4,5),true,(298929/1000000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(369297/1000000)⟩, ⟨areaIndex (0,5,7),true,(1913/6250)⟩, ⟨areaIndex (0,3,9),true,(61421/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[13, 104, 86, 11, 91, 9, 70],⟨areaIndex (3,5,7),true,(66801/250000)⟩⟩, .regular ⟨.polynomial 38,[78, 90, 77, 14, 3, 92, 26],⟨areaIndex (5,7,9),true,(30899/200000)⟩⟩,
   .regular ⟨.polynomial 15,[103, 78, 3, 97, 101, 79, 65],⟨areaIndex (3,7,8),true,(12969/125000)⟩⟩, .regular ⟨.polynomial 17,[115, 108, 0],⟨areaIndex (0,3,7),true,(36219/125000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 104, 95],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩, .regular ⟨.polynomial 21,[96, 88, 2],⟨areaIndex (2,3,8),true,(36219/125000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(701071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[80, 99, 4, 28, 12, 42],⟨areaIndex (2,5,7),false,(488561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[81, 3, 121, 9, 119, 16, 90],⟨areaIndex (4,5,8),true,(14383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[42, 87, 115, 32, 21, 11, 89],⟨areaIndex (3,8,9),true,(123677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[42, 89, 106, 109, 128, 121, 21],⟨areaIndex (0,5,8),true,(62011/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(62011/500000)⟩, ⟨areaIndex (3,8,9),true,(123677/1000000)⟩, ⟨areaIndex (4,5,8),true,(14383/125000)⟩,
   ⟨areaIndex (2,5,7),false,(488561/1000000)⟩, ⟨areaIndex (2,3,4),false,(701071/1000000)⟩, ⟨areaIndex (1,2,5),true,(307021/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(36219/125000)⟩, ⟨areaIndex (1,2,3),true,(307021/1000000)⟩, ⟨areaIndex (0,3,7),true,(36219/125000)⟩,
   ⟨areaIndex (3,7,8),true,(12969/125000)⟩, ⟨areaIndex (5,7,9),true,(30899/200000)⟩, ⟨areaIndex (3,5,7),true,(66801/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[46, 11, 98, 103, 128, 16],⟨areaIndex (0,2,7),true,(46233/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[47, 12, 99, 104, 8, 6],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 91, 97, 99, 98, 12],⟨areaIndex (5,8,9),true,(32303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[75, 13, 33, 101, 135, 132, 27],⟨areaIndex (0,1,7),true,(86421/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 93],⟨areaIndex (2,3,5),true,(351801/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 121, 111],⟨areaIndex (0,1,9),true,(179421/500000)⟩⟩,
   .regular ⟨.polynomial 29,[130, 121, 7],⟨areaIndex (0,3,9),true,(309677/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 124, 96],⟨areaIndex (0,5,7),true,(155011/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 123, 5],⟨areaIndex (0,5,9),true,(378537/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 121, 112],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩,
   .regular ⟨.polynomial 33,[109, 107, 12],⟨areaIndex (2,4,5),true,(37633/125000)⟩⟩, .regular ⟨.polynomial 34,[1, 109, 16, 114, 57],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12743/100000)⟩, ⟨areaIndex (2,4,5),true,(37633/125000)⟩, ⟨areaIndex (1,2,3),true,(155961/500000)⟩,
   ⟨areaIndex (0,5,9),true,(378537/1000000)⟩, ⟨areaIndex (0,5,7),true,(155011/500000)⟩, ⟨areaIndex (0,3,9),true,(309677/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(179421/500000)⟩, ⟨areaIndex (2,3,5),true,(351801/500000)⟩, ⟨areaIndex (0,1,7),true,(86421/500000)⟩,
   ⟨areaIndex (5,8,9),true,(32303/200000)⟩, ⟨areaIndex (1,2,7),true,(62961/500000)⟩, ⟨areaIndex (0,2,7),true,(46233/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[7, 104, 113, 105, 16],⟨areaIndex (3,5,9),true,(13209/125000)⟩⟩, .regular ⟨.polynomial 36,[142, 109, 4, 18, 88],⟨areaIndex (0,2,5),true,(93027/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 131, 112, 138, 117, 14, 43],⟨areaIndex (0,2,8),true,(96183/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 131, 113, 8, 118, 6, 97],⟨areaIndex (3,5,7),true,(67377/250000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 117, 104, 11, 13, 119, 53],⟨areaIndex (5,7,9),true,(19367/125000)⟩⟩, .regular ⟨.polynomial 15,[130, 105, 4, 124, 128, 106, 92],⟨areaIndex (3,7,8),true,(51907/500000)⟩⟩,
   .regular ⟨.polynomial 17,[142, 135, 0],⟨areaIndex (0,3,7),true,(144907/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 131, 122],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩,
   .regular ⟨.polynomial 21,[123, 115, 2],⟨areaIndex (2,3,8),true,(144907/500000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(87367/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[107, 126, 4, 22, 9, 69],⟨areaIndex (2,5,7),false,(243521/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(243521/500000)⟩, ⟨areaIndex (2,3,4),false,(87367/125000)⟩, ⟨areaIndex (1,2,5),true,(31343/100000)⟩,
   ⟨areaIndex (2,3,8),true,(144907/500000)⟩, ⟨areaIndex (1,2,3),true,(31343/100000)⟩, ⟨areaIndex (0,3,7),true,(144907/500000)⟩,
   ⟨areaIndex (3,7,8),true,(51907/500000)⟩, ⟨areaIndex (5,7,9),true,(19367/125000)⟩, ⟨areaIndex (3,5,7),true,(67377/250000)⟩,
   ⟨areaIndex (0,2,8),true,(96183/500000)⟩, ⟨areaIndex (0,2,5),true,(93027/500000)⟩, ⟨areaIndex (3,5,9),true,(13209/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[108, 3, 148, 9, 146, 13, 117],⟨areaIndex (4,5,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[69, 114, 142, 25, 18, 12, 116],⟨areaIndex (3,8,9),true,(62057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[69, 116, 133, 136, 155, 148, 18],⟨areaIndex (0,5,8),true,(31149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[73, 11, 125, 130, 155, 13],⟨areaIndex (0,2,7),true,(58139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[74, 12, 126, 131, 8, 6],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 118, 124, 126, 125, 12],⟨areaIndex (5,8,9),true,(162103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[102, 13, 60, 128, 162, 159, 24],⟨areaIndex (0,1,7),true,(177411/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 120],⟨areaIndex (2,3,5),true,(43979/62500)⟩⟩,
   .regular ⟨.polynomial 28,[1, 148, 138],⟨areaIndex (0,1,9),true,(363411/1000000)⟩⟩, .regular ⟨.polynomial 29,[157, 148, 7],⟨areaIndex (0,3,9),true,(155057/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 151, 123],⟨areaIndex (0,5,7),true,(77649/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 150, 5],⟨areaIndex (0,5,9),true,(379699/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(379699/1000000)⟩, ⟨areaIndex (0,5,7),true,(77649/250000)⟩, ⟨areaIndex (0,3,9),true,(155057/500000)⟩,
   ⟨areaIndex (0,1,9),true,(363411/1000000)⟩, ⟨areaIndex (2,3,5),true,(43979/62500)⟩, ⟨areaIndex (0,1,7),true,(177411/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(162103/1000000)⟩, ⟨areaIndex (1,2,7),true,(128551/1000000)⟩, ⟨areaIndex (0,2,7),true,(58139/250000)⟩,
   ⟨areaIndex (0,5,8),true,(31149/250000)⟩, ⟨areaIndex (3,8,9),true,(62057/500000)⟩, ⟨areaIndex (4,5,8),true,(115293/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[7, 148, 139],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩, .regular ⟨.polynomial 33,[136, 134, 12],⟨areaIndex (2,4,5),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 136, 16, 141, 84],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩, .regular ⟨.polynomial 35,[7, 131, 140, 132, 16],⟨areaIndex (3,5,9),true,(106003/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[169, 136, 4, 18, 115],⟨areaIndex (0,2,5),true,(94463/500000)⟩⟩, .regular ⟨.polynomial 13,[9, 158, 139, 165, 144, 14, 70],⟨areaIndex (0,2,8),true,(48119/250000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 158, 140, 8, 145, 6, 124],⟨areaIndex (3,5,7),true,(33731/125000)⟩⟩, .regular ⟨.polynomial 38,[132, 144, 131, 11, 13, 146, 80],⟨areaIndex (5,7,9),true,(77521/500000)⟩⟩,
   .regular ⟨.polynomial 15,[157, 132, 4, 151, 155, 133, 119],⟨areaIndex (3,7,8),true,(20769/200000)⟩⟩, .regular ⟨.polynomial 17,[169, 162, 0],⟨areaIndex (0,3,7),true,(57969/200000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 158, 149],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 21,[150, 142, 2],⟨areaIndex (2,3,8),true,(57969/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(57969/200000)⟩, ⟨areaIndex (1,2,3),true,(19681/62500)⟩, ⟨areaIndex (0,3,7),true,(57969/200000)⟩,
   ⟨areaIndex (3,7,8),true,(20769/200000)⟩, ⟨areaIndex (5,7,9),true,(77521/500000)⟩, ⟨areaIndex (3,5,7),true,(33731/125000)⟩,
   ⟨areaIndex (0,2,8),true,(48119/250000)⟩, ⟨areaIndex (0,2,5),true,(94463/500000)⟩, ⟨areaIndex (3,5,9),true,(106003/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2014/15625)⟩, ⟨areaIndex (2,4,5),true,(301293/1000000)⟩, ⟨areaIndex (1,2,3),true,(314551/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(698707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[134, 153, 4, 22, 9, 96],⟨areaIndex (2,5,7),false,(243351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[135, 3, 175, 9, 173, 13, 144],⟨areaIndex (4,5,8),true,(115317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[96, 141, 169, 25, 18, 12, 143],⟨areaIndex (3,8,9),true,(62109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[96, 143, 160, 163, 182, 175, 18],⟨areaIndex (0,5,8),true,(3117/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[100, 11, 152, 157, 182, 13],⟨areaIndex (0,2,7),true,(232851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[101, 12, 153, 158, 8, 6],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 145, 151, 153, 152, 12],⟨areaIndex (5,8,9),true,(40559/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[129, 13, 87, 155, 189, 186, 24],⟨areaIndex (0,1,7),true,(89431/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 147],⟨areaIndex (2,3,5),true,(140739/200000)⟩⟩, .regular ⟨.polynomial 28,[1, 175, 165],⟨areaIndex (0,1,9),true,(182431/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(182431/500000)⟩, ⟨areaIndex (2,3,5),true,(140739/200000)⟩, ⟨areaIndex (0,1,7),true,(89431/500000)⟩,
   ⟨areaIndex (5,8,9),true,(40559/250000)⟩, ⟨areaIndex (1,2,7),true,(2018/15625)⟩, ⟨areaIndex (0,2,7),true,(232851/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3117/25000)⟩, ⟨areaIndex (3,8,9),true,(62109/500000)⟩, ⟨areaIndex (4,5,8),true,(115317/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(243351/500000)⟩, ⟨areaIndex (2,3,4),false,(698707/1000000)⟩, ⟨areaIndex (1,2,5),true,(19681/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[184, 175, 7],⟨areaIndex (0,3,9),true,(155109/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 178, 150],⟨areaIndex (0,5,7),true,(7767/25000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 177, 5],⟨areaIndex (0,5,9),true,(94979/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 175, 166],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩,
   .regular ⟨.polynomial 33,[163, 161, 12],⟨areaIndex (2,4,5),true,(301317/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 163, 16, 168, 111],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 158, 167, 159, 16],⟨areaIndex (3,5,9),true,(53021/500000)⟩⟩, .regular ⟨.polynomial 36,[196, 163, 4, 18, 142],⟨areaIndex (0,2,5),true,(189569/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 185, 166, 192, 171, 14, 97],⟨areaIndex (0,2,8),true,(12031/62500)⟩⟩, .regular ⟨.polynomial 14,[10, 185, 167, 8, 172, 6, 151],⟨areaIndex (3,5,7),true,(269923/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[159, 171, 158, 11, 13, 173, 107],⟨areaIndex (5,7,9),true,(38767/250000)⟩⟩, .regular ⟨.polynomial 15,[184, 159, 4, 178, 182, 160, 146],⟨areaIndex (3,7,8),true,(103849/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(103849/1000000)⟩, ⟨areaIndex (5,7,9),true,(38767/250000)⟩, ⟨areaIndex (3,5,7),true,(269923/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(12031/62500)⟩, ⟨areaIndex (0,2,5),true,(189569/1000000)⟩, ⟨areaIndex (3,5,9),true,(53021/500000)⟩,
   ⟨areaIndex (1,2,7),true,(129231/1000000)⟩, ⟨areaIndex (2,4,5),true,(301317/1000000)⟩, ⟨areaIndex (1,2,3),true,(19697/62500)⟩,
   ⟨areaIndex (0,5,9),true,(94979/250000)⟩, ⟨areaIndex (0,5,7),true,(7767/25000)⟩, ⟨areaIndex (0,3,9),true,(155109/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[196, 189, 0],⟨areaIndex (0,3,7),true,(289849/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 185, 176],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[177, 169, 2],⟨areaIndex (2,3,8),true,(289849/1000000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(698683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[161, 180, 4, 22, 9, 123],⟨areaIndex (2,5,7),false,(486629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[162, 3, 202, 9, 200, 13, 171],⟨areaIndex (4,5,8),true,(2883/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[123, 168, 196, 25, 18, 12, 170],⟨areaIndex (3,8,9),true,(124237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[123, 170, 187, 190, 209, 202, 18],⟨areaIndex (0,5,8),true,(31173/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[127, 11, 179, 184, 209, 13],⟨areaIndex (0,2,7),true,(232917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[128, 12, 180, 185, 8, 6],⟨areaIndex (1,2,7),true,(129289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 172, 178, 180, 179, 12],⟨areaIndex (5,8,9),true,(32453/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(32453/200000)⟩, ⟨areaIndex (1,2,7),true,(129289/1000000)⟩, ⟨areaIndex (0,2,7),true,(232917/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31173/250000)⟩, ⟨areaIndex (3,8,9),true,(124237/1000000)⟩, ⟨areaIndex (4,5,8),true,(2883/25000)⟩,
   ⟨areaIndex (2,5,7),false,(486629/1000000)⟩, ⟨areaIndex (2,3,4),false,(698683/1000000)⟩, ⟨areaIndex (1,2,5),true,(315231/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(289849/1000000)⟩, ⟨areaIndex (1,2,3),true,(315231/1000000)⟩, ⟨areaIndex (0,3,7),true,(289849/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[156, 13, 114, 182, 216, 213, 24],⟨areaIndex (0,1,7),true,(89661/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 174],⟨areaIndex (2,3,5),true,(703699/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 202, 192],⟨areaIndex (0,1,9),true,(182661/500000)⟩⟩, .regular ⟨.polynomial 29,[211, 202, 7],⟨areaIndex (0,3,9),true,(310237/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 205, 177],⟨areaIndex (0,5,7),true,(77673/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 204, 5],⟨areaIndex (0,5,9),true,(379957/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 202, 193],⟨areaIndex (1,2,3),true,(315289/1000000)⟩⟩, .regular ⟨.polynomial 33,[190, 188, 12],⟨areaIndex (2,4,5),true,(7533/25000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 190, 16, 195, 138],⟨areaIndex (1,2,7),true,(129307/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 185, 194, 186, 16],⟨areaIndex (3,5,9),true,(53023/500000)⟩⟩,
   .regular ⟨.polynomial 36,[223, 190, 4, 18, 169],⟨areaIndex (0,2,5),true,(189713/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 211, 193, 7, 198, 5, 177],⟨areaIndex (3,5,7),true,(16871/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16871/62500)⟩, ⟨areaIndex (0,2,5),true,(189713/1000000)⟩, ⟨areaIndex (3,5,9),true,(53023/500000)⟩,
   ⟨areaIndex (1,2,7),true,(129307/1000000)⟩, ⟨areaIndex (2,4,5),true,(7533/25000)⟩, ⟨areaIndex (1,2,3),true,(315289/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(379957/1000000)⟩, ⟨areaIndex (0,5,7),true,(77673/250000)⟩, ⟨areaIndex (0,3,9),true,(310237/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(182661/500000)⟩, ⟨areaIndex (2,3,5),true,(703699/1000000)⟩, ⟨areaIndex (0,1,7),true,(89661/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[185, 197, 184, 10, 12, 199, 133],⟨areaIndex (5,7,9),true,(155073/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 209, 200],⟨areaIndex (1,2,3),true,(315307/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(315307/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(17467/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[184, 203, 27, 18, 5, 146],⟨areaIndex (2,5,7),false,(243307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[145, 190, 218, 20, 13, 7, 192],⟨areaIndex (3,8,9),true,(1553/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[145, 192, 209, 212, 231, 224, 13],⟨areaIndex (0,5,8),true,(62347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[149, 7, 201, 206, 231, 8],⟨areaIndex (0,2,7),true,(232931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[150, 8, 202, 207, 6, 5],⟨areaIndex (1,2,7),true,(129321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 194, 200, 202, 201, 8],⟨areaIndex (5,8,9),true,(162271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[178, 9, 136, 204, 238, 235, 19],⟨areaIndex (0,1,7),true,(44867/250000)⟩⟩, .regular ⟨.polynomial 28,[0, 223, 213],⟨areaIndex (0,1,9),true,(91367/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(91367/250000)⟩, ⟨areaIndex (0,1,7),true,(44867/250000)⟩, ⟨areaIndex (5,8,9),true,(162271/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(129321/1000000)⟩, ⟨areaIndex (0,2,7),true,(232931/1000000)⟩, ⟨areaIndex (0,5,8),true,(62347/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1553/12500)⟩, ⟨areaIndex (2,5,7),false,(243307/500000)⟩, ⟨areaIndex (2,3,4),false,(17467/25000)⟩,
   ⟨areaIndex (1,2,5),true,(315307/1000000)⟩, ⟨areaIndex (1,2,3),true,(315307/1000000)⟩, ⟨areaIndex (5,7,9),true,(155073/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[232, 223, 6],⟨areaIndex (0,3,9),true,(1939/6250)⟩⟩, .regular ⟨.polynomial 30,[6, 226, 198],⟨areaIndex (0,5,7),true,(155347/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 225, 4],⟨areaIndex (0,5,9),true,(75993/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 223, 214],⟨areaIndex (1,2,3),true,(315321/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 210, 13, 215, 158],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩, .regular ⟨.polynomial 35,[27, 205, 214, 206, 13],⟨areaIndex (3,5,9),true,(106047/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[243, 210, 3, 15, 189],⟨areaIndex (0,2,5),true,(94873/500000)⟩⟩, .regular ⟨.polynomial 14,[29, 231, 213, 6, 218, 4, 197],⟨areaIndex (3,5,7),true,(269939/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[205, 217, 204, 30, 10, 219, 153],⟨areaIndex (5,7,9),true,(77537/500000)⟩⟩, .regular ⟨.polynomial 15,[230, 205, 3, 224, 228, 206, 192],⟨areaIndex (3,7,8),true,(2077/20000)⟩⟩,
   .regular ⟨.polynomial 17,[242, 235, 0],⟨areaIndex (0,3,7),true,(5797/20000)⟩⟩, .regular ⟨.polynomial 39,[6, 231, 222],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(12613/40000)⟩, ⟨areaIndex (0,3,7),true,(5797/20000)⟩, ⟨areaIndex (3,7,8),true,(2077/20000)⟩,
   ⟨areaIndex (5,7,9),true,(77537/500000)⟩, ⟨areaIndex (3,5,7),true,(269939/1000000)⟩, ⟨areaIndex (0,2,5),true,(94873/500000)⟩,
   ⟨areaIndex (3,5,9),true,(106047/1000000)⟩, ⟨areaIndex (1,2,7),true,(5173/40000)⟩, ⟨areaIndex (1,2,3),true,(315321/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(75993/200000)⟩, ⟨areaIndex (0,5,7),true,(155347/500000)⟩, ⟨areaIndex (0,3,9),true,(1939/6250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[223, 215, 2],⟨areaIndex (2,3,8),true,(5797/20000)⟩⟩, .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [10, 201] ⟨areaIndex (0,3,5),true,(82127/500000)⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(12613/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[207, 226, 4, 19, 207],⟨areaIndex (0,2,7),false,(48513/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[208, 227, 5, 20, 9, 170],⟨areaIndex (2,5,7),false,(486609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[169, 214, 242, 22, 16, 11, 216],⟨areaIndex (3,8,9),true,(124241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[172, 10, 224, 229, 254, 11],⟨areaIndex (0,2,7),true,(46587/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[173, 11, 225, 230, 211, 5],⟨areaIndex (0,3,7),false,(247571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[174, 12, 226, 231, 8, 5],⟨areaIndex (1,2,7),true,(8083/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 218, 224, 226, 225, 12],⟨areaIndex (5,8,9),true,(162273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[202, 13, 160, 228, 262, 259, 22],⟨areaIndex (0,1,7),true,(35903/200000)⟩⟩, .regular ⟨.polynomial 27,[13, 220],⟨areaIndex (2,3,5),true,(7037/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(7037/10000)⟩, ⟨areaIndex (0,1,7),true,(35903/200000)⟩, ⟨areaIndex (5,8,9),true,(162273/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8083/62500)⟩, ⟨areaIndex (0,3,7),false,(247571/500000)⟩, ⟨areaIndex (0,2,7),true,(46587/200000)⟩,
   ⟨areaIndex (3,8,9),true,(124241/1000000)⟩, ⟨areaIndex (2,5,7),false,(486609/1000000)⟩, ⟨areaIndex (0,2,7),false,(48513/100000)⟩,
   ⟨areaIndex (1,2,5),true,(12613/40000)⟩, ⟨areaIndex (0,3,5),true,(82127/500000)⟩, ⟨areaIndex (2,3,8),true,(5797/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[1, 248, 238],⟨areaIndex (0,1,9),true,(73103/200000)⟩⟩, .regular ⟨.polynomial 29,[257, 248, 7],⟨areaIndex (0,3,9),true,(310241/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 249, 4],⟨areaIndex (0,5,9),true,(379967/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 247, 238],⟨areaIndex (1,2,3),true,(4927/15625)⟩⟩,
   .regular ⟨.polynomial 34,[0, 234, 13, 239, 182],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩, .regular ⟨.polynomial 36,[266, 233, 2, 14, 212],⟨areaIndex (0,2,5),true,(189753/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[227, 239, 226, 6, 8, 241, 175],⟨areaIndex (5,7,9),true,(6203/40000)⟩⟩, .regular ⟨.polynomial 40,[267, 228, 242, 36, 20, 236, 15],⟨areaIndex (3,5,8),true,(212509/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 252, 243],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩, .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[226, 245, 23, 15, 4, 188],⟨areaIndex (2,5,7),false,(30413/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[15, 25, 260, 267, 275, 2, 6],⟨areaIndex (1,2,8),true,(70791/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(70791/500000)⟩, ⟨areaIndex (2,5,7),false,(30413/62500)⟩, ⟨areaIndex (1,2,5),true,(315329/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(315329/1000000)⟩, ⟨areaIndex (3,5,8),true,(212509/1000000)⟩, ⟨areaIndex (5,7,9),true,(6203/40000)⟩,
   ⟨areaIndex (0,2,5),true,(189753/1000000)⟩, ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (1,2,3),true,(4927/15625)⟩,
   ⟨areaIndex (0,5,9),true,(379967/1000000)⟩, ⟨areaIndex (0,3,9),true,(310241/1000000)⟩, ⟨areaIndex (0,1,9),true,(73103/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[190, 28, 242, 247, 3, 2],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 234, 240, 242, 241, 6],⟨areaIndex (5,8,9),true,(81137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[218, 7, 176, 244, 278, 275, 13],⟨areaIndex (0,1,7),true,(17953/100000)⟩⟩, .regular ⟨.polynomial 28,[0, 263, 253],⟨areaIndex (0,1,9),true,(36553/100000)⟩⟩,
   .regular ⟨.polynomial 31,[45, 263, 2],⟨areaIndex (0,5,9),true,(5937/15625)⟩⟩, .regular ⟨.polynomial 32,[4, 261, 252],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(31533/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[197, 11, 248, 30, 0, 264],⟨areaIndex (1,5,8),true,(145641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[224, 13, 182, 250, 284, 281, 4],⟨areaIndex (0,1,7),true,(89767/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 269, 259],⟨areaIndex (0,1,9),true,(182767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[226, 15, 184, 252, 286, 283, 0],⟨areaIndex (0,1,7),true,(11221/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(11221/62500)⟩, ⟨areaIndex (0,1,9),true,(182767/500000)⟩, ⟨areaIndex (0,1,7),true,(89767/500000)⟩,
   ⟨areaIndex (1,5,8),true,(145641/1000000)⟩, ⟨areaIndex (1,2,5),true,(31533/100000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩,
   ⟨areaIndex (0,5,9),true,(5937/15625)⟩, ⟨areaIndex (0,1,9),true,(36553/100000)⟩, ⟨areaIndex (0,1,7),true,(17953/100000)⟩,
   ⟨areaIndex (5,8,9),true,(81137/500000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(11221/62500)⟩,
   ⟨areaIndex (0,1,9),true,(182767/500000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5797/20000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(310241/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(155347/500000)⟩, ⟨areaIndex (0,5,9),true,(5937/15625)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩,
   ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (1,2,8),true,(70791/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(145641/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (2,3,4),false,(17467/25000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(7533/25000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmmStage0
