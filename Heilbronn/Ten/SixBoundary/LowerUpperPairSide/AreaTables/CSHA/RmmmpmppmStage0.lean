module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmppmStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (0,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(158502894711/500000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (1,5,9),false,(388619623/400000000)⟩,
   ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,4,5),false,(762957/1000000)⟩, ⟨areaIndex (1,3,9),false,(1037834203/2000000000)⟩,
   ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩, ⟨areaIndex (1,3,4),false,(1787/2000)⟩, ⟨areaIndex (0,3,9),false,(580769/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(86797969569/100000000000)⟩, ⟨areaIndex (0,1,9),false,(17282485647/25000000000)⟩,
   ⟨areaIndex (0,1,4),false,(25662810941/40000000000)⟩, ⟨areaIndex (0,1,3),false,(76137920507/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13997/20000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(13997/20000)⟩, ⟨areaIndex (1,3,4),true,(54114551/200000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(30152764691/200000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (762957/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (25662810941/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (13997/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13997/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (54114551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 0 3 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 2 3

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 8 0 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,3,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,5,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 3 5 7 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 1 3 4 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,1,3,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,1,3) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,1,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 2 3 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,3,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,3,4,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 46],⟨areaIndex (2,7,8),false,(26813/100000)⟩⟩, .regular ⟨.polynomial 1,[11, 56, 29],⟨areaIndex (0,2,7),false,(24799/50000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 56, 46],⟨areaIndex (3,8,9),false,(394769/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 31, 27],⟨areaIndex (3,5,7),false,(585763/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 60, 63, 62, 17],⟨areaIndex (0,2,5),true,(96129/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 40, 45, 42, 9],⟨areaIndex (1,3,8),true,(7393/62500)⟩⟩,
   .regular ⟨.polynomial 6,[64, 30, 1, 34, 7],⟨areaIndex (0,2,7),true,(211499/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 29, 34, 31, 8],⟨areaIndex (2,7,9),true,(94479/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 26, 46, 28, 15],⟨areaIndex (3,5,9),true,(101883/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 0, 31, 29, 10],⟨areaIndex (4,5,9),true,(97067/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 41, 54, 4, 7],⟨areaIndex (0,1,8),true,(93593/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 25, 32, 26, 10],⟨areaIndex (5,8,9),true,(64513/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(64513/500000)⟩, ⟨areaIndex (0,1,8),true,(93593/1000000)⟩, ⟨areaIndex (4,5,9),true,(97067/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(101883/1000000)⟩, ⟨areaIndex (2,7,9),true,(94479/1000000)⟩, ⟨areaIndex (0,2,7),true,(211499/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7393/62500)⟩, ⟨areaIndex (0,2,5),true,(96129/1000000)⟩, ⟨areaIndex (3,5,7),false,(585763/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(394769/1000000)⟩, ⟨areaIndex (0,2,7),false,(24799/50000)⟩, ⟨areaIndex (2,7,8),false,(26813/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 2, 46, 30, 15],⟨areaIndex (3,5,9),true,(6409/62500)⟩⟩, .regular ⟨.polynomial 13,[42, 59, 37, 67, 41, 61, 9],⟨areaIndex (0,2,8),true,(85087/500000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 59, 39, 67, 42, 64, 23],⟨areaIndex (3,4,7),true,(56081/500000)⟩⟩, .regular ⟨.polynomial 15,[44, 60, 39, 68, 43, 62, 24],⟨areaIndex (3,5,7),true,(121667/500000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 52, 60, 57, 69, 53, 28],⟨areaIndex (3,8,9),true,(120107/1000000)⟩⟩, .regular ⟨.polynomial 17,[77, 36, 60, 68, 75, 54, 30],⟨areaIndex (2,4,8),true,(4069/31250)⟩⟩,
   .regular ⟨.polynomial 18,[76, 33, 46, 66, 73, 41, 16],⟨areaIndex (3,5,8),true,(199883/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 33, 6, 52, 57, 34, 21],⟨areaIndex (3,7,8),true,(51757/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 71, 57],⟨areaIndex (0,1,4),true,(279593/1000000)⟩⟩, .regular ⟨.polynomial 21,[75, 67, 1],⟨areaIndex (0,3,7),true,(144757/500000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 66, 5],⟨areaIndex (0,3,9),true,(306107/1000000)⟩⟩, .regular ⟨.polynomial 23,[71, 67, 11],⟨areaIndex (0,5,9),true,(157513/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(157513/500000)⟩, ⟨areaIndex (0,3,9),true,(306107/1000000)⟩, ⟨areaIndex (0,3,7),true,(144757/500000)⟩,
   ⟨areaIndex (0,1,4),true,(279593/1000000)⟩, ⟨areaIndex (3,7,8),true,(51757/500000)⟩, ⟨areaIndex (3,5,8),true,(199883/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(4069/31250)⟩, ⟨areaIndex (3,8,9),true,(120107/1000000)⟩, ⟨areaIndex (3,5,7),true,(121667/500000)⟩,
   ⟨areaIndex (3,4,7),true,(56081/500000)⟩, ⟨areaIndex (0,2,8),true,(85087/500000)⟩, ⟨areaIndex (3,5,9),true,(6409/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 49, 9],⟨areaIndex (2,3,4),true,(149081/500000)⟩⟩, .regular ⟨.polynomial 25,[26, 53, 9],⟨areaIndex (2,5,7),false,(621429/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 49, 42],⟨areaIndex (2,4,5),true,(19763/62500)⟩⟩, .support 27 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [76, 1] ⟨areaIndex (0,2,5),true,(109519/1000000)⟩,
   .support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [4, 36] ⟨areaIndex (0,3,5),true,(68091/500000)⟩, .regular ⟨.polynomial 29,[72],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 30,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(350919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[44, 69, 83, 21, 90, 75, 7],⟨areaIndex (2,3,8),true,(5343/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[45, 70, 84, 22, 11, 72, 18],⟨areaIndex (3,7,8),true,(124281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[46, 71, 85, 23, 11, 72, 52],⟨areaIndex (3,8,9),true,(150853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[45, 63, 13, 28, 45],⟨areaIndex (0,2,7),false,(242733/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(242733/500000)⟩, ⟨areaIndex (3,8,9),true,(150853/1000000)⟩, ⟨areaIndex (3,7,8),true,(124281/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5343/15625)⟩, ⟨areaIndex (2,4,5),false,(350919/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(68091/500000)⟩, ⟨areaIndex (0,2,5),true,(109519/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(19763/62500)⟩, ⟨areaIndex (2,5,7),false,(621429/1000000)⟩, ⟨areaIndex (2,3,4),true,(149081/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[46, 64, 14, 29, 8, 5],⟨areaIndex (2,5,7),false,(123889/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[47, 65, 15, 30, 8, 66],⟨areaIndex (3,5,7),true,(9921/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[48, 5, 92, 24, 90, 11, 58],⟨areaIndex (4,5,8),true,(23383/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[48, 31, 84, 32, 96, 14, 57],⟨areaIndex (3,4,7),true,(32089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[48, 5, 84, 94, 51, 45],⟨areaIndex (1,8,9),false,(138249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[49, 6, 85, 95, 51, 68],⟨areaIndex (2,3,8),false,(8986/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[50, 7, 86, 96, 51, 42],⟨areaIndex (2,8,9),false,(209/400)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[47, 4, 78, 80, 85, 68, 67],⟨areaIndex (2,7,8),true,(14459/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[3, 58, 76, 77, 78, 32],⟨areaIndex (5,7,9),true,(34603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[14, 7, 69, 73, 103, 17],⟨areaIndex (0,2,7),true,(224709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[15, 8, 70, 74, 89, 16],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[16, 9, 71, 75, 74, 69],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (0,2,7),true,(224709/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(34603/250000)⟩, ⟨areaIndex (2,7,8),true,(14459/125000)⟩, ⟨areaIndex (2,8,9),false,(209/400)⟩,
   ⟨areaIndex (2,3,8),false,(8986/15625)⟩, ⟨areaIndex (1,8,9),false,(138249/250000)⟩, ⟨areaIndex (3,4,7),true,(32089/250000)⟩,
   ⟨areaIndex (4,5,8),true,(23383/200000)⟩, ⟨areaIndex (3,5,7),true,(9921/40000)⟩, ⟨areaIndex (2,5,7),false,(123889/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 10, 72, 76, 17],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[18, 30, 72, 16, 19, 89],⟨areaIndex (1,5,8),true,(26649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[18, 11, 73, 32, 110, 29, 109],⟨areaIndex (0,1,8),true,(4709/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 66, 7, 74, 26, 71, 11],⟨areaIndex (3,4,8),true,(138137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 67, 8, 75, 74, 7],⟨areaIndex (5,8,9),true,(156217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 67, 5, 9, 28, 1, 71],⟨areaIndex (3,4,7),true,(27627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[11, 68, 6, 10, 76, 1],⟨areaIndex (5,7,9),true,(153353/1000000)⟩⟩, .regular ⟨.polynomial 0,[101, 11],⟨areaIndex (0,2,3),true,(357761/500000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 71],⟨areaIndex (2,3,5),true,(724131/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 102, 9],⟨areaIndex (0,2,9),true,(104369/250000)⟩⟩,
   .regular ⟨.polynomial 34,[112, 104, 24],⟨areaIndex (0,3,7),true,(310281/1000000)⟩⟩, .regular ⟨.polynomial 2,[113, 103, 24],⟨areaIndex (0,3,9),true,(336853/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(336853/1000000)⟩, ⟨areaIndex (0,3,7),true,(310281/1000000)⟩, ⟨areaIndex (0,2,9),true,(104369/250000)⟩,
   ⟨areaIndex (2,3,5),true,(724131/1000000)⟩, ⟨areaIndex (0,2,3),true,(357761/500000)⟩, ⟨areaIndex (5,7,9),true,(153353/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27627/200000)⟩, ⟨areaIndex (5,8,9),true,(156217/1000000)⟩, ⟨areaIndex (3,4,8),true,(138137/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4709/40000)⟩, ⟨areaIndex (1,5,8),true,(26649/200000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[108, 104, 7],⟨areaIndex (0,5,9),true,(342217/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 100, 89],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[99, 12, 23],⟨areaIndex (1,4,5),true,(8579/25000)⟩⟩, .regular ⟨.polynomial 38,[91, 88, 9],⟨areaIndex (2,3,4),true,(64827/200000)⟩⟩,
   .regular ⟨.polynomial 39,[87, 20, 79],⟨areaIndex (2,5,7),true,(37709/125000)⟩⟩, .regular ⟨.polynomial 40,[9, 109, 7, 119, 73],⟨areaIndex (0,2,8),true,(181429/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 1, 38, 94, 35],⟨areaIndex (0,2,7),true,(49843/200000)⟩⟩, .regular ⟨.polynomial 41,[5, 2, 37, 95, 36],⟨areaIndex (1,2,7),true,(128531/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[96, 90, 95, 3, 37],⟨areaIndex (2,7,9),true,(25523/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 89, 109, 5, 38],⟨areaIndex (1,3,4),true,(28091/100000)⟩⟩,
   .regular ⟨.polynomial 43,[129, 92, 9, 40, 72],⟨areaIndex (0,2,5),true,(82353/500000)⟩⟩, .regular ⟨.polynomial 44,[94, 16, 93, 86, 34],⟨areaIndex (5,8,9),true,(159021/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(159021/1000000)⟩, ⟨areaIndex (0,2,5),true,(82353/500000)⟩, ⟨areaIndex (1,3,4),true,(28091/100000)⟩,
   ⟨areaIndex (2,7,9),true,(25523/250000)⟩, ⟨areaIndex (1,2,7),true,(128531/1000000)⟩, ⟨areaIndex (0,2,7),true,(49843/200000)⟩,
   ⟨areaIndex (0,2,8),true,(181429/1000000)⟩, ⟨areaIndex (2,5,7),true,(37709/125000)⟩, ⟨areaIndex (2,3,4),true,(64827/200000)⟩,
   ⟨areaIndex (1,4,5),true,(8579/25000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩, ⟨areaIndex (0,5,9),true,(342217/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[6, 87, 118, 95, 71],⟨areaIndex (0,5,8),true,(5949/62500)⟩⟩, .regular ⟨.polynomial 13,[16, 119, 8, 127, 101, 0, 24],⟨areaIndex (0,2,8),true,(194863/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 119, 9, 14, 102, 13, 83],⟨areaIndex (3,5,7),true,(144661/500000)⟩⟩, .regular ⟨.polynomial 46,[90, 102, 89, 18, 3, 103, 33],⟨areaIndex (5,7,9),true,(157853/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 99, 24, 46, 113, 19, 44],⟨areaIndex (1,3,8),true,(18809/100000)⟩⟩, .regular ⟨.polynomial 48,[15, 38, 20, 114, 47, 25, 83],⟨areaIndex (2,4,8),true,(142419/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 93, 106, 5, 19, 101, 42],⟨areaIndex (3,5,8),true,(42949/200000)⟩⟩, .regular ⟨.polynomial 49,[28, 133, 2],⟨areaIndex (0,1,3),true,(79763/200000)⟩⟩,
   .regular ⟨.polynomial 50,[90, 21, 108],⟨areaIndex (0,2,7),false,(464699/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 125, 9],⟨areaIndex (0,5,9),true,(69441/200000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 121, 110],⟨areaIndex (1,2,3),true,(314531/1000000)⟩⟩, .regular ⟨.polynomial 25,[52, 111, 18],⟨areaIndex (3,5,7),false,(64041/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(64041/125000)⟩, ⟨areaIndex (1,2,3),true,(314531/1000000)⟩, ⟨areaIndex (0,5,9),true,(69441/200000)⟩,
   ⟨areaIndex (0,2,7),false,(464699/1000000)⟩, ⟨areaIndex (0,1,3),true,(79763/200000)⟩, ⟨areaIndex (3,5,8),true,(42949/200000)⟩,
   ⟨areaIndex (2,4,8),true,(142419/1000000)⟩, ⟨areaIndex (1,3,8),true,(18809/100000)⟩, ⟨areaIndex (5,7,9),true,(157853/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(144661/500000)⟩, ⟨areaIndex (0,2,8),true,(194863/1000000)⟩, ⟨areaIndex (0,5,8),true,(5949/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [2, 92] ⟨areaIndex (0,3,5),true,(37523/250000)⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(314531/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[22],⟨areaIndex (2,4,5),false,(135173/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[100, 10, 141, 36, 139, 24, 107],⟨areaIndex (4,5,8),true,(30889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[100, 125, 139, 37, 32, 5, 24],⟨areaIndex (2,3,8),true,(374419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[101, 126, 140, 38, 30, 128, 35],⟨areaIndex (3,7,8),true,(66389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[102, 127, 141, 39, 30, 128, 108],⟨areaIndex (3,8,9),true,(15531/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[101, 119, 32, 24, 20, 60],⟨areaIndex (2,5,7),false,(233971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[102, 3, 146, 18, 102],⟨areaIndex (0,2,8),false,(400561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[97, 5, 43, 130, 25, 118, 28],⟨areaIndex (2,7,8),true,(124189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 19, 29, 122, 154, 14, 153],⟨areaIndex (0,1,7),true,(38943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[64, 20, 30, 123, 105, 10],⟨areaIndex (0,3,7),false,(237449/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(237449/500000)⟩, ⟨areaIndex (0,1,7),true,(38943/200000)⟩, ⟨areaIndex (2,7,8),true,(124189/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(400561/1000000)⟩, ⟨areaIndex (2,5,7),false,(233971/500000)⟩, ⟨areaIndex (3,8,9),true,(15531/100000)⟩,
   ⟨areaIndex (3,7,8),true,(66389/500000)⟩, ⟨areaIndex (2,3,8),true,(374419/1000000)⟩, ⟨areaIndex (4,5,8),true,(30889/250000)⟩,
   ⟨areaIndex (2,4,5),false,(135173/200000)⟩, ⟨areaIndex (1,2,5),true,(314531/1000000)⟩, ⟨areaIndex (0,3,5),true,(37523/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[65, 21, 31, 124, 13, 10],⟨areaIndex (1,2,7),true,(27373/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[66, 18, 120, 8, 157, 17, 156],⟨areaIndex (0,1,8),true,(31089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[67, 19, 121, 9, 12, 138],⟨areaIndex (1,5,8),true,(146229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 114, 5, 122, 35, 119, 45],⟨areaIndex (3,4,8),true,(73953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 115, 6, 123, 122, 24],⟨areaIndex (5,8,9),true,(169299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[58, 115, 32, 7, 37, 1, 119],⟨areaIndex (3,4,7),true,(144867/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[148, 8],⟨areaIndex (0,2,3),true,(724039/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 118],⟨areaIndex (2,3,5),true,(183157/250000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 158, 27],⟨areaIndex (0,1,3),true,(202723/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 150, 137],⟨areaIndex (0,1,9),true,(76143/200000)⟩⟩,
   .regular ⟨.polynomial 34,[160, 152, 16],⟨areaIndex (0,3,7),true,(159389/500000)⟩⟩, .regular ⟨.polynomial 2,[161, 151, 16],⟨areaIndex (0,3,9),true,(34131/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(34131/100000)⟩, ⟨areaIndex (0,3,7),true,(159389/500000)⟩, ⟨areaIndex (0,1,9),true,(76143/200000)⟩,
   ⟨areaIndex (0,1,3),true,(202723/500000)⟩, ⟨areaIndex (2,3,5),true,(183157/250000)⟩, ⟨areaIndex (0,2,3),true,(724039/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(144867/1000000)⟩, ⟨areaIndex (5,8,9),true,(169299/1000000)⟩, ⟨areaIndex (3,4,8),true,(73953/500000)⟩,
   ⟨areaIndex (1,5,8),true,(146229/1000000)⟩, ⟨areaIndex (0,1,8),true,(31089/250000)⟩, ⟨areaIndex (1,2,7),true,(27373/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[35, 152, 7],⟨areaIndex (0,5,9),true,(357483/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 148, 137],⟨areaIndex (1,2,3),true,(64573/200000)⟩⟩,
   .regular ⟨.polynomial 37,[147, 11, 22],⟨areaIndex (1,4,5),true,(72557/200000)⟩⟩, .regular ⟨.polynomial 38,[139, 136, 9],⟨areaIndex (2,3,4),true,(330867/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 135, 24],⟨areaIndex (2,4,5),true,(14359/40000)⟩⟩, .regular ⟨.polynomial 39,[136, 19, 128],⟨areaIndex (2,5,7),true,(310189/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 45, 128],⟨areaIndex (2,8,9),true,(319281/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 159, 9, 169, 123],⟨areaIndex (0,1,8),true,(125889/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 2, 45, 144, 85],⟨areaIndex (0,2,7),true,(52901/200000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 31, 145, 86],⟨areaIndex (1,2,7),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 7,[146, 140, 145, 4, 87],⟨areaIndex (2,7,9),true,(20593/200000)⟩⟩, .regular ⟨.polynomial 42,[9, 139, 159, 7, 88],⟨areaIndex (1,3,4),true,(57681/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(57681/200000)⟩, ⟨areaIndex (2,7,9),true,(20593/200000)⟩, ⟨areaIndex (1,2,7),true,(35667/250000)⟩,
   ⟨areaIndex (0,2,7),true,(52901/200000)⟩, ⟨areaIndex (0,1,8),true,(125889/1000000)⟩, ⟨areaIndex (2,8,9),true,(319281/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(310189/1000000)⟩, ⟨areaIndex (2,4,5),true,(14359/40000)⟩, ⟨areaIndex (2,3,4),true,(330867/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(72557/200000)⟩, ⟨areaIndex (1,2,3),true,(64573/200000)⟩, ⟨areaIndex (0,5,9),true,(357483/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[179, 142, 11, 34, 122],⟨areaIndex (0,2,5),true,(45541/250000)⟩⟩, .regular ⟨.polynomial 57,[175, 6, 165, 32, 28],⟨areaIndex (3,8,9),true,(161059/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 137, 168, 145, 121],⟨areaIndex (0,5,8),true,(24961/250000)⟩⟩, .regular ⟨.polynomial 58,[11, 0, 143, 49, 10, 177, 92],⟨areaIndex (0,4,8),true,(9321/100000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 170, 10, 178, 152, 1, 40],⟨areaIndex (0,2,8),true,(10371/50000)⟩⟩, .regular ⟨.polynomial 15,[21, 170, 11, 17, 153, 16, 134],⟨areaIndex (3,5,7),true,(37329/125000)⟩⟩,
   .regular ⟨.polynomial 46,[141, 153, 140, 22, 25, 154, 84],⟨areaIndex (5,7,9),true,(160889/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 150, 27, 41, 164, 23, 40],⟨areaIndex (1,3,8),true,(209327/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 40, 24, 165, 42, 28, 134],⟨areaIndex (2,4,8),true,(156093/1000000)⟩⟩, .regular ⟨.polynomial 18,[26, 144, 157, 6, 22, 152, 48],⟨areaIndex (3,5,8),true,(5717/25000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 184, 2],⟨areaIndex (0,1,3),true,(53527/125000)⟩⟩, .regular ⟨.polynomial 50,[141, 24, 159],⟨areaIndex (0,2,7),false,(228101/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(228101/500000)⟩, ⟨areaIndex (0,1,3),true,(53527/125000)⟩, ⟨areaIndex (3,5,8),true,(5717/25000)⟩,
   ⟨areaIndex (2,4,8),true,(156093/1000000)⟩, ⟨areaIndex (1,3,8),true,(209327/1000000)⟩, ⟨areaIndex (5,7,9),true,(160889/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(37329/125000)⟩, ⟨areaIndex (0,2,8),true,(10371/50000)⟩, ⟨areaIndex (0,4,8),true,(9321/100000)⟩,
   ⟨areaIndex (0,5,8),true,(24961/250000)⟩, ⟨areaIndex (3,8,9),true,(161059/1000000)⟩, ⟨areaIndex (0,2,5),true,(45541/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 59,[142, 7, 186],⟨areaIndex (2,3,8),false,(14189/25000)⟩⟩, .regular ⟨.polynomial 22,[187, 177, 11],⟨areaIndex (0,3,9),true,(347059/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 178, 33],⟨areaIndex (0,5,9),true,(362143/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 174, 163],⟨areaIndex (1,2,3),true,(82167/250000)⟩⟩,
   .regular ⟨.polynomial 25,[105, 164, 22],⟨areaIndex (3,5,7),false,(503811/1000000)⟩⟩, .support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [2, 145] ⟨areaIndex (0,3,5),true,(3131/20000)⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(82167/250000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (2,4,5),false,(669133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[153, 12, 194, 24, 192, 29, 160],⟨areaIndex (4,5,8),true,(125953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[153, 178, 17, 25, 38, 5, 29],⟨areaIndex (2,3,8),true,(386411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[154, 179, 18, 26, 35, 181, 40],⟨areaIndex (3,7,8),true,(27181/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[153, 171, 36, 26, 22, 112],⟨areaIndex (2,5,7),false,(457193/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(457193/1000000)⟩, ⟨areaIndex (3,7,8),true,(27181/200000)⟩, ⟨areaIndex (2,3,8),true,(386411/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(125953/1000000)⟩, ⟨areaIndex (2,4,5),false,(669133/1000000)⟩, ⟨areaIndex (1,2,5),true,(82167/250000)⟩,
   ⟨areaIndex (0,3,5),true,(3131/20000)⟩, ⟨areaIndex (3,5,7),false,(503811/1000000)⟩, ⟨areaIndex (1,2,3),true,(82167/250000)⟩,
   ⟨areaIndex (0,5,9),true,(362143/1000000)⟩, ⟨areaIndex (0,3,9),true,(347059/1000000)⟩, ⟨areaIndex (2,3,8),false,(14189/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[154, 2, 198, 19, 154],⟨areaIndex (0,2,8),false,(388569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[155, 3, 199, 20, 11, 172],⟨areaIndex (3,8,9),true,(164469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[50, 3, 192, 200, 14, 174],⟨areaIndex (2,7,8),false,(259313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[155, 1, 191, 201, 16, 41],⟨areaIndex (0,1,8),true,(2024/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[152, 7, 49, 185, 30, 173, 34],⟨areaIndex (2,7,8),true,(127673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[118, 23, 35, 177, 209, 18, 208],⟨areaIndex (0,1,7),true,(103821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[119, 24, 36, 178, 160, 12],⟨areaIndex (0,3,7),false,(93217/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[120, 25, 37, 179, 15, 12],⟨areaIndex (1,2,7),true,(73051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[121, 22, 175, 10, 13, 192],⟨areaIndex (1,5,8),true,(77313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 168, 4, 176, 41, 173, 51],⟨areaIndex (3,4,8),true,(2374/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 169, 5, 177, 176, 27],⟨areaIndex (5,8,9),true,(173897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[112, 169, 36, 6, 43, 1, 173],⟨areaIndex (3,4,7),true,(18369/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(18369/125000)⟩, ⟨areaIndex (5,8,9),true,(173897/1000000)⟩, ⟨areaIndex (3,4,8),true,(2374/15625)⟩,
   ⟨areaIndex (1,5,8),true,(77313/500000)⟩, ⟨areaIndex (1,2,7),true,(73051/500000)⟩, ⟨areaIndex (0,3,7),false,(93217/200000)⟩,
   ⟨areaIndex (0,1,7),true,(103821/500000)⟩, ⟨areaIndex (2,7,8),true,(127673/1000000)⟩, ⟨areaIndex (0,1,8),true,(2024/15625)⟩,
   ⟨areaIndex (2,7,8),false,(259313/1000000)⟩, ⟨areaIndex (3,8,9),true,(164469/1000000)⟩, ⟨areaIndex (0,2,8),false,(388569/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[202, 7],⟨areaIndex (0,2,3),true,(727523/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 172],⟨areaIndex (2,3,5),true,(147151/200000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 212, 30],⟨areaIndex (0,1,3),true,(431863/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 204, 191],⟨areaIndex (0,1,9),true,(196821/500000)⟩⟩,
   .regular ⟨.polynomial 34,[214, 206, 17],⟨areaIndex (0,3,7),true,(64381/200000)⟩⟩, .regular ⟨.polynomial 2,[215, 205, 15],⟨areaIndex (0,3,9),true,(350469/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 206, 7],⟨areaIndex (0,5,9),true,(366741/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 202, 191],⟨areaIndex (1,2,3),true,(166051/500000)⟩⟩,
   .regular ⟨.polynomial 37,[201, 11, 23],⟨areaIndex (1,4,5),true,(373579/1000000)⟩⟩, .regular ⟨.polynomial 38,[193, 190, 9],⟨areaIndex (2,3,4),true,(41619/125000)⟩⟩,
   .regular ⟨.polynomial 54,[37, 189, 25],⟨areaIndex (2,4,5),true,(187523/500000)⟩⟩, .regular ⟨.polynomial 39,[190, 18, 182],⟨areaIndex (2,5,7),true,(313673/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(313673/1000000)⟩, ⟨areaIndex (2,4,5),true,(187523/500000)⟩, ⟨areaIndex (2,3,4),true,(41619/125000)⟩,
   ⟨areaIndex (1,4,5),true,(373579/1000000)⟩, ⟨areaIndex (1,2,3),true,(166051/500000)⟩, ⟨areaIndex (0,5,9),true,(366741/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(350469/1000000)⟩, ⟨areaIndex (0,3,7),true,(64381/200000)⟩, ⟨areaIndex (0,1,9),true,(196821/500000)⟩,
   ⟨areaIndex (0,1,3),true,(431863/1000000)⟩, ⟨areaIndex (2,3,5),true,(147151/200000)⟩, ⟨areaIndex (0,2,3),true,(727523/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[19, 49, 182],⟨areaIndex (2,8,9),true,(161819/500000)⟩⟩, .regular ⟨.polynomial 56,[10, 213, 9, 223, 177],⟨areaIndex (0,1,8),true,(13219/100000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 2, 49, 198, 139],⟨areaIndex (0,2,7),true,(270281/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 32, 199, 140],⟨areaIndex (1,2,7),true,(18569/125000)⟩⟩,
   .regular ⟨.polynomial 7,[200, 194, 199, 4, 141],⟨areaIndex (2,7,9),true,(51661/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 193, 213, 7, 142],⟨areaIndex (1,3,4),true,(290961/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[233, 196, 11, 35, 176],⟨areaIndex (0,2,5),true,(190497/1000000)⟩⟩, .regular ⟨.polynomial 57,[229, 6, 219, 33, 30],⟨areaIndex (3,8,9),true,(84971/500000)⟩⟩,
   .regular ⟨.polynomial 45,[51, 191, 222, 199, 29],⟨areaIndex (0,5,8),true,(53871/500000)⟩⟩, .regular ⟨.polynomial 58,[11, 0, 197, 52, 10, 231, 146],⟨areaIndex (0,4,8),true,(49637/500000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 224, 10, 232, 206, 1, 41],⟨areaIndex (0,2,8),true,(42721/200000)⟩⟩, .regular ⟨.polynomial 15,[21, 224, 11, 17, 207, 16, 188],⟨areaIndex (3,5,7),true,(61229/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(61229/200000)⟩, ⟨areaIndex (0,2,8),true,(42721/200000)⟩, ⟨areaIndex (0,4,8),true,(49637/500000)⟩,
   ⟨areaIndex (0,5,8),true,(53871/500000)⟩, ⟨areaIndex (3,8,9),true,(84971/500000)⟩, ⟨areaIndex (0,2,5),true,(190497/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(290961/1000000)⟩, ⟨areaIndex (2,7,9),true,(51661/500000)⟩, ⟨areaIndex (1,2,7),true,(18569/125000)⟩,
   ⟨areaIndex (0,2,7),true,(270281/1000000)⟩, ⟨areaIndex (0,1,8),true,(13219/100000)⟩, ⟨areaIndex (2,8,9),true,(161819/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[195, 207, 194, 22, 25, 208, 47],⟨areaIndex (5,7,9),true,(164293/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 204, 27, 42, 218, 23, 41],⟨areaIndex (1,3,8),true,(217327/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 41, 24, 219, 43, 28, 188],⟨areaIndex (2,4,8),true,(161793/1000000)⟩⟩, .regular ⟨.polynomial 18,[26, 198, 211, 6, 22, 206, 51],⟨areaIndex (3,5,8),true,(235897/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 238, 2],⟨areaIndex (0,1,3),true,(442517/1000000)⟩⟩, .regular ⟨.polynomial 50,[195, 24, 213],⟨areaIndex (0,2,7),false,(18123/40000)⟩⟩,
   .regular ⟨.polynomial 59,[196, 7, 240],⟨areaIndex (2,3,8),false,(4491/8000)⟩⟩, .regular ⟨.polynomial 22,[241, 231, 11],⟨areaIndex (0,3,9),true,(177971/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 232, 33],⟨areaIndex (0,5,9),true,(374639/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 228, 217],⟨areaIndex (1,2,3),true,(41819/125000)⟩⟩,
   .regular ⟨.polynomial 25,[159, 218, 22],⟨areaIndex (3,5,7),false,(500327/1000000)⟩⟩, .support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [2, 199] ⟨areaIndex (0,3,5),true,(5061/31250)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5061/31250)⟩, ⟨areaIndex (3,5,7),false,(500327/1000000)⟩, ⟨areaIndex (1,2,3),true,(41819/125000)⟩,
   ⟨areaIndex (0,5,9),true,(374639/1000000)⟩, ⟨areaIndex (0,3,9),true,(177971/500000)⟩, ⟨areaIndex (2,3,8),false,(4491/8000)⟩,
   ⟨areaIndex (0,2,7),false,(18123/40000)⟩, ⟨areaIndex (0,1,3),true,(442517/1000000)⟩, ⟨areaIndex (3,5,8),true,(235897/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(161793/1000000)⟩, ⟨areaIndex (1,3,8),true,(217327/1000000)⟩, ⟨areaIndex (5,7,9),true,(164293/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(41819/125000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (2,4,5),false,(83381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[207, 12, 248, 24, 246, 29, 214],⟨areaIndex (4,5,8),true,(127271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[207, 232, 17, 25, 38, 5, 29],⟨areaIndex (2,3,8),true,(78079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[208, 233, 18, 26, 35, 235, 40],⟨areaIndex (3,7,8),true,(137297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[207, 225, 36, 26, 22, 166],⟨areaIndex (2,5,7),false,(56629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[208, 2, 252, 19, 208],⟨areaIndex (0,2,8),false,(76917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[209, 3, 253, 20, 11, 226],⟨areaIndex (3,8,9),true,(85029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[49, 3, 246, 254, 14, 228],⟨areaIndex (2,7,8),false,(253711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[209, 1, 245, 255, 16, 41],⟨areaIndex (0,1,8),true,(16737/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[206, 7, 49, 239, 30, 227, 34],⟨areaIndex (2,7,8),true,(25833/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[172, 23, 35, 231, 263, 18, 262],⟨areaIndex (0,1,7),true,(1711/8000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1711/8000)⟩, ⟨areaIndex (2,7,8),true,(25833/200000)⟩, ⟨areaIndex (0,1,8),true,(16737/125000)⟩,
   ⟨areaIndex (2,7,8),false,(253711/1000000)⟩, ⟨areaIndex (3,8,9),true,(85029/500000)⟩, ⟨areaIndex (0,2,8),false,(76917/200000)⟩,
   ⟨areaIndex (2,5,7),false,(56629/125000)⟩, ⟨areaIndex (3,7,8),true,(137297/1000000)⟩, ⟨areaIndex (2,3,8),true,(78079/200000)⟩,
   ⟨areaIndex (4,5,8),true,(127271/1000000)⟩, ⟨areaIndex (2,4,5),false,(83381/125000)⟩, ⟨areaIndex (1,2,5),true,(41819/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[173, 24, 36, 232, 214, 12],⟨areaIndex (0,3,7),false,(462197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[174, 25, 37, 233, 15, 12],⟨areaIndex (1,2,7),true,(150003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[175, 22, 229, 10, 13, 246],⟨areaIndex (1,5,8),true,(158771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 222, 4, 230, 41, 227, 51],⟨areaIndex (3,4,8),true,(153333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 223, 5, 231, 230, 27],⟨areaIndex (5,8,9),true,(176193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[166, 223, 36, 6, 43, 1, 227],⟨areaIndex (3,4,7),true,(147639/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[256, 7],⟨areaIndex (0,2,3),true,(145803/200000)⟩⟩, .regular ⟨.polynomial 32,[14, 226],⟨areaIndex (2,3,5),true,(737147/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 266, 30],⟨areaIndex (0,1,3),true,(444223/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 258, 245],⟨areaIndex (0,1,9),true,(3199/8000)⟩⟩,
   .regular ⟨.polynomial 34,[268, 260, 17],⟨areaIndex (0,3,7),true,(323297/1000000)⟩⟩, .regular ⟨.polynomial 2,[269, 259, 15],⟨areaIndex (0,3,9),true,(178029/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(178029/500000)⟩, ⟨areaIndex (0,3,7),true,(323297/1000000)⟩, ⟨areaIndex (0,1,9),true,(3199/8000)⟩,
   ⟨areaIndex (0,1,3),true,(444223/1000000)⟩, ⟨areaIndex (2,3,5),true,(737147/1000000)⟩, ⟨areaIndex (0,2,3),true,(145803/200000)⟩,
   ⟨areaIndex (3,4,7),true,(147639/1000000)⟩, ⟨areaIndex (5,8,9),true,(176193/1000000)⟩, ⟨areaIndex (3,4,8),true,(153333/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(158771/1000000)⟩, ⟨areaIndex (1,2,7),true,(150003/1000000)⟩, ⟨areaIndex (0,3,7),false,(462197/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[39, 260, 7],⟨areaIndex (0,5,9),true,(75387/200000)⟩⟩, .regular ⟨.polynomial 36,[11, 256, 245],⟨areaIndex (1,2,3),true,(336003/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[255, 11, 23],⟨areaIndex (1,4,5),true,(189521/500000)⟩⟩, .regular ⟨.polynomial 38,[247, 244, 9],⟨areaIndex (2,3,4),true,(333639/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[37, 243, 25],⟨areaIndex (2,4,5),true,(23879/62500)⟩⟩, .regular ⟨.polynomial 39,[244, 18, 236],⟨areaIndex (2,5,7),true,(63033/200000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 49, 236],⟨areaIndex (2,8,9),true,(325487/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 267, 9, 277, 231],⟨areaIndex (0,1,8),true,(135167/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 2, 49, 252, 193],⟨areaIndex (0,2,7),true,(272851/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 32, 253, 194],⟨areaIndex (1,2,7),true,(75529/500000)⟩⟩,
   .regular ⟨.polynomial 7,[254, 248, 253, 4, 195],⟨areaIndex (2,7,9),true,(4139/40000)⟩⟩, .regular ⟨.polynomial 42,[9, 247, 267, 7, 196],⟨areaIndex (1,3,4),true,(291891/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(291891/1000000)⟩, ⟨areaIndex (2,7,9),true,(4139/40000)⟩, ⟨areaIndex (1,2,7),true,(75529/500000)⟩,
   ⟨areaIndex (0,2,7),true,(272851/1000000)⟩, ⟨areaIndex (0,1,8),true,(135167/1000000)⟩, ⟨areaIndex (2,8,9),true,(325487/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(63033/200000)⟩, ⟨areaIndex (2,4,5),true,(23879/62500)⟩, ⟨areaIndex (2,3,4),true,(333639/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(189521/500000)⟩, ⟨areaIndex (1,2,3),true,(336003/1000000)⟩, ⟨areaIndex (0,5,9),true,(75387/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[287, 250, 11, 35, 230],⟨areaIndex (0,2,5),true,(196229/1000000)⟩⟩, .regular ⟨.polynomial 57,[283, 6, 273, 33, 30],⟨areaIndex (3,8,9),true,(173113/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[51, 245, 276, 253, 29],⟨areaIndex (0,5,8),true,(28097/250000)⟩⟩, .regular ⟨.polynomial 58,[11, 0, 251, 52, 10, 285, 200],⟨areaIndex (0,4,8),true,(102419/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 278, 10, 286, 260, 1, 41],⟨areaIndex (0,2,8),true,(54123/250000)⟩⟩, .regular ⟨.polynomial 15,[21, 278, 11, 17, 261, 16, 242],⟨areaIndex (3,5,7),true,(310989/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[249, 261, 248, 22, 25, 262, 47],⟨areaIndex (5,7,9),true,(83357/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 258, 27, 42, 272, 23, 41],⟨areaIndex (1,3,8),true,(220371/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 41, 24, 273, 43, 28, 242],⟨areaIndex (2,4,8),true,(82121/500000)⟩⟩, .regular ⟨.polynomial 18,[26, 252, 265, 6, 22, 260, 51],⟨areaIndex (3,5,8),true,(239071/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 292, 2],⟨areaIndex (0,1,3),true,(224269/500000)⟩⟩, .regular ⟨.polynomial 50,[249, 24, 267],⟨areaIndex (0,2,7),false,(451683/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(451683/1000000)⟩, ⟨areaIndex (0,1,3),true,(224269/500000)⟩, ⟨areaIndex (3,5,8),true,(239071/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(82121/500000)⟩, ⟨areaIndex (1,3,8),true,(220371/1000000)⟩, ⟨areaIndex (5,7,9),true,(83357/500000)⟩,
   ⟨areaIndex (3,5,7),true,(310989/1000000)⟩, ⟨areaIndex (0,2,8),true,(54123/250000)⟩, ⟨areaIndex (0,4,8),true,(102419/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28097/250000)⟩, ⟨areaIndex (3,8,9),true,(173113/1000000)⟩, ⟨areaIndex (0,2,5),true,(196229/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 59,[250, 7, 294],⟨areaIndex (2,3,8),false,(69811/125000)⟩⟩, .regular ⟨.polynomial 22,[295, 285, 11],⟨areaIndex (0,3,9),true,(359113/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 286, 33],⟨areaIndex (0,5,9),true,(381581/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 282, 271],⟨areaIndex (1,2,3),true,(168529/500000)⟩⟩,
   .regular ⟨.polynomial 25,[213, 272, 22],⟨areaIndex (3,5,7),false,(99767/200000)⟩⟩, .support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [2, 253] ⟨areaIndex (0,3,5),true,(164953/1000000)⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(168529/500000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (2,4,5),false,(666361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[261, 12, 302, 24, 300, 29, 268],⟨areaIndex (4,5,8),true,(127939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[261, 286, 17, 25, 38, 5, 29],⟨areaIndex (2,3,8),true,(391497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[262, 287, 18, 26, 35, 289, 40],⟨areaIndex (3,7,8),true,(68947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[261, 279, 36, 26, 22, 220],⟨areaIndex (2,5,7),false,(112741/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(112741/250000)⟩, ⟨areaIndex (3,7,8),true,(68947/500000)⟩, ⟨areaIndex (2,3,8),true,(391497/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(127939/1000000)⟩, ⟨areaIndex (2,4,5),false,(666361/1000000)⟩, ⟨areaIndex (1,2,5),true,(168529/500000)⟩,
   ⟨areaIndex (0,3,5),true,(164953/1000000)⟩, ⟨areaIndex (3,5,7),false,(99767/200000)⟩, ⟨areaIndex (1,2,3),true,(168529/500000)⟩,
   ⟨areaIndex (0,5,9),true,(381581/1000000)⟩, ⟨areaIndex (0,3,9),true,(359113/1000000)⟩, ⟨areaIndex (2,3,8),false,(69811/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[262, 2, 306, 19, 262],⟨areaIndex (0,2,8),false,(383483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[48, 2, 299, 307, 13, 281],⟨areaIndex (2,7,8),false,(125601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[262, 24, 298, 308, 15, 40],⟨areaIndex (0,1,8),true,(67929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[259, 6, 48, 292, 29, 280, 33],⟨areaIndex (2,7,8),true,(16227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[225, 22, 34, 284, 316, 17, 315],⟨areaIndex (0,1,7),true,(108271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[226, 23, 35, 285, 267, 11],⟨areaIndex (0,3,7),false,(460461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[227, 24, 36, 286, 14, 11],⟨areaIndex (1,2,7),true,(151681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[228, 21, 282, 9, 12, 299],⟨areaIndex (1,5,8),true,(80301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 275, 4, 283, 40, 280, 50],⟨areaIndex (3,4,8),true,(153893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 276, 5, 284, 283, 26],⟨areaIndex (5,8,9),true,(71/400)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[219, 276, 35, 6, 42, 1, 280],⟨areaIndex (3,4,7),true,(14789/100000)⟩⟩, .regular ⟨.polynomial 0,[309, 7],⟨areaIndex (0,2,3),true,(364833/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(364833/500000)⟩, ⟨areaIndex (3,4,7),true,(14789/100000)⟩, ⟨areaIndex (5,8,9),true,(71/400)⟩,
   ⟨areaIndex (3,4,8),true,(153893/1000000)⟩, ⟨areaIndex (1,5,8),true,(80301/500000)⟩, ⟨areaIndex (1,2,7),true,(151681/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(460461/1000000)⟩, ⟨areaIndex (0,1,7),true,(108271/500000)⟩, ⟨areaIndex (2,7,8),true,(16227/125000)⟩,
   ⟨areaIndex (0,1,8),true,(67929/500000)⟩, ⟨areaIndex (2,7,8),false,(125601/500000)⟩, ⟨areaIndex (0,2,8),false,(383483/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[13, 279],⟨areaIndex (2,3,5),true,(46109/62500)⟩⟩, .regular ⟨.polynomial 52,[10, 319, 29],⟨areaIndex (0,1,3),true,(449229/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 311, 298],⟨areaIndex (0,1,9),true,(201271/500000)⟩⟩, .regular ⟨.polynomial 34,[321, 313, 16],⟨areaIndex (0,3,7),true,(161947/500000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 312, 6],⟨areaIndex (0,5,9),true,(47861/125000)⟩⟩, .regular ⟨.polynomial 36,[10, 308, 297],⟨areaIndex (1,2,3),true,(337681/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[307, 10, 21],⟨areaIndex (1,4,5),true,(381541/1000000)⟩⟩, .regular ⟨.polynomial 38,[299, 296, 8],⟨areaIndex (2,3,4),true,(33389/100000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 295, 23],⟨areaIndex (2,4,5),true,(385181/1000000)⟩⟩, .regular ⟨.polynomial 39,[296, 17, 288],⟨areaIndex (2,5,7),true,(39477/125000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 47, 288],⟨areaIndex (2,8,9),true,(326291/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 319, 8, 329, 283],⟨areaIndex (0,1,8),true,(34099/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(34099/250000)⟩, ⟨areaIndex (2,8,9),true,(326291/1000000)⟩, ⟨areaIndex (2,5,7),true,(39477/125000)⟩,
   ⟨areaIndex (2,4,5),true,(385181/1000000)⟩, ⟨areaIndex (2,3,4),true,(33389/100000)⟩, ⟨areaIndex (1,4,5),true,(381541/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(337681/1000000)⟩, ⟨areaIndex (0,5,9),true,(47861/125000)⟩, ⟨areaIndex (0,3,7),true,(161947/500000)⟩,
   ⟨areaIndex (0,1,9),true,(201271/500000)⟩, ⟨areaIndex (0,1,3),true,(449229/1000000)⟩, ⟨areaIndex (2,3,5),true,(46109/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 6,[12, 2, 47, 304, 245],⟨areaIndex (0,2,7),true,(274189/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 30, 305, 246],⟨areaIndex (1,2,7),true,(7607/50000)⟩⟩,
   .regular ⟨.polynomial 7,[306, 300, 305, 4, 247],⟨areaIndex (2,7,9),true,(51771/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 299, 319, 7, 248],⟨areaIndex (1,3,4),true,(292257/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[339, 302, 11, 33, 282],⟨areaIndex (0,2,5),true,(99633/500000)⟩⟩, .regular ⟨.polynomial 57,[335, 6, 325, 31, 28],⟨areaIndex (3,8,9),true,(174073/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 297, 328, 305, 28],⟨areaIndex (0,5,8),true,(5729/50000)⟩⟩, .regular ⟨.polynomial 58,[11, 0, 303, 50, 10, 337, 252],⟨areaIndex (0,4,8),true,(1623/15625)⟩⟩,
   .regular ⟨.polynomial 13,[19, 330, 10, 338, 312, 1, 39],⟨areaIndex (0,2,8),true,(217781/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 330, 11, 43, 313, 16, 294],⟨areaIndex (3,5,7),true,(313591/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[301, 313, 300, 21, 24, 314, 45],⟨areaIndex (5,7,9),true,(167893/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 310, 26, 40, 324, 22, 39],⟨areaIndex (1,3,8),true,(221593/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(221593/1000000)⟩, ⟨areaIndex (5,7,9),true,(167893/1000000)⟩, ⟨areaIndex (3,5,7),true,(313591/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(217781/1000000)⟩, ⟨areaIndex (0,4,8),true,(1623/15625)⟩, ⟨areaIndex (0,5,8),true,(5729/50000)⟩,
   ⟨areaIndex (3,8,9),true,(174073/1000000)⟩, ⟨areaIndex (0,2,5),true,(99633/500000)⟩, ⟨areaIndex (1,3,4),true,(292257/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(51771/500000)⟩, ⟨areaIndex (1,2,7),true,(7607/50000)⟩, ⟨areaIndex (0,2,7),true,(274189/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[18, 39, 23, 325, 41, 27, 294],⟨areaIndex (2,4,8),true,(165321/1000000)⟩⟩, .regular ⟨.polynomial 18,[25, 304, 317, 6, 21, 312, 49],⟨areaIndex (3,5,8),true,(60129/250000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 344, 2],⟨areaIndex (0,1,3),true,(450989/1000000)⟩⟩, .regular ⟨.polynomial 50,[301, 23, 319],⟨areaIndex (0,2,7),false,(225543/500000)⟩⟩,
   .regular ⟨.polynomial 59,[302, 7, 346],⟨areaIndex (2,3,8),false,(557199/1000000)⟩⟩, .regular ⟨.polynomial 22,[347, 337, 11],⟨areaIndex (0,3,9),true,(360073/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 338, 32],⟨areaIndex (0,5,9),true,(9627/25000)⟩⟩, .regular ⟨.polynomial 51,[17, 334, 323],⟨areaIndex (1,2,3),true,(16907/50000)⟩⟩,
   .regular ⟨.polynomial 25,[265, 324, 22],⟨areaIndex (3,5,7),false,(62273/125000)⟩⟩, .support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [2, 305] ⟨areaIndex (0,3,5),true,(33293/200000)⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(16907/50000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (2,4,5),false,(66611/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(66611/100000)⟩, ⟨areaIndex (1,2,5),true,(16907/50000)⟩, ⟨areaIndex (0,3,5),true,(33293/200000)⟩,
   ⟨areaIndex (3,5,7),false,(62273/125000)⟩, ⟨areaIndex (1,2,3),true,(16907/50000)⟩, ⟨areaIndex (0,5,9),true,(9627/25000)⟩,
   ⟨areaIndex (0,3,9),true,(360073/1000000)⟩, ⟨areaIndex (2,3,8),false,(557199/1000000)⟩, ⟨areaIndex (0,2,7),false,(225543/500000)⟩,
   ⟨areaIndex (0,1,3),true,(450989/1000000)⟩, ⟨areaIndex (3,5,8),true,(60129/250000)⟩, ⟨areaIndex (2,4,8),true,(165321/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[313, 12, 354, 24, 352, 29, 320],⟨areaIndex (4,5,8),true,(32061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[313, 338, 17, 25, 37, 5, 29],⟨areaIndex (2,3,8),true,(97987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[314, 339, 18, 26, 34, 341, 39],⟨areaIndex (3,7,8),true,(138139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[313, 331, 35, 26, 22, 272],⟨areaIndex (2,5,7),false,(225007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[314, 2, 358, 19, 314],⟨areaIndex (0,2,8),false,(47879/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[47, 2, 351, 359, 13, 333],⟨areaIndex (2,7,8),false,(25009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[314, 24, 350, 360, 15, 39],⟨areaIndex (0,1,8),true,(68339/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[311, 6, 47, 344, 29, 332, 33],⟨areaIndex (2,7,8),true,(1301/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[277, 22, 34, 336, 368, 17, 367],⟨areaIndex (0,1,7),true,(217651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[278, 23, 35, 337, 319, 11],⟨areaIndex (0,3,7),false,(459683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[279, 24, 36, 338, 14, 11],⟨areaIndex (1,2,7),true,(152411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[280, 21, 334, 9, 12, 351],⟨areaIndex (1,5,8),true,(80713/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(80713/500000)⟩, ⟨areaIndex (1,2,7),true,(152411/1000000)⟩, ⟨areaIndex (0,3,7),false,(459683/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(217651/1000000)⟩, ⟨areaIndex (2,7,8),true,(1301/10000)⟩, ⟨areaIndex (0,1,8),true,(68339/500000)⟩,
   ⟨areaIndex (2,7,8),false,(25009/100000)⟩, ⟨areaIndex (0,2,8),false,(47879/125000)⟩, ⟨areaIndex (2,5,7),false,(225007/500000)⟩,
   ⟨areaIndex (3,7,8),true,(138139/1000000)⟩, ⟨areaIndex (2,3,8),true,(97987/250000)⟩, ⟨areaIndex (4,5,8),true,(32061/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 327, 4, 335, 40, 332, 49],⟨areaIndex (3,4,8),true,(1233/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 328, 5, 336, 335, 26],⟨areaIndex (5,8,9),true,(178119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[271, 328, 35, 6, 42, 1, 332],⟨areaIndex (3,4,7),true,(147989/1000000)⟩⟩, .regular ⟨.polynomial 0,[361, 7],⟨areaIndex (0,2,3),true,(14599/20000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 331],⟨areaIndex (2,3,5),true,(737989/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 371, 29],⟨areaIndex (0,1,3),true,(451271/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 363, 350],⟨areaIndex (0,1,9),true,(403651/1000000)⟩⟩, .regular ⟨.polynomial 34,[373, 365, 16],⟨areaIndex (0,3,7),true,(324139/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 364, 6],⟨areaIndex (0,5,9),true,(385699/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 360, 349],⟨areaIndex (1,2,3),true,(338411/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[359, 10, 21],⟨areaIndex (1,4,5),true,(38267/100000)⟩⟩, .regular ⟨.polynomial 38,[351, 348, 8],⟨areaIndex (2,3,4),true,(333989/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(333989/1000000)⟩, ⟨areaIndex (1,4,5),true,(38267/100000)⟩, ⟨areaIndex (1,2,3),true,(338411/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(385699/1000000)⟩, ⟨areaIndex (0,3,7),true,(324139/1000000)⟩, ⟨areaIndex (0,1,9),true,(403651/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(451271/1000000)⟩, ⟨areaIndex (2,3,5),true,(737989/1000000)⟩, ⟨areaIndex (0,2,3),true,(14599/20000)⟩,
   ⟨areaIndex (3,4,7),true,(147989/1000000)⟩, ⟨areaIndex (5,8,9),true,(178119/1000000)⟩, ⟨areaIndex (3,4,8),true,(1233/8000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[35, 347, 23],⟨areaIndex (2,4,5),true,(77313/200000)⟩⟩, .regular ⟨.polynomial 39,[348, 17, 340],⟨areaIndex (2,5,7),true,(3161/10000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 47, 340],⟨areaIndex (2,8,9),true,(163321/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 371, 8, 381, 335],⟨areaIndex (0,1,8),true,(1369/10000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 2, 47, 356, 297],⟨areaIndex (0,2,7),true,(274827/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 30, 357, 298],⟨areaIndex (1,2,7),true,(152611/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[358, 352, 357, 4, 299],⟨areaIndex (2,7,9),true,(103571/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 351, 371, 7, 300],⟨areaIndex (1,3,4),true,(36551/125000)⟩⟩,
   .regular ⟨.polynomial 43,[391, 354, 11, 33, 334],⟨areaIndex (0,2,5),true,(200671/1000000)⟩⟩, .regular ⟨.polynomial 57,[387, 6, 377, 31, 28],⟨areaIndex (3,8,9),true,(174473/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 349, 380, 357, 28],⟨areaIndex (0,5,8),true,(7223/62500)⟩⟩, .regular ⟨.polynomial 58,[11, 0, 355, 50, 10, 389, 304],⟨areaIndex (0,4,8),true,(104523/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(104523/1000000)⟩, ⟨areaIndex (0,5,8),true,(7223/62500)⟩, ⟨areaIndex (3,8,9),true,(174473/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(200671/1000000)⟩, ⟨areaIndex (1,3,4),true,(36551/125000)⟩, ⟨areaIndex (2,7,9),true,(103571/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(152611/1000000)⟩, ⟨areaIndex (0,2,7),true,(274827/1000000)⟩, ⟨areaIndex (0,1,8),true,(1369/10000)⟩,
   ⟨areaIndex (2,8,9),true,(163321/500000)⟩, ⟨areaIndex (2,5,7),true,(3161/10000)⟩, ⟨areaIndex (2,4,5),true,(77313/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[19, 382, 10, 390, 364, 1, 39],⟨areaIndex (0,2,8),true,(218349/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 382, 11, 43, 365, 16, 346],⟨areaIndex (3,5,7),true,(62917/200000)⟩⟩,
   .regular ⟨.polynomial 46,[353, 365, 352, 21, 24, 366, 45],⟨areaIndex (5,7,9),true,(84213/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 362, 26, 40, 376, 22, 39],⟨areaIndex (1,3,8),true,(222099/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 39, 23, 377, 41, 27, 346],⟨areaIndex (2,4,8),true,(16579/100000)⟩⟩, .regular ⟨.polynomial 18,[25, 356, 369, 6, 21, 364, 49],⟨areaIndex (3,5,8),true,(241147/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 396, 2],⟨areaIndex (0,1,3),true,(451999/1000000)⟩⟩, .regular ⟨.polynomial 50,[353, 23, 371],⟨areaIndex (0,2,7),false,(450841/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[354, 7, 398],⟨areaIndex (2,3,8),false,(556631/1000000)⟩⟩, .regular ⟨.polynomial 22,[399, 389, 11],⟨areaIndex (0,3,9),true,(360473/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 390, 32],⟨areaIndex (0,5,9),true,(386687/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 386, 375],⟨areaIndex (1,2,3),true,(338611/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(338611/1000000)⟩, ⟨areaIndex (0,5,9),true,(386687/1000000)⟩, ⟨areaIndex (0,3,9),true,(360473/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(556631/1000000)⟩, ⟨areaIndex (0,2,7),false,(450841/1000000)⟩, ⟨areaIndex (0,1,3),true,(451999/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(241147/1000000)⟩, ⟨areaIndex (2,4,8),true,(16579/100000)⟩, ⟨areaIndex (1,3,8),true,(222099/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(84213/500000)⟩, ⟨areaIndex (3,5,7),true,(62917/200000)⟩, ⟨areaIndex (0,2,8),true,(218349/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[317, 376, 22],⟨areaIndex (3,5,7),false,(4979/10000)⟩⟩, .support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [2, 357] ⟨areaIndex (0,3,5),true,(4179/25000)⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(338611/1000000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (2,4,5),false,(666011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[365, 12, 406, 24, 404, 29, 372],⟨areaIndex (4,5,8),true,(64191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[365, 390, 17, 25, 37, 5, 29],⟨areaIndex (2,3,8),true,(392139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[366, 391, 18, 26, 34, 393, 39],⟨areaIndex (3,7,8),true,(69119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[365, 383, 35, 26, 22, 324],⟨areaIndex (2,5,7),false,(56201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[366, 2, 410, 19, 366],⟨areaIndex (0,2,8),false,(382841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[47, 2, 403, 411, 13, 385],⟨areaIndex (2,7,8),false,(62401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[366, 24, 402, 412, 15, 39],⟨areaIndex (0,1,8),true,(137017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[363, 6, 47, 396, 29, 384, 33],⟨areaIndex (2,7,8),true,(5209/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5209/40000)⟩, ⟨areaIndex (0,1,8),true,(137017/1000000)⟩, ⟨areaIndex (2,7,8),false,(62401/250000)⟩,
   ⟨areaIndex (0,2,8),false,(382841/1000000)⟩, ⟨areaIndex (2,5,7),false,(56201/125000)⟩, ⟨areaIndex (3,7,8),true,(69119/500000)⟩,
   ⟨areaIndex (2,3,8),true,(392139/1000000)⟩, ⟨areaIndex (4,5,8),true,(64191/500000)⟩, ⟨areaIndex (2,4,5),false,(666011/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(338611/1000000)⟩, ⟨areaIndex (0,3,5),true,(4179/25000)⟩, ⟨areaIndex (3,5,7),false,(4979/10000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[329, 22, 34, 388, 420, 17, 419],⟨areaIndex (0,1,7),true,(43623/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[330, 23, 35, 389, 371, 11],⟨areaIndex (0,3,7),false,(22967/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[331, 24, 36, 390, 14, 11],⟨areaIndex (1,2,7),true,(152729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[332, 21, 386, 9, 12, 403],⟨areaIndex (1,5,8),true,(161787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 379, 4, 387, 40, 384, 49],⟨areaIndex (3,4,8),true,(77111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 380, 5, 388, 387, 26],⟨areaIndex (5,8,9),true,(17839/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[323, 380, 35, 6, 42, 1, 384],⟨areaIndex (3,4,7),true,(148029/1000000)⟩⟩, .regular ⟨.polynomial 0,[413, 7],⟨areaIndex (0,2,3),true,(29203/40000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 383],⟨areaIndex (2,3,5),true,(92261/125000)⟩⟩, .regular ⟨.polynomial 52,[10, 423, 29],⟨areaIndex (0,1,3),true,(113029/250000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 415, 402],⟨areaIndex (0,1,9),true,(80823/200000)⟩⟩, .regular ⟨.polynomial 34,[425, 417, 16],⟨areaIndex (0,3,7),true,(162119/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(162119/500000)⟩, ⟨areaIndex (0,1,9),true,(80823/200000)⟩, ⟨areaIndex (0,1,3),true,(113029/250000)⟩,
   ⟨areaIndex (2,3,5),true,(92261/125000)⟩, ⟨areaIndex (0,2,3),true,(29203/40000)⟩, ⟨areaIndex (3,4,7),true,(148029/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(17839/100000)⟩, ⟨areaIndex (3,4,8),true,(77111/500000)⟩, ⟨areaIndex (1,5,8),true,(161787/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(152729/1000000)⟩, ⟨areaIndex (0,3,7),false,(22967/50000)⟩, ⟨areaIndex (0,1,7),true,(43623/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 35,[37, 416, 6],⟨areaIndex (0,5,9),true,(193479/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 412, 401],⟨areaIndex (1,2,3),true,(338729/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[411, 10, 21],⟨areaIndex (1,4,5),true,(383169/1000000)⟩⟩, .regular ⟨.polynomial 38,[403, 400, 8],⟨areaIndex (2,3,4),true,(334029/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 399, 23],⟨areaIndex (2,4,5),true,(96793/250000)⟩⟩, .regular ⟨.polynomial 39,[400, 17, 392],⟨areaIndex (2,5,7),true,(12649/40000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 47, 392],⟨areaIndex (2,8,9),true,(81699/250000)⟩⟩, .regular ⟨.polynomial 56,[9, 423, 8, 433, 387],⟨areaIndex (0,1,8),true,(13711/100000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 2, 47, 408, 349],⟨areaIndex (0,2,7),true,(68779/250000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 30, 409, 350],⟨areaIndex (1,2,7),true,(152817/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[410, 404, 409, 4, 351],⟨areaIndex (2,7,9),true,(3237/31250)⟩⟩, .regular ⟨.polynomial 42,[9, 403, 423, 7, 352],⟨areaIndex (1,3,4),true,(292471/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(292471/1000000)⟩, ⟨areaIndex (2,7,9),true,(3237/31250)⟩, ⟨areaIndex (1,2,7),true,(152817/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(68779/250000)⟩, ⟨areaIndex (0,1,8),true,(13711/100000)⟩, ⟨areaIndex (2,8,9),true,(81699/250000)⟩,
   ⟨areaIndex (2,5,7),true,(12649/40000)⟩, ⟨areaIndex (2,4,5),true,(96793/250000)⟩, ⟨areaIndex (2,3,4),true,(334029/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(383169/1000000)⟩, ⟨areaIndex (1,2,3),true,(338729/1000000)⟩, ⟨areaIndex (0,5,9),true,(193479/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[443, 406, 11, 33, 386],⟨areaIndex (0,2,5),true,(201297/1000000)⟩⟩, .regular ⟨.polynomial 57,[439, 6, 429, 31, 28],⟨areaIndex (3,8,9),true,(43661/250000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 401, 432, 409, 28],⟨areaIndex (0,5,8),true,(23201/200000)⟩⟩, .regular ⟨.polynomial 58,[11, 0, 407, 50, 10, 441, 356],⟨areaIndex (0,4,8),true,(104809/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 434, 10, 442, 416, 1, 39],⟨areaIndex (0,2,8),true,(218597/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 434, 11, 43, 417, 16, 398],⟨areaIndex (3,5,7),true,(157507/500000)⟩⟩,
   .regular ⟨.polynomial 46,[405, 417, 404, 21, 24, 418, 45],⟨areaIndex (5,7,9),true,(8433/50000)⟩⟩, .regular ⟨.polynomial 47,[7, 414, 26, 40, 428, 22, 39],⟨areaIndex (1,3,8),true,(222313/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 39, 23, 429, 41, 27, 398],⟨areaIndex (2,4,8),true,(82997/500000)⟩⟩, .regular ⟨.polynomial 18,[25, 408, 421, 6, 21, 416, 49],⟨areaIndex (3,5,8),true,(120707/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 448, 2],⟨areaIndex (0,1,3),true,(452423/1000000)⟩⟩, .regular ⟨.polynomial 50,[405, 23, 423],⟨areaIndex (0,2,7),false,(225371/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(225371/500000)⟩, ⟨areaIndex (0,1,3),true,(452423/1000000)⟩, ⟨areaIndex (3,5,8),true,(120707/500000)⟩,
   ⟨areaIndex (2,4,8),true,(82997/500000)⟩, ⟨areaIndex (1,3,8),true,(222313/1000000)⟩, ⟨areaIndex (5,7,9),true,(8433/50000)⟩,
   ⟨areaIndex (3,5,7),true,(157507/500000)⟩, ⟨areaIndex (0,2,8),true,(218597/1000000)⟩, ⟨areaIndex (0,4,8),true,(104809/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23201/200000)⟩, ⟨areaIndex (3,8,9),true,(43661/250000)⟩, ⟨areaIndex (0,2,5),true,(201297/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 59,[406, 7, 450],⟨areaIndex (2,3,8),false,(556383/1000000)⟩⟩, .regular ⟨.polynomial 22,[451, 441, 11],⟨areaIndex (0,3,9),true,(90161/250000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 442, 32],⟨areaIndex (0,5,9),true,(77479/200000)⟩⟩, .regular ⟨.polynomial 51,[17, 438, 427],⟨areaIndex (1,2,3),true,(338817/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[369, 428, 22],⟨areaIndex (3,5,7),false,(19911/40000)⟩⟩, .support 28 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [2, 409] ⟨areaIndex (0,3,5),true,(83733/500000)⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(338817/1000000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (2,4,5),false,(665971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[417, 12, 458, 24, 456, 29, 424],⟨areaIndex (4,5,8),true,(128443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[417, 442, 17, 25, 37, 5, 29],⟨areaIndex (2,3,8),true,(19611/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[418, 443, 18, 26, 34, 445, 39],⟨areaIndex (3,7,8),true,(138279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[417, 435, 35, 26, 22, 376],⟨areaIndex (2,5,7),false,(449437/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(449437/1000000)⟩, ⟨areaIndex (3,7,8),true,(138279/1000000)⟩, ⟨areaIndex (2,3,8),true,(19611/50000)⟩,
   ⟨areaIndex (4,5,8),true,(128443/1000000)⟩, ⟨areaIndex (2,4,5),false,(665971/1000000)⟩, ⟨areaIndex (1,2,5),true,(338817/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(83733/500000)⟩, ⟨areaIndex (3,5,7),false,(19911/40000)⟩, ⟨areaIndex (1,2,3),true,(338817/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(77479/200000)⟩, ⟨areaIndex (0,3,9),true,(90161/250000)⟩, ⟨areaIndex (2,3,8),false,(556383/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[418, 2, 462, 19, 418],⟨areaIndex (0,2,8),false,(9569/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[47, 2, 455, 463, 13, 437],⟨areaIndex (2,7,8),false,(49879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[418, 24, 454, 464, 15, 39],⟨areaIndex (0,1,8),true,(137159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[415, 6, 47, 448, 29, 436, 33],⟨areaIndex (2,7,8),true,(130279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[381, 22, 34, 440, 472, 17, 471],⟨areaIndex (0,1,7),true,(27289/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[382, 23, 35, 441, 423, 11],⟨areaIndex (0,3,7),false,(459189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[383, 24, 36, 442, 14, 11],⟨areaIndex (1,2,7),true,(152869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[384, 21, 438, 9, 12, 455],⟨areaIndex (1,5,8),true,(161941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 431, 4, 439, 40, 436, 49],⟨areaIndex (3,4,8),true,(154261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 432, 5, 440, 439, 26],⟨areaIndex (5,8,9),true,(89253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[375, 432, 35, 6, 42, 1, 436],⟨areaIndex (3,4,7),true,(29609/200000)⟩⟩, .regular ⟨.polynomial 0,[465, 7],⟨areaIndex (0,2,3),true,(730129/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(730129/1000000)⟩, ⟨areaIndex (3,4,7),true,(29609/200000)⟩, ⟨areaIndex (5,8,9),true,(89253/500000)⟩,
   ⟨areaIndex (3,4,8),true,(154261/1000000)⟩, ⟨areaIndex (1,5,8),true,(161941/1000000)⟩, ⟨areaIndex (1,2,7),true,(152869/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(459189/1000000)⟩, ⟨areaIndex (0,1,7),true,(27289/125000)⟩, ⟨areaIndex (2,7,8),true,(130279/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(137159/1000000)⟩, ⟨areaIndex (2,7,8),false,(49879/200000)⟩, ⟨areaIndex (0,2,8),false,(9569/25000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 32,[13, 435],⟨areaIndex (2,3,5),true,(738129/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 475, 29],⟨areaIndex (0,1,3),true,(56559/125000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 467, 454],⟨areaIndex (0,1,9),true,(50539/125000)⟩⟩, .regular ⟨.polynomial 34,[477, 469, 16],⟨areaIndex (0,3,7),true,(324279/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 468, 6],⟨areaIndex (0,5,9),true,(387511/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 464, 453],⟨areaIndex (1,2,3),true,(338869/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[463, 10, 21],⟨areaIndex (1,4,5),true,(47923/125000)⟩⟩, .regular ⟨.polynomial 38,[455, 452, 8],⟨areaIndex (2,3,4),true,(66809/200000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 451, 23],⟨areaIndex (2,4,5),true,(387437/1000000)⟩⟩, .regular ⟨.polynomial 39,[452, 17, 444],⟨areaIndex (2,5,7),true,(316279/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 47, 444],⟨areaIndex (2,8,9),true,(326863/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 475, 8, 485, 439],⟨areaIndex (0,1,8),true,(68599/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(68599/500000)⟩, ⟨areaIndex (2,8,9),true,(326863/1000000)⟩, ⟨areaIndex (2,5,7),true,(316279/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(387437/1000000)⟩, ⟨areaIndex (2,3,4),true,(66809/200000)⟩, ⟨areaIndex (1,4,5),true,(47923/125000)⟩,
   ⟨areaIndex (1,2,3),true,(338869/1000000)⟩, ⟨areaIndex (0,5,9),true,(387511/1000000)⟩, ⟨areaIndex (0,3,7),true,(324279/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(50539/125000)⟩, ⟨areaIndex (0,1,3),true,(56559/125000)⟩, ⟨areaIndex (2,3,5),true,(738129/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 6,[12, 2, 47, 460, 401],⟨areaIndex (0,2,7),true,(137621/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 30, 461, 402],⟨areaIndex (1,2,7),true,(152907/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[462, 456, 461, 4, 403],⟨areaIndex (2,7,9),true,(103589/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 455, 475, 7, 404],⟨areaIndex (1,3,4),true,(146249/500000)⟩⟩,
   .regular ⟨.polynomial 43,[495, 458, 11, 33, 438],⟨areaIndex (0,2,5),true,(50393/250000)⟩⟩, .regular ⟨.polynomial 57,[491, 6, 481, 31, 28],⟨areaIndex (3,8,9),true,(174717/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 453, 484, 461, 28],⟨areaIndex (0,5,8),true,(23239/200000)⟩⟩, .regular ⟨.polynomial 58,[11, 0, 459, 50, 10, 493, 408],⟨areaIndex (0,4,8),true,(52467/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 486, 10, 494, 468, 1, 39],⟨areaIndex (0,2,8),true,(43741/200000)⟩⟩, .regular ⟨.polynomial 15,[20, 486, 11, 43, 469, 16, 450],⟨areaIndex (3,5,7),true,(315199/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[457, 469, 456, 21, 24, 470, 45],⟨areaIndex (5,7,9),true,(168761/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 466, 26, 40, 480, 22, 39],⟨areaIndex (1,3,8),true,(222403/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(222403/1000000)⟩, ⟨areaIndex (5,7,9),true,(168761/1000000)⟩, ⟨areaIndex (3,5,7),true,(315199/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(43741/200000)⟩, ⟨areaIndex (0,4,8),true,(52467/500000)⟩, ⟨areaIndex (0,5,8),true,(23239/200000)⟩,
   ⟨areaIndex (3,8,9),true,(174717/1000000)⟩, ⟨areaIndex (0,2,5),true,(50393/250000)⟩, ⟨areaIndex (1,3,4),true,(146249/500000)⟩,
   ⟨areaIndex (2,7,9),true,(103589/1000000)⟩, ⟨areaIndex (1,2,7),true,(152907/1000000)⟩, ⟨areaIndex (0,2,7),true,(137621/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 48,[18, 39, 23, 481, 41, 27, 450],⟨areaIndex (2,4,8),true,(83041/500000)⟩⟩, .regular ⟨.polynomial 18,[25, 460, 473, 6, 21, 468, 49],⟨areaIndex (3,5,8),true,(120763/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 500, 2],⟨areaIndex (0,1,3),true,(452601/1000000)⟩⟩, .regular ⟨.polynomial 50,[457, 23, 475],⟨areaIndex (0,2,7),false,(450701/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[502, 492, 10],⟨areaIndex (0,3,9),true,(360717/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 488, 477],⟨areaIndex (1,2,3),true,(338907/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[419, 478, 20],⟨areaIndex (3,5,7),false,(497721/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 474, 46],⟨areaIndex (2,4,5),true,(15501/40000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(338907/1000000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (3,4,5),false,(261871/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[26],⟨areaIndex (2,4,5),false,(133191/200000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,4),false,(24499/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(24499/40000)⟩, ⟨areaIndex (2,4,5),false,(133191/200000)⟩, ⟨areaIndex (3,4,5),false,(261871/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(338907/1000000)⟩, ⟨areaIndex (2,4,5),true,(15501/40000)⟩, ⟨areaIndex (3,5,7),false,(497721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(338907/1000000)⟩, ⟨areaIndex (0,3,9),true,(360717/1000000)⟩, ⟨areaIndex (0,2,7),false,(450701/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(452601/1000000)⟩, ⟨areaIndex (3,5,8),true,(120763/500000)⟩, ⟨areaIndex (2,4,8),true,(83041/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[469, 12, 510, 24, 508, 29, 476],⟨areaIndex (4,5,8),true,(128469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[469, 494, 17, 25, 37, 7, 29],⟨areaIndex (2,3,8),true,(78451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[470, 495, 18, 26, 34, 497, 39],⟨areaIndex (3,7,8),true,(17287/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[469, 487, 35, 26, 22, 428],⟨areaIndex (2,5,7),false,(89873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[470, 2, 514, 19, 470],⟨areaIndex (0,2,8),false,(15309/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, true⟩,[47, 2, 507, 515, 474, 500],⟨areaIndex (1,3,8),false,(434139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[48, 3, 508, 516, 14, 490],⟨areaIndex (2,7,8),false,(31163/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[471, 25, 507, 517, 16, 40],⟨areaIndex (0,1,8),true,(137219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[468, 7, 48, 501, 30, 489, 34],⟨areaIndex (2,7,8),true,(130303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[434, 23, 35, 493, 525, 18, 524],⟨areaIndex (0,1,7),true,(54599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[435, 24, 36, 494, 16, 13],⟨areaIndex (1,2,7),true,(15293/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[436, 21, 490, 9, 14, 507],⟨areaIndex (1,5,8),true,(162007/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(162007/1000000)⟩, ⟨areaIndex (1,2,7),true,(15293/100000)⟩, ⟨areaIndex (0,1,7),true,(54599/250000)⟩,
   ⟨areaIndex (2,7,8),true,(130303/1000000)⟩, ⟨areaIndex (0,1,8),true,(137219/1000000)⟩, ⟨areaIndex (2,7,8),false,(31163/125000)⟩,
   ⟨areaIndex (1,3,8),false,(434139/1000000)⟩, ⟨areaIndex (0,2,8),false,(15309/40000)⟩, ⟨areaIndex (2,5,7),false,(89873/200000)⟩,
   ⟨areaIndex (3,7,8),true,(17287/125000)⟩, ⟨areaIndex (2,3,8),true,(78451/200000)⟩, ⟨areaIndex (4,5,8),true,(128469/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[437, 22, 491, 10, 12, 14],⟨areaIndex (3,4,8),false,(398047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 484, 4, 492, 41, 489, 50],⟨areaIndex (3,4,8),true,(77139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 485, 5, 493, 492, 27],⟨areaIndex (5,8,9),true,(35711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[428, 485, 36, 6, 43, 1, 489],⟨areaIndex (3,4,7),true,(37013/250000)⟩⟩,
   .regular ⟨.polynomial 0,[518, 7],⟨areaIndex (0,2,3),true,(730153/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 488],⟨areaIndex (2,3,5),true,(369073/500000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 528, 30],⟨areaIndex (0,1,3),true,(226311/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 520, 507],⟨areaIndex (0,1,9),true,(101099/250000)⟩⟩,
   .regular ⟨.polynomial 34,[530, 522, 17],⟨areaIndex (0,3,7),true,(40537/125000)⟩⟩, .regular ⟨.polynomial 35,[38, 521, 6],⟨areaIndex (0,5,9),true,(1551/4000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 517, 506],⟨areaIndex (1,2,3),true,(33893/100000)⟩⟩, .regular ⟨.polynomial 37,[516, 11, 22],⟨areaIndex (1,4,5),true,(95869/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(95869/250000)⟩, ⟨areaIndex (1,2,3),true,(33893/100000)⟩, ⟨areaIndex (0,5,9),true,(1551/4000)⟩,
   ⟨areaIndex (0,3,7),true,(40537/125000)⟩, ⟨areaIndex (0,1,9),true,(101099/250000)⟩, ⟨areaIndex (0,1,3),true,(226311/500000)⟩,
   ⟨areaIndex (2,3,5),true,(369073/500000)⟩, ⟨areaIndex (0,2,3),true,(730153/1000000)⟩, ⟨areaIndex (3,4,7),true,(37013/250000)⟩,
   ⟨areaIndex (5,8,9),true,(35711/200000)⟩, ⟨areaIndex (3,4,8),true,(77139/500000)⟩, ⟨areaIndex (3,4,8),false,(398047/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 38,[508, 505, 8],⟨areaIndex (2,3,4),true,(83513/250000)⟩⟩, .regular ⟨.polynomial 54,[36, 504, 24],⟨areaIndex (2,4,5),true,(387551/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[505, 17, 497],⟨areaIndex (2,5,7),true,(316303/1000000)⟩⟩, .regular ⟨.polynomial 55,[18, 48, 497],⟨areaIndex (2,8,9),true,(81723/250000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 528, 8, 538, 492],⟨areaIndex (0,1,8),true,(34309/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 2, 32, 513, 454],⟨areaIndex (1,2,7),true,(76473/500000)⟩⟩,
   .regular ⟨.polynomial 7,[514, 508, 513, 3, 455],⟨areaIndex (2,7,9),true,(12949/125000)⟩⟩, .regular ⟨.polynomial 42,[8, 507, 527, 6, 456],⟨areaIndex (1,3,4),true,(29251/100000)⟩⟩,
   .regular ⟨.polynomial 57,[542, 4, 532, 30, 27],⟨areaIndex (3,8,9),true,(43687/250000)⟩⟩, .regular ⟨.polynomial 45,[48, 504, 535, 512, 26],⟨areaIndex (0,5,8),true,(116277/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 0, 510, 49, 8, 544, 459],⟨areaIndex (0,4,8),true,(26247/250000)⟩⟩, .regular ⟨.polynomial 13,[17, 537, 8, 545, 519, 1, 40],⟨areaIndex (0,2,8),true,(3418/15625)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(3418/15625)⟩, ⟨areaIndex (0,4,8),true,(26247/250000)⟩, ⟨areaIndex (0,5,8),true,(116277/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(43687/250000)⟩, ⟨areaIndex (1,3,4),true,(29251/100000)⟩, ⟨areaIndex (2,7,9),true,(12949/125000)⟩,
   ⟨areaIndex (1,2,7),true,(76473/500000)⟩, ⟨areaIndex (0,1,8),true,(34309/250000)⟩, ⟨areaIndex (2,8,9),true,(81723/250000)⟩,
   ⟨areaIndex (2,5,7),true,(316303/1000000)⟩, ⟨areaIndex (2,4,5),true,(387551/1000000)⟩, ⟨areaIndex (2,3,4),true,(83513/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 15,[18, 537, 9, 43, 520, 14, 501],⟨areaIndex (3,5,7),true,(315279/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 516, 23, 40, 530, 19, 38],⟨areaIndex (1,3,8),true,(111221/500000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 509, 522, 4, 17, 517, 46],⟨areaIndex (3,5,8),true,(241573/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 549, 1],⟨areaIndex (0,1,3),true,(226339/500000)⟩⟩,
   .regular ⟨.polynomial 22,[550, 540, 7],⟨areaIndex (0,3,9),true,(90187/250000)⟩⟩, .regular ⟨.polynomial 60,[7, 543, 512],⟨areaIndex (0,5,7),true,(302277/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 542, 27],⟨areaIndex (0,5,9),true,(48479/125000)⟩⟩, .regular ⟨.polynomial 51,[13, 538, 527],⟨areaIndex (1,2,3),true,(169473/500000)⟩⟩,
   .regular ⟨.polynomial 61,[38, 537, 31],⟨areaIndex (1,3,4),false,(369593/500000)⟩⟩, .regular ⟨.polynomial 25,[470, 529, 18],⟨areaIndex (3,5,7),false,(497697/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[37, 15, 516],⟨areaIndex (2,8,9),true,(65379/200000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(169473/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(169473/500000)⟩, ⟨areaIndex (2,8,9),true,(65379/200000)⟩, ⟨areaIndex (3,5,7),false,(497697/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(369593/500000)⟩, ⟨areaIndex (1,2,3),true,(169473/500000)⟩, ⟨areaIndex (0,5,9),true,(48479/125000)⟩,
   ⟨areaIndex (0,5,7),true,(302277/1000000)⟩, ⟨areaIndex (0,3,9),true,(90187/250000)⟩, ⟨areaIndex (0,1,3),true,(226339/500000)⟩,
   ⟨areaIndex (3,5,8),true,(241573/1000000)⟩, ⟨areaIndex (1,3,8),true,(111221/500000)⟩, ⟨areaIndex (3,5,7),true,(315279/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 31,[23],⟨areaIndex (2,4,5),false,(166487/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[517, 542, 14, 20, 32, 5, 24],⟨areaIndex (2,3,8),true,(39227/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[475, 13, 23, 534, 566, 10, 565],⟨areaIndex (0,1,7),true,(3413/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[476, 14, 24, 535, 7, 3],⟨areaIndex (1,2,7),true,(38239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[477, 13, 531, 2, 8, 4],⟨areaIndex (1,2,8),true,(36269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[478, 14, 532, 3, 5, 549],⟨areaIndex (1,5,8),true,(32407/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(32407/200000)⟩, ⟨areaIndex (1,2,8),true,(36269/200000)⟩, ⟨areaIndex (1,2,7),true,(38239/250000)⟩,
   ⟨areaIndex (0,1,7),true,(3413/15625)⟩, ⟨areaIndex (2,3,8),true,(39227/100000)⟩, ⟨areaIndex (2,4,5),false,(166487/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(3413/15625)⟩, ⟨areaIndex (0,1,9),true,(101099/250000)⟩,
   ⟨areaIndex (0,2,3),true,(730153/1000000)⟩, ⟨areaIndex (0,2,8),true,(3418/15625)⟩, ⟨areaIndex (0,3,7),true,(40537/125000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(90187/250000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(302277/1000000)⟩, ⟨areaIndex (0,5,9),true,(48479/125000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(169473/500000)⟩,
   ⟨areaIndex (1,2,7),true,(38239/250000)⟩, ⟨areaIndex (1,2,8),true,(36269/200000)⟩, ⟨areaIndex (1,3,4),false,(369593/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(95869/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(32407/200000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(83513/250000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(39227/100000)⟩, ⟨areaIndex (2,4,5),false,(166487/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(316303/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(65379/200000)⟩, ⟨areaIndex (3,5,7),false,(497697/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmppmStage0
