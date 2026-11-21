module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpppStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(87867289251/100000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (1,5,9),false,(388619623/400000000)⟩,
   ⟨areaIndex (1,4,5),false,(762957/1000000)⟩, ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩, ⟨areaIndex (1,2,9),false,(53745680277/100000000000)⟩,
   ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,3,9),false,(580769/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(830120078313/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(86797969569/100000000000)⟩, ⟨areaIndex (0,1,4),false,(25662810941/40000000000)⟩,
   ⟨areaIndex (0,1,3),false,(76137920507/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13997/20000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(13997/20000)⟩, ⟨areaIndex (1,3,4),true,(54114551/200000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(30152764691/200000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 1 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 2 1 3 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 2 1 4 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 8 2 3 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 0 3 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 0 3 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 7 0 2 3 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 3 0 1 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 3 0 4 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 4 1 2 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 0 1 2 3

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 8 0 2 3 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 9 0 1 2 3

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,3,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,3,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,3,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,3,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,5,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,4,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,5,7) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 8 2 3 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 5 1 3 4 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,2,3,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,5,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (2,3,5,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,3,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 43],⟨areaIndex (2,7,8),false,(26813/100000)⟩⟩, .regular ⟨.polynomial 1,[11, 53, 32],⟨areaIndex (0,2,7),false,(24799/50000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 33, 28],⟨areaIndex (3,5,7),false,(585763/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 29, 26],⟨areaIndex (5,7,9),false,(506673/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 57, 63, 61, 16],⟨areaIndex (0,2,5),true,(96129/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 54, 0, 59, 14],⟨areaIndex (0,3,5),true,(11901/125000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 48, 61, 57, 13],⟨areaIndex (0,2,8),true,(4869/31250)⟩⟩, .regular ⟨.polynomial 7,[69, 45, 68, 48, 13],⟨areaIndex (0,1,9),true,(65013/500000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 38, 65, 49, 16],⟨areaIndex (1,2,3),true,(145731/500000)⟩⟩, .regular ⟨.polynomial 9,[71, 33, 4, 50, 17],⟨areaIndex (1,2,5),true,(26329/200000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 36, 5, 41, 11],⟨areaIndex (0,2,7),true,(211499/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 35, 41, 37, 12],⟨areaIndex (2,7,9),true,(94479/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94479/1000000)⟩, ⟨areaIndex (0,2,7),true,(211499/1000000)⟩, ⟨areaIndex (1,2,5),true,(26329/200000)⟩,
   ⟨areaIndex (1,2,3),true,(145731/500000)⟩, ⟨areaIndex (0,1,9),true,(65013/500000)⟩, ⟨areaIndex (0,2,8),true,(4869/31250)⟩,
   ⟨areaIndex (0,3,5),true,(11901/125000)⟩, ⟨areaIndex (0,2,5),true,(96129/1000000)⟩, ⟨areaIndex (5,7,9),false,(506673/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(585763/1000000)⟩, ⟨areaIndex (0,2,7),false,(24799/50000)⟩, ⟨areaIndex (2,7,8),false,(26813/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 43, 64, 44, 22],⟨areaIndex (3,5,7),true,(117579/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 31, 52, 37, 14],⟨areaIndex (1,5,9),true,(519897/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 32, 38, 35, 15],⟨areaIndex (4,5,9),true,(94479/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 3, 49, 41, 11],⟨areaIndex (1,2,7),true,(20647/200000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 29, 38, 30, 15],⟨areaIndex (5,8,9),true,(64513/500000)⟩⟩, .regular ⟨.polynomial 17,[58, 2, 3, 44, 17],⟨areaIndex (1,4,9),true,(195079/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 80, 44, 79, 49, 77, 19],⟨areaIndex (0,1,7),true,(56569/500000)⟩⟩, .regular ⟨.polynomial 19,[59, 12, 39, 81, 56, 76, 28],⟨areaIndex (1,3,8),true,(138953/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 82, 54, 76, 2, 9, 28],⟨areaIndex (1,4,7),true,(109301/1000000)⟩⟩, .regular ⟨.polynomial 21,[53, 64, 47, 72, 52, 65, 18],⟨areaIndex (0,2,8),true,(85087/500000)⟩⟩,
   .regular ⟨.polynomial 22,[74, 59, 65, 62, 73, 1, 33],⟨areaIndex (3,7,8),true,(23877/250000)⟩⟩, .regular ⟨.polynomial 23,[74, 5, 65, 63, 73, 60, 34],⟨areaIndex (3,8,9),true,(53971/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(53971/500000)⟩, ⟨areaIndex (3,7,8),true,(23877/250000)⟩, ⟨areaIndex (0,2,8),true,(85087/500000)⟩,
   ⟨areaIndex (1,4,7),true,(109301/1000000)⟩, ⟨areaIndex (1,3,8),true,(138953/1000000)⟩, ⟨areaIndex (0,1,7),true,(56569/500000)⟩,
   ⟨areaIndex (1,4,9),true,(195079/1000000)⟩, ⟨areaIndex (5,8,9),true,(64513/500000)⟩, ⟨areaIndex (1,2,7),true,(20647/200000)⟩,
   ⟨areaIndex (4,5,9),true,(94479/1000000)⟩, ⟨areaIndex (1,5,9),true,(519897/1000000)⟩, ⟨areaIndex (3,5,7),true,(117579/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[81, 58, 54, 5, 74, 8, 32],⟨areaIndex (1,3,7),true,(149663/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 55, 59, 82, 17, 56, 31],⟨areaIndex (0,7,9),true,(32757/250000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 56, 0, 59, 72, 57, 36],⟨areaIndex (4,7,9),true,(6369/62500)⟩⟩, .regular ⟨.polynomial 27,[11, 46, 15, 67, 61, 60, 32],⟨areaIndex (3,4,7),true,(14213/125000)⟩⟩,
   .regular ⟨.polynomial 28,[90, 48, 19, 75, 85, 65, 40],⟨areaIndex (2,4,8),true,(13173/100000)⟩⟩, .regular ⟨.polynomial 29,[86, 43, 60, 73, 81, 54, 27],⟨areaIndex (3,5,8),true,(199883/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 47, 87, 64, 91, 18, 36],⟨areaIndex (0,7,9),true,(149661/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 65, 70, 19, 21, 48, 37],⟨areaIndex (5,7,9),true,(215659/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 83, 12],⟨areaIndex (0,1,3),true,(324953/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 2, 21],⟨areaIndex (0,2,9),true,(455639/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 77, 11],⟨areaIndex (0,3,7),true,(70377/250000)⟩⟩, .regular ⟨.polynomial 35,[86, 77, 11],⟨areaIndex (0,3,9),true,(146971/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(146971/500000)⟩, ⟨areaIndex (0,3,7),true,(70377/250000)⟩, ⟨areaIndex (0,2,9),true,(455639/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(324953/1000000)⟩, ⟨areaIndex (5,7,9),true,(215659/1000000)⟩, ⟨areaIndex (0,7,9),true,(149661/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(199883/1000000)⟩, ⟨areaIndex (2,4,8),true,(13173/100000)⟩, ⟨areaIndex (3,4,7),true,(14213/125000)⟩,
   ⟨areaIndex (4,7,9),true,(6369/62500)⟩, ⟨areaIndex (0,7,9),true,(32757/250000)⟩, ⟨areaIndex (1,3,7),true,(149663/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[80, 78, 19],⟨areaIndex (0,5,9),true,(157513/500000)⟩⟩, .regular ⟨.polynomial 37,[21, 12, 68],⟨areaIndex (1,2,3),true,(172949/500000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 72, 26],⟨areaIndex (1,2,9),true,(145357/500000)⟩⟩, .regular ⟨.polynomial 39,[70, 67, 11],⟨areaIndex (2,3,4),true,(37463/125000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 65, 56],⟨areaIndex (2,4,5),true,(31773/100000)⟩⟩, .regular ⟨.polynomial 41,[69, 29, 14],⟨areaIndex (2,4,9),true,(289383/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[42, 30, 10],⟨areaIndex (2,5,7),false,(113707/200000)⟩⟩, .support 43 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [88, 0] ⟨areaIndex (0,2,5),true,(24789/200000)⟩,
   .support 44 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [7, 51] ⟨areaIndex (0,3,5),true,(68091/500000)⟩, .regular ⟨.polynomial 45,[7],⟨areaIndex (1,2,5),true,(172949/500000)⟩⟩,
   .regular ⟨.polynomial 46,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 47,[7],⟨areaIndex (2,4,5),false,(87537/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(87537/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(172949/500000)⟩,
   ⟨areaIndex (0,3,5),true,(68091/500000)⟩, ⟨areaIndex (0,2,5),true,(24789/200000)⟩, ⟨areaIndex (2,5,7),false,(113707/200000)⟩,
   ⟨areaIndex (2,4,9),true,(289383/1000000)⟩, ⟨areaIndex (2,4,5),true,(31773/100000)⟩, ⟨areaIndex (2,3,4),true,(37463/125000)⟩,
   ⟨areaIndex (1,2,9),true,(145357/500000)⟩, ⟨areaIndex (1,2,3),true,(172949/500000)⟩, ⟨areaIndex (0,5,9),true,(157513/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[59, 85, 95, 106, 105, 10, 8],⟨areaIndex (2,3,8),true,(90889/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[59, 80, 14, 38, 5, 2],⟨areaIndex (2,5,7),false,(62797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[60, 1, 101, 28, 60],⟨areaIndex (0,2,8),false,(12857/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[61, 2, 102, 29, 15, 81],⟨areaIndex (3,8,9),true,(133083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[62, 3, 103, 30, 101, 11, 73],⟨areaIndex (4,5,8),true,(58539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[60, 1, 95, 104, 110, 19],⟨areaIndex (0,2,8),true,(92047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[59, 42, 88, 38, 21, 111, 18],⟨areaIndex (0,3,7),true,(184309/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[60, 43, 89, 39, 113, 1, 97],⟨areaIndex (0,7,8),true,(54381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[61, 44, 90, 40, 96, 16, 75],⟨areaIndex (3,4,7),true,(79991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[62, 45, 91, 41, 96, 89, 75],⟨areaIndex (3,5,7),true,(60937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[63, 46, 92, 42, 38, 9, 6],⟨areaIndex (3,7,8),true,(34799/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[63, 29, 94, 39, 93, 76, 27],⟨areaIndex (7,8,9),true,(55107/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(55107/500000)⟩, ⟨areaIndex (3,7,8),true,(34799/200000)⟩, ⟨areaIndex (3,5,7),true,(60937/200000)⟩,
   ⟨areaIndex (3,4,7),true,(79991/500000)⟩, ⟨areaIndex (0,7,8),true,(54381/500000)⟩, ⟨areaIndex (0,3,7),true,(184309/500000)⟩,
   ⟨areaIndex (0,2,8),true,(92047/500000)⟩, ⟨areaIndex (4,5,8),true,(58539/500000)⟩, ⟨areaIndex (3,8,9),true,(133083/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(12857/31250)⟩, ⟨areaIndex (2,5,7),false,(62797/125000)⟩, ⟨areaIndex (2,3,8),true,(90889/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[63, 7, 95, 97, 44, 88, 86],⟨areaIndex (2,7,8),true,(58621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[64, 8, 96, 98, 22, 19, 85],⟨areaIndex (2,8,9),true,(338907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 4, 88, 93, 124, 29, 121],⟨areaIndex (0,1,7),true,(3287/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[16, 5, 89, 94, 120, 19],⟨areaIndex (0,2,7),true,(56547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[17, 6, 90, 95, 74, 19],⟨areaIndex (0,3,7),false,(498021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[18, 7, 91, 96, 27, 19],⟨areaIndex (1,2,7),true,(141867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[19, 8, 92, 97, 19],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[20, 37, 92, 18, 21, 106],⟨areaIndex (1,5,8),true,(36997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[20, 15, 93, 39, 130, 128, 127],⟨areaIndex (0,1,8),true,(1177/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[19, 83, 8, 94, 29, 90, 12],⟨areaIndex (3,4,8),true,(8979/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[20, 84, 9, 95, 94, 38],⟨areaIndex (5,8,9),true,(42099/250000)⟩⟩, .regular ⟨.polynomial 0,[15, 10],⟨areaIndex (0,2,3),true,(366427/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(366427/500000)⟩, ⟨areaIndex (5,8,9),true,(42099/250000)⟩, ⟨areaIndex (3,4,8),true,(8979/62500)⟩,
   ⟨areaIndex (0,1,8),true,(1177/10000)⟩, ⟨areaIndex (1,5,8),true,(36997/250000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (1,2,7),true,(141867/1000000)⟩, ⟨areaIndex (0,3,7),false,(498021/1000000)⟩, ⟨areaIndex (0,2,7),true,(56547/250000)⟩,
   ⟨areaIndex (0,1,7),true,(3287/20000)⟩, ⟨areaIndex (2,8,9),true,(338907/1000000)⟩, ⟨areaIndex (2,7,8),true,(58621/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[82, 16],⟨areaIndex (2,7,8),false,(15773/62500)⟩⟩, .regular ⟨.polynomial 48,[14, 87],⟨areaIndex (2,3,5),true,(154769/200000)⟩⟩,
   .regular ⟨.polynomial 49,[88, 14],⟨areaIndex (2,5,9),true,(44379/62500)⟩⟩, .regular ⟨.polynomial 1,[85, 20, 106],⟨areaIndex (0,2,7),false,(203181/500000)⟩⟩,
   .regular ⟨.polynomial 50,[127, 20, 17],⟨areaIndex (0,3,7),true,(375757/1000000)⟩⟩, .regular ⟨.polynomial 51,[128, 119, 25],⟨areaIndex (0,3,9),true,(319083/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[122, 22, 92],⟨areaIndex (0,5,7),true,(147381/500000)⟩⟩, .regular ⟨.polynomial 53,[123, 121, 8],⟨areaIndex (0,5,9),true,(88599/250000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 55, 111],⟨areaIndex (1,2,3),true,(38453/100000)⟩⟩, .regular ⟨.polynomial 55,[118, 13, 28],⟨areaIndex (1,4,5),true,(179033/500000)⟩⟩,
   .regular ⟨.polynomial 56,[113, 110, 25],⟨areaIndex (2,3,4),true,(172991/500000)⟩⟩, .regular ⟨.polynomial 57,[114, 22, 24],⟨areaIndex (2,3,8),true,(384237/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(384237/1000000)⟩, ⟨areaIndex (2,3,4),true,(172991/500000)⟩, ⟨areaIndex (1,4,5),true,(179033/500000)⟩,
   ⟨areaIndex (1,2,3),true,(38453/100000)⟩, ⟨areaIndex (0,5,9),true,(88599/250000)⟩, ⟨areaIndex (0,5,7),true,(147381/500000)⟩,
   ⟨areaIndex (0,3,9),true,(319083/1000000)⟩, ⟨areaIndex (0,3,7),true,(375757/1000000)⟩, ⟨areaIndex (0,2,7),false,(203181/500000)⟩,
   ⟨areaIndex (2,5,9),true,(44379/62500)⟩, ⟨areaIndex (2,3,5),true,(154769/200000)⟩, ⟨areaIndex (2,7,8),false,(15773/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[55, 109, 31],⟨areaIndex (2,4,5),true,(21363/62500)⟩⟩, .regular ⟨.polynomial 59,[110, 24, 99],⟨areaIndex (2,5,7),true,(151621/500000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 30, 22, 137, 21],⟨areaIndex (0,2,8),true,(50571/250000)⟩⟩, .regular ⟨.polynomial 61,[6, 1, 41, 118, 40],⟨areaIndex (1,2,7),true,(41007/250000)⟩⟩,
   .regular ⟨.polynomial 11,[119, 13, 118, 2, 41],⟨areaIndex (2,7,9),true,(1039/10000)⟩⟩, .regular ⟨.polynomial 62,[143, 120, 12, 6, 99],⟨areaIndex (3,4,7),true,(41483/250000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 111, 129, 7, 43],⟨areaIndex (1,3,4),true,(306391/1000000)⟩⟩, .regular ⟨.polynomial 64,[150, 16, 11, 45, 93],⟨areaIndex (0,2,5),true,(6067/31250)⟩⟩,
   .regular ⟨.polynomial 65,[15, 6, 13, 123, 25],⟨areaIndex (0,2,7),true,(13211/50000)⟩⟩, .regular ⟨.polynomial 66,[144, 31, 135, 9, 42],⟨areaIndex (3,8,9),true,(81731/500000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 108, 38, 119, 21],⟨areaIndex (0,5,8),true,(114623/1000000)⟩⟩, .regular ⟨.polynomial 68,[12, 0, 116, 8, 10, 146, 48],⟨areaIndex (0,4,8),true,(12439/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(12439/125000)⟩, ⟨areaIndex (0,5,8),true,(114623/1000000)⟩, ⟨areaIndex (3,8,9),true,(81731/500000)⟩,
   ⟨areaIndex (0,2,7),true,(13211/50000)⟩, ⟨areaIndex (0,2,5),true,(6067/31250)⟩, ⟨areaIndex (1,3,4),true,(306391/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(41483/250000)⟩, ⟨areaIndex (2,7,9),true,(1039/10000)⟩, ⟨areaIndex (1,2,7),true,(41007/250000)⟩,
   ⟨areaIndex (0,2,8),true,(50571/250000)⟩, ⟨areaIndex (2,5,7),true,(151621/500000)⟩, ⟨areaIndex (2,4,5),true,(21363/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[22, 40, 10, 147, 127, 1, 29],⟨areaIndex (0,2,8),true,(45991/200000)⟩⟩, .regular ⟨.polynomial 24,[25, 131, 127, 34, 19, 9, 105],⟨areaIndex (1,3,7),true,(97823/500000)⟩⟩,
   .regular ⟨.polynomial 69,[7, 123, 28, 52, 135, 24, 50],⟨areaIndex (1,3,8),true,(13401/62500)⟩⟩, .regular ⟨.polynomial 29,[27, 113, 130, 4, 22, 124, 23],⟨areaIndex (3,5,8),true,(279949/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 151, 1],⟨areaIndex (0,1,3),true,(106279/250000)⟩⟩, .regular ⟨.polynomial 70,[8, 24, 132],⟨areaIndex (0,2,3),true,(732977/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[153, 144, 8],⟨areaIndex (0,3,9),true,(174731/500000)⟩⟩, .regular ⟨.polynomial 71,[8, 47, 117],⟨areaIndex (0,5,7),true,(63277/200000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 6, 135],⟨areaIndex (1,2,3),true,(226337/500000)⟩⟩, .regular ⟨.polynomial 39,[136, 133, 15],⟨areaIndex (2,3,4),true,(87983/250000)⟩⟩,
   .regular ⟨.polynomial 72,[59, 137, 20],⟨areaIndex (3,5,7),false,(255379/500000)⟩⟩, .regular ⟨.polynomial 73,[60, 132, 7],⟨areaIndex (2,3,8),false,(534051/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(534051/1000000)⟩, ⟨areaIndex (3,5,7),false,(255379/500000)⟩, ⟨areaIndex (2,3,4),true,(87983/250000)⟩,
   ⟨areaIndex (1,2,3),true,(226337/500000)⟩, ⟨areaIndex (0,5,7),true,(63277/200000)⟩, ⟨areaIndex (0,3,9),true,(174731/500000)⟩,
   ⟨areaIndex (0,2,3),true,(732977/1000000)⟩, ⟨areaIndex (0,1,3),true,(106279/250000)⟩, ⟨areaIndex (3,5,8),true,(279949/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(13401/62500)⟩, ⟨areaIndex (1,3,7),true,(97823/500000)⟩, ⟨areaIndex (0,2,8),true,(45991/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[120, 9, 159, 39, 157, 26, 129],⟨areaIndex (4,5,8),true,(1959/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[120, 146, 13, 40, 7, 4, 3],⟨areaIndex (2,3,8),true,(52849/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[121, 147, 14, 41, 33, 12, 20],⟨areaIndex (3,7,8),true,(50239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,1, false⟩,[121, 142, 34, 18, 173, 10],⟨areaIndex (0,1,7),true,(169669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[122, 2, 163, 15, 9, 142],⟨areaIndex (3,8,9),true,(180187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[48, 2, 57, 164, 12, 1],⟨areaIndex (0,1,8),true,(31131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[119, 25, 148, 26, 13, 12, 11],⟨areaIndex (0,3,7),true,(430449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[120, 26, 149, 27, 1, 18, 157],⟨areaIndex (0,7,8),true,(15349/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[121, 27, 150, 28, 17, 6, 3],⟨areaIndex (3,7,8),true,(228783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[120, 8, 49, 154, 29, 145, 31],⟨areaIndex (2,7,8),true,(130299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[71, 18, 143, 8, 71],⟨areaIndex (2,5,8),false,(204259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, false⟩,[11, 2, 1, 150, 72, 0],⟨areaIndex (2,5,7),false,(396073/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(396073/1000000)⟩, ⟨areaIndex (2,5,8),false,(204259/1000000)⟩, ⟨areaIndex (2,7,8),true,(130299/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(228783/1000000)⟩, ⟨areaIndex (0,7,8),true,(15349/125000)⟩, ⟨areaIndex (0,3,7),true,(430449/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31131/250000)⟩, ⟨areaIndex (3,8,9),true,(180187/1000000)⟩, ⟨areaIndex (0,1,7),true,(169669/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(50239/250000)⟩, ⟨areaIndex (2,3,8),true,(52849/125000)⟩, ⟨areaIndex (4,5,8),true,(1959/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[0, 134, 2, 145, 28, 16],⟨areaIndex (0,5,8),true,(59937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[1, 135, 3, 146, 152, 14],⟨areaIndex (3,7,8),false,(31133/125000)⟩⟩,
   .regular ⟨.polynomial 1,[132, 7, 153],⟨areaIndex (0,2,7),false,(344531/1000000)⟩⟩, .regular ⟨.polynomial 50,[174, 7, 6],⟨areaIndex (0,3,7),true,(17783/40000)⟩⟩,
   .regular ⟨.polynomial 52,[3, 8, 138],⟨areaIndex (0,5,7),true,(167833/500000)⟩⟩, .regular ⟨.polynomial 59,[150, 7, 139],⟨areaIndex (2,5,7),true,(316299/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 0, 1, 157, 19],⟨areaIndex (0,2,7),true,(21027/62500)⟩⟩, .regular ⟨.polynomial 65,[4, 20, 3, 1, 158],⟨areaIndex (0,5,7),false,(23759/62500)⟩⟩,
   .regular ⟨.polynomial 74,[5, 6, 12, 159, 4],⟨areaIndex (2,7,8),false,(16733/100000)⟩⟩, .regular ⟨.polynomial 75,[2, 143, 13, 3, 0],⟨areaIndex (0,5,7),true,(209547/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(209547/500000)⟩, ⟨areaIndex (2,7,8),false,(16733/100000)⟩, ⟨areaIndex (0,5,7),false,(23759/62500)⟩,
   ⟨areaIndex (0,2,7),true,(21027/62500)⟩, ⟨areaIndex (2,5,7),true,(316299/1000000)⟩, ⟨areaIndex (0,5,7),true,(167833/500000)⟩,
   ⟨areaIndex (0,3,7),true,(17783/40000)⟩, ⟨areaIndex (0,2,7),false,(344531/1000000)⟩, ⟨areaIndex (3,7,8),false,(31133/125000)⟩,
   ⟨areaIndex (0,5,8),true,(59937/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,5,7)) (low := (209547/500000))
    (high := (23759/62500)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpppStage0
