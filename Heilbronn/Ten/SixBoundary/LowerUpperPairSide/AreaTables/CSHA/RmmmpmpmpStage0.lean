module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmpStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(87867289251/100000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (1,5,9),false,(388619623/400000000)⟩,
   ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩, ⟨areaIndex (1,2,9),false,(53745680277/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(366687/500000)⟩, ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,5,9),false,(873189/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩, ⟨areaIndex (0,3,9),false,(580769/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(366684369093/500000000000)⟩, ⟨areaIndex (0,2,4),false,(830120078313/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(86797969569/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(76137920507/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13997/20000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(13997/20000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(30152764691/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (366687/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (366684369093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (13997/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 1 2 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 2 4 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 8 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 2 3 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 8 0 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 2 3 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 0 1 2 3

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,5,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 9 2 3 5 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 9 2 5 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,5,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,3,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (0,3,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 0 1 3 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,3,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 8 1 3 7 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,3,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,2,9) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,3,5) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,3,5) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 8 1 2 3 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 5 1 3 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,2,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 7 0 3 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (2,3,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 51, 33],⟨areaIndex (0,2,7),false,(24799/50000)⟩⟩, .regular ⟨.polynomial 1,[15, 51, 33],⟨areaIndex (0,2,8),false,(24799/50000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 35, 30],⟨areaIndex (3,5,7),false,(585763/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 31, 27],⟨areaIndex (5,7,9),false,(506673/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 56, 60, 58, 19],⟨areaIndex (0,2,5),true,(96129/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 53, 0, 58, 18],⟨areaIndex (0,3,5),true,(11901/125000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 32, 1, 48, 17],⟨areaIndex (1,2,5),true,(26329/200000)⟩⟩, .regular ⟨.polynomial 7,[61, 35, 2, 40, 8],⟨areaIndex (0,2,7),true,(211499/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 34, 39, 36, 9],⟨areaIndex (2,7,9),true,(94479/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 42, 60, 43, 23],⟨areaIndex (3,5,7),true,(117579/500000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 1, 45, 38, 6],⟨areaIndex (1,2,7),true,(20647/200000)⟩⟩, .regular ⟨.polynomial 11,[61, 34, 54, 43, 9],⟨areaIndex (3,8,9),true,(104629/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(104629/1000000)⟩, ⟨areaIndex (1,2,7),true,(20647/200000)⟩, ⟨areaIndex (3,5,7),true,(117579/500000)⟩,
   ⟨areaIndex (2,7,9),true,(94479/1000000)⟩, ⟨areaIndex (0,2,7),true,(211499/1000000)⟩, ⟨areaIndex (1,2,5),true,(26329/200000)⟩,
   ⟨areaIndex (0,3,5),true,(11901/125000)⟩, ⟨areaIndex (0,2,5),true,(96129/1000000)⟩, ⟨areaIndex (5,7,9),false,(506673/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(585763/1000000)⟩, ⟨areaIndex (0,2,8),false,(24799/50000)⟩, ⟨areaIndex (0,2,7),false,(24799/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 70, 40, 69, 45, 68, 13],⟨areaIndex (0,1,7),true,(56569/500000)⟩⟩, .regular ⟨.polynomial 13,[43, 62, 36, 66, 42, 63, 27],⟨areaIndex (4,8,9),true,(13531/125000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 58, 42, 64, 47, 59, 11],⟨areaIndex (0,2,8),true,(85087/500000)⟩⟩, .regular ⟨.polynomial 15,[69, 50, 46, 2, 64, 4, 26],⟨areaIndex (1,3,7),true,(149663/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 33, 49, 61, 67, 43, 15],⟨areaIndex (3,5,8),true,(199883/1000000)⟩⟩, .regular ⟨.polynomial 17,[51, 33, 37, 42, 48, 34, 17],⟨areaIndex (3,7,8),true,(93759/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 37, 72, 53, 75, 9, 25],⟨areaIndex (0,7,9),true,(149661/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 54, 60, 10, 12, 38, 26],⟨areaIndex (5,7,9),true,(215659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 1, 11],⟨areaIndex (0,2,9),true,(455639/1000000)⟩⟩, .regular ⟨.polynomial 21,[71, 65, 3],⟨areaIndex (0,3,7),true,(279759/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 65, 10],⟨areaIndex (0,3,9),true,(290629/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 7, 56],⟨areaIndex (1,2,3),true,(172949/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(172949/500000)⟩, ⟨areaIndex (0,3,9),true,(290629/1000000)⟩, ⟨areaIndex (0,3,7),true,(279759/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(455639/1000000)⟩, ⟨areaIndex (5,7,9),true,(215659/1000000)⟩, ⟨areaIndex (0,7,9),true,(149661/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93759/1000000)⟩, ⟨areaIndex (3,5,8),true,(199883/1000000)⟩, ⟨areaIndex (1,3,7),true,(149663/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(85087/500000)⟩, ⟨areaIndex (4,8,9),true,(13531/125000)⟩, ⟨areaIndex (0,1,7),true,(56569/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[57, 49, 6],⟨areaIndex (2,3,8),true,(279759/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 16, 5],⟨areaIndex (2,5,7),false,(113707/200000)⟩⟩,
   .support 26 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [72, 0] ⟨areaIndex (0,2,5),true,(24789/200000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(172949/500000)⟩⟩,
   .regular ⟨.polynomial 28,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[43, 62, 7, 21, 2, 0],⟨areaIndex (2,5,7),false,(126051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[43, 60, 77, 15, 7, 61, 51],⟨areaIndex (3,8,9),true,(5757/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[42, 22, 12, 23, 43, 39],⟨areaIndex (0,5,7),false,(181041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[42, 1, 75, 82, 86, 11],⟨areaIndex (0,2,8),true,(92047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,7, false⟩,[42, 19, 76, 80, 20, 72, 68],⟨areaIndex (1,7,8),true,(57931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[2, 51, 78, 79, 11, 54, 53],⟨areaIndex (3,8,9),true,(5919/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[40, 26, 70, 24, 92, 89, 12],⟨areaIndex (0,3,7),true,(88261/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(88261/250000)⟩, ⟨areaIndex (3,8,9),true,(5919/50000)⟩, ⟨areaIndex (1,7,8),true,(57931/500000)⟩,
   ⟨areaIndex (0,2,8),true,(92047/500000)⟩, ⟨areaIndex (0,5,7),false,(181041/250000)⟩, ⟨areaIndex (3,8,9),true,(5757/50000)⟩,
   ⟨areaIndex (2,5,7),false,(126051/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(172949/500000)⟩,
   ⟨areaIndex (0,2,5),true,(24789/200000)⟩, ⟨areaIndex (2,5,7),false,(113707/200000)⟩, ⟨areaIndex (2,3,8),true,(279759/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[41, 27, 71, 25, 91, 3, 79],⟨areaIndex (0,7,8),true,(54381/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,4, false⟩,[42, 28, 72, 26, 43, 40],⟨areaIndex (1,4,7),false,(28349/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[43, 29, 73, 27, 79, 72, 58],⟨areaIndex (3,5,7),true,(60937/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[44, 30, 74, 28, 79, 14, 4],⟨areaIndex (3,7,8),true,(130191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[44, 23, 76, 80, 75, 59, 20],⟨areaIndex (7,8,9),true,(104521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 59, 7, 79, 97, 89, 87],⟨areaIndex (0,5,8),true,(117407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 3, 70, 75, 100, 99, 98],⟨areaIndex (0,1,7),true,(75107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[14, 4, 71, 76, 97, 16],⟨areaIndex (0,2,7),true,(56547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[15, 5, 72, 77, 20, 16],⟨areaIndex (1,2,7),true,(141867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[16, 6, 73, 78, 76, 71],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 7, 74, 79, 17],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 30, 74, 22, 105, 104, 103],⟨areaIndex (0,1,8),true,(112071/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(112071/1000000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(141867/1000000)⟩, ⟨areaIndex (0,2,7),true,(56547/250000)⟩, ⟨areaIndex (0,1,7),true,(75107/500000)⟩,
   ⟨areaIndex (0,5,8),true,(117407/1000000)⟩, ⟨areaIndex (7,8,9),true,(104521/1000000)⟩, ⟨areaIndex (3,7,8),true,(130191/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(60937/200000)⟩, ⟨areaIndex (1,4,7),false,(28349/40000)⟩, ⟨areaIndex (0,7,8),true,(54381/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 31, 75, 23, 20, 89],⟨areaIndex (1,5,8),true,(36997/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[19, 66, 74, 76, 75, 29],⟨areaIndex (5,8,9),true,(33557/200000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 75],⟨areaIndex (0,2,3),true,(177153/250000)⟩⟩, .regular ⟨.polynomial 30,[11, 68],⟨areaIndex (2,3,5),true,(730041/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[69, 11],⟨areaIndex (2,5,9),true,(704371/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 103, 93],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[68, 18, 87],⟨areaIndex (0,2,7),false,(26371/62500)⟩⟩, .regular ⟨.polynomial 33,[11, 36, 9],⟨areaIndex (0,2,9),true,(14863/31250)⟩⟩,
   .regular ⟨.polynomial 34,[106, 99, 21],⟨areaIndex (0,3,9),true,(15219/50000)⟩⟩, .regular ⟨.polynomial 35,[15, 20, 74],⟨areaIndex (0,5,7),true,(319169/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 101, 8],⟨areaIndex (0,5,9),true,(23637/62500)⟩⟩, .regular ⟨.polynomial 37,[14, 43, 92],⟨areaIndex (1,2,3),true,(38453/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(38453/100000)⟩, ⟨areaIndex (0,5,9),true,(23637/62500)⟩, ⟨areaIndex (0,5,7),true,(319169/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(15219/50000)⟩, ⟨areaIndex (0,2,9),true,(14863/31250)⟩, ⟨areaIndex (0,2,7),false,(26371/62500)⟩,
   ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (2,5,9),true,(704371/1000000)⟩, ⟨areaIndex (2,3,5),true,(730041/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(177153/250000)⟩, ⟨areaIndex (5,8,9),true,(33557/200000)⟩, ⟨areaIndex (1,5,8),true,(36997/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[11, 26, 77],⟨areaIndex (1,5,7),true,(7137/20000)⟩⟩, .regular ⟨.polynomial 39,[94, 86, 21],⟨areaIndex (2,3,8),true,(316191/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 90, 34, 95, 33],⟨areaIndex (1,2,7),true,(153751/1000000)⟩⟩, .regular ⟨.polynomial 8,[96, 10, 94, 91, 34],⟨areaIndex (2,7,9),true,(10083/100000)⟩⟩,
   .regular ⟨.polynomial 41,[114, 95, 7, 2, 78],⟨areaIndex (3,8,9),true,(24169/200000)⟩⟩, .regular ⟨.polynomial 42,[121, 12, 6, 37, 67],⟨areaIndex (0,2,5),true,(202071/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[93, 46, 13, 83, 36],⟨areaIndex (5,8,9),true,(84849/500000)⟩⟩, .regular ⟨.polynomial 44,[31, 95, 9, 100, 20],⟨areaIndex (0,2,7),true,(29949/125000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 31, 96, 118, 101, 26, 21],⟨areaIndex (0,2,8),true,(5433/25000)⟩⟩, .regular ⟨.polynomial 45,[17, 50, 97, 12, 102, 10, 80],⟨areaIndex (3,5,7),true,(330479/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[98, 113, 87, 14, 97, 51, 78],⟨areaIndex (2,7,8),true,(96311/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 106, 102, 28, 14, 8, 82],⟨areaIndex (1,3,7),true,(4563/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(4563/25000)⟩, ⟨areaIndex (2,7,8),true,(96311/1000000)⟩, ⟨areaIndex (3,5,7),true,(330479/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5433/25000)⟩, ⟨areaIndex (0,2,7),true,(29949/125000)⟩, ⟨areaIndex (5,8,9),true,(84849/500000)⟩,
   ⟨areaIndex (0,2,5),true,(202071/1000000)⟩, ⟨areaIndex (3,8,9),true,(24169/200000)⟩, ⟨areaIndex (2,7,9),true,(10083/100000)⟩,
   ⟨areaIndex (1,2,7),true,(153751/1000000)⟩, ⟨areaIndex (2,3,8),true,(316191/1000000)⟩, ⟨areaIndex (1,5,7),true,(7137/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[21, 89, 105, 30, 36, 99, 17],⟨areaIndex (3,5,8),true,(6497/25000)⟩⟩, .regular ⟨.polynomial 18,[131, 92, 22, 108, 19, 9, 80],⟨areaIndex (0,7,9),true,(157259/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 109, 115, 10, 46, 93, 81],⟨areaIndex (5,7,9),true,(128259/500000)⟩⟩, .regular ⟨.polynomial 22,[125, 118, 10],⟨areaIndex (0,3,9),true,(61369/200000)⟩⟩,
   .regular ⟨.polynomial 47,[34, 119, 9],⟨areaIndex (0,5,9),true,(76021/200000)⟩⟩, .regular ⟨.polynomial 23,[14, 5, 110],⟨areaIndex (1,2,3),true,(429271/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 7, 38],⟨areaIndex (2,3,8),true,(159751/500000)⟩⟩, .regular ⟨.polynomial 48,[106, 8, 96],⟨areaIndex (2,5,7),true,(282311/1000000)⟩⟩,
   .support 49 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1023/1000)⟩ [3, 90] ⟨areaIndex (0,3,5),true,(82157/500000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(429271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[96, 115, 46, 14, 16, 53],⟨areaIndex (2,5,7),false,(419253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[97, 4, 133, 14, 97],⟨areaIndex (0,2,8),false,(227739/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(227739/500000)⟩, ⟨areaIndex (2,5,7),false,(419253/1000000)⟩, ⟨areaIndex (1,2,5),true,(429271/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(82157/500000)⟩, ⟨areaIndex (2,5,7),true,(282311/1000000)⟩, ⟨areaIndex (2,3,8),true,(159751/500000)⟩,
   ⟨areaIndex (1,2,3),true,(429271/1000000)⟩, ⟨areaIndex (0,5,9),true,(76021/200000)⟩, ⟨areaIndex (0,3,9),true,(61369/200000)⟩,
   ⟨areaIndex (5,7,9),true,(128259/500000)⟩, ⟨areaIndex (0,7,9),true,(157259/1000000)⟩, ⟨areaIndex (3,5,8),true,(6497/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[98, 5, 134, 15, 8, 115],⟨areaIndex (3,8,9),true,(122913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,7, false⟩,[93, 18, 128, 43, 42, 24, 120],⟨areaIndex (1,7,8),true,(6611/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[91, 22, 121, 23, 32, 35, 10],⟨areaIndex (0,3,7),true,(371619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[92, 23, 122, 24, 39, 18, 130],⟨areaIndex (0,7,8),true,(118089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,4, false⟩,[93, 24, 123, 25, 94, 91],⟨areaIndex (1,4,7),false,(698167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[94, 25, 124, 26, 129, 10, 4],⟨areaIndex (3,7,8),true,(563/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[94, 17, 41, 130, 125, 109, 15],⟨areaIndex (7,8,9),true,(108359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 109, 5, 129, 147, 139, 33],⟨areaIndex (0,5,8),true,(123127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 22, 12, 125, 150, 38, 148],⟨areaIndex (0,1,7),true,(156829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[64, 23, 13, 126, 42, 27],⟨areaIndex (0,2,7),true,(754/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[65, 24, 14, 127, 108, 13],⟨areaIndex (0,3,7),false,(491967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[66, 25, 15, 128, 17, 13],⟨areaIndex (1,2,7),true,(177629/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(177629/1000000)⟩, ⟨areaIndex (0,3,7),false,(491967/1000000)⟩, ⟨areaIndex (0,2,7),true,(754/3125)⟩,
   ⟨areaIndex (0,1,7),true,(156829/1000000)⟩, ⟨areaIndex (0,5,8),true,(123127/1000000)⟩, ⟨areaIndex (7,8,9),true,(108359/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(563/4000)⟩, ⟨areaIndex (1,4,7),false,(698167/1000000)⟩, ⟨areaIndex (0,7,8),true,(118089/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(371619/1000000)⟩, ⟨areaIndex (1,7,8),true,(6611/50000)⟩, ⟨areaIndex (3,8,9),true,(122913/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[67, 26, 16, 129, 127, 43],⟨areaIndex (2,7,9),true,(10117/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[68, 27, 17, 130, 68],⟨areaIndex (3,5,7),false,(531689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[69, 25, 125, 19, 156, 44, 154],⟨areaIndex (0,1,8),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[70, 26, 126, 20, 17, 140],⟨areaIndex (1,5,8),true,(194757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[17, 117, 29, 127, 133, 2],⟨areaIndex (3,7,8),false,(137589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 118, 30, 128, 48, 26],⟨areaIndex (5,8,9),true,(213147/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 31],⟨areaIndex (0,2,3),true,(577/800)⟩⟩, .regular ⟨.polynomial 30,[13, 120],⟨areaIndex (2,3,5),true,(3703/5000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 13],⟨areaIndex (2,5,9),true,(708209/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 155, 145],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[120, 19, 139],⟨areaIndex (0,2,7),false,(403361/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 33, 10],⟨areaIndex (0,2,9),true,(499709/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(499709/1000000)⟩, ⟨areaIndex (0,2,7),false,(403361/1000000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(708209/1000000)⟩, ⟨areaIndex (2,3,5),true,(3703/5000)⟩, ⟨areaIndex (0,2,3),true,(577/800)⟩,
   ⟨areaIndex (5,8,9),true,(213147/1000000)⟩, ⟨areaIndex (3,7,8),false,(137589/500000)⟩, ⟨areaIndex (1,5,8),true,(194757/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(114027/1000000)⟩, ⟨areaIndex (3,5,7),false,(531689/1000000)⟩, ⟨areaIndex (2,7,9),true,(10117/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 50,[13, 20, 18],⟨areaIndex (0,3,8),false,(29141/125000)⟩⟩, .regular ⟨.polynomial 34,[159, 152, 24],⟨areaIndex (0,3,9),true,(308913/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 22, 127],⟨areaIndex (0,5,7),true,(41777/125000)⟩⟩, .regular ⟨.polynomial 36,[19, 154, 9],⟨areaIndex (0,5,9),true,(214637/500000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 40, 145],⟨areaIndex (1,2,3),true,(453149/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 27, 130],⟨areaIndex (1,5,7),true,(419977/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[147, 43, 24],⟨areaIndex (2,3,8),true,(330061/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 18, 24],⟨areaIndex (2,8,9),true,(3823/12500)⟩⟩,
   .regular ⟨.polynomial 40,[3, 36, 34, 149, 87],⟨areaIndex (1,2,7),true,(185061/1000000)⟩⟩, .regular ⟨.polynomial 8,[150, 12, 148, 37, 88],⟨areaIndex (2,7,9),true,(101563/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[174, 13, 6, 36, 120],⟨areaIndex (0,2,5),true,(257463/1000000)⟩⟩, .regular ⟨.polynomial 43,[146, 44, 14, 136, 36],⟨areaIndex (5,8,9),true,(106999/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(106999/500000)⟩, ⟨areaIndex (0,2,5),true,(257463/1000000)⟩, ⟨areaIndex (2,7,9),true,(101563/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(185061/1000000)⟩, ⟨areaIndex (2,8,9),true,(3823/12500)⟩, ⟨areaIndex (2,3,8),true,(330061/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(419977/1000000)⟩, ⟨areaIndex (1,2,3),true,(453149/1000000)⟩, ⟨areaIndex (0,5,9),true,(214637/500000)⟩,
   ⟨areaIndex (0,5,7),true,(41777/125000)⟩, ⟨areaIndex (0,3,9),true,(308913/1000000)⟩, ⟨areaIndex (0,3,8),false,(29141/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[33, 40, 9, 153, 22],⟨areaIndex (0,2,7),true,(255777/1000000)⟩⟩, .regular ⟨.polynomial 11,[171, 5, 164, 6, 37],⟨areaIndex (3,8,9),true,(64919/500000)⟩⟩,
   .regular ⟨.polynomial 52,[172, 139, 34, 49, 21],⟨areaIndex (0,5,8),true,(71477/500000)⟩⟩, .regular ⟨.polynomial 14,[19, 35, 43, 173, 156, 0, 25],⟨areaIndex (0,2,8),true,(238873/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 50, 44, 14, 157, 12, 135],⟨areaIndex (3,5,7),true,(70201/200000)⟩⟩, .regular ⟨.polynomial 46,[45, 168, 142, 17, 152, 51, 133],⟨areaIndex (2,7,8),true,(50019/500000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 161, 157, 33, 16, 9, 137],⟨areaIndex (1,3,7),true,(200041/1000000)⟩⟩, .regular ⟨.polynomial 16,[24, 144, 160, 4, 40, 154, 20],⟨areaIndex (3,5,8),true,(142467/500000)⟩⟩,
   .regular ⟨.polynomial 18,[186, 147, 25, 163, 22, 10, 135],⟨areaIndex (0,7,9),true,(159653/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 164, 170, 11, 47, 148, 136],⟨areaIndex (5,7,9),true,(135211/500000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 7, 2],⟨areaIndex (0,3,5),true,(4869/25000)⟩⟩, .regular ⟨.polynomial 22,[181, 174, 9],⟨areaIndex (0,3,9),true,(157919/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(157919/500000)⟩, ⟨areaIndex (0,3,5),true,(4869/25000)⟩, ⟨areaIndex (5,7,9),true,(135211/500000)⟩,
   ⟨areaIndex (0,7,9),true,(159653/1000000)⟩, ⟨areaIndex (3,5,8),true,(142467/500000)⟩, ⟨areaIndex (1,3,7),true,(200041/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50019/500000)⟩, ⟨areaIndex (3,5,7),true,(70201/200000)⟩, ⟨areaIndex (0,2,8),true,(238873/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(71477/500000)⟩, ⟨areaIndex (3,8,9),true,(64919/500000)⟩, ⟨areaIndex (0,2,7),true,(255777/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 54,[9, 44, 149],⟨areaIndex (0,5,7),true,(354043/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 6, 166],⟨areaIndex (1,2,3),true,(239051/500000)⟩⟩,
   .regular ⟨.polynomial 24,[167, 8, 44],⟨areaIndex (2,3,8),true,(83447/250000)⟩⟩, .regular ⟨.polynomial 48,[162, 9, 152],⟨areaIndex (2,5,7),true,(143019/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(239051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[151, 170, 50, 16, 18, 108],⟨areaIndex (2,5,7),false,(98477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[152, 3, 188, 14, 152],⟨areaIndex (0,2,8),false,(55149/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[153, 4, 189, 15, 7, 170],⟨areaIndex (3,8,9),true,(65711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,7, false⟩,[148, 20, 183, 17, 47, 26, 175],⟨areaIndex (1,7,8),true,(35867/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[146, 23, 176, 24, 35, 38, 9],⟨areaIndex (0,3,7),true,(189179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[147, 24, 177, 25, 43, 18, 185],⟨areaIndex (0,7,8),true,(61107/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[148, 25, 178, 26, 183, 8, 3],⟨areaIndex (3,7,8),true,(29579/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(29579/200000)⟩, ⟨areaIndex (0,7,8),true,(61107/500000)⟩, ⟨areaIndex (0,3,7),true,(189179/500000)⟩,
   ⟨areaIndex (1,7,8),true,(35867/250000)⟩, ⟨areaIndex (3,8,9),true,(65711/500000)⟩, ⟨areaIndex (0,2,8),false,(55149/125000)⟩,
   ⟨areaIndex (2,5,7),false,(98477/250000)⟩, ⟨areaIndex (1,2,5),true,(239051/500000)⟩, ⟨areaIndex (2,5,7),true,(143019/500000)⟩,
   ⟨areaIndex (2,3,8),true,(83447/250000)⟩, ⟨areaIndex (1,2,3),true,(239051/500000)⟩, ⟨areaIndex (0,5,7),true,(354043/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[148, 16, 44, 184, 179, 163, 14],⟨areaIndex (7,8,9),true,(21933/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[116, 20, 9, 178, 203, 39, 201],⟨areaIndex (0,1,7),true,(158289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[117, 21, 10, 179, 160, 15],⟨areaIndex (0,3,7),false,(485279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[118, 22, 11, 180, 13, 10],⟨areaIndex (1,2,7),true,(999/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[119, 23, 12, 181, 179, 43],⟨areaIndex (2,7,9),true,(20389/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[120, 24, 13, 182, 120],⟨areaIndex (3,5,7),false,(263981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[121, 22, 177, 15, 208, 44, 206],⟨areaIndex (0,1,8),true,(114227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[122, 23, 178, 16, 14, 192],⟨areaIndex (1,5,8),true,(44391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[14, 169, 26, 179, 33, 19],⟨areaIndex (0,5,8),true,(144373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[15, 170, 27, 180, 186, 3],⟨areaIndex (3,7,8),false,(128353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 171, 28, 181, 49, 24],⟨areaIndex (5,8,9),true,(4621/20000)⟩⟩, .regular ⟨.polynomial 29,[12, 29],⟨areaIndex (0,2,3),true,(364551/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(364551/500000)⟩, ⟨areaIndex (5,8,9),true,(4621/20000)⟩, ⟨areaIndex (3,7,8),false,(128353/500000)⟩,
   ⟨areaIndex (0,5,8),true,(144373/1000000)⟩, ⟨areaIndex (1,5,8),true,(44391/200000)⟩, ⟨areaIndex (0,1,8),true,(114227/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(263981/500000)⟩, ⟨areaIndex (2,7,9),true,(20389/200000)⟩, ⟨areaIndex (1,2,7),true,(999/5000)⟩,
   ⟨areaIndex (0,3,7),false,(485279/1000000)⟩, ⟨areaIndex (0,1,7),true,(158289/1000000)⟩, ⟨areaIndex (7,8,9),true,(21933/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[12, 173],⟨areaIndex (2,3,5),true,(149549/200000)⟩⟩, .regular ⟨.polynomial 31,[174, 12],⟨areaIndex (2,5,9),true,(141903/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 208, 198],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 0,[173, 17, 192],⟨areaIndex (0,2,7),false,(198311/500000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 31, 11],⟨areaIndex (0,2,9),true,(4139/8000)⟩⟩, .regular ⟨.polynomial 50,[14, 18, 17],⟨areaIndex (0,3,8),false,(21517/100000)⟩⟩,
   .regular ⟨.polynomial 34,[212, 205, 22],⟨areaIndex (0,3,9),true,(158711/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 20, 180],⟨areaIndex (0,5,7),true,(359587/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 207, 9],⟨areaIndex (0,5,9),true,(468423/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 38, 198],⟨areaIndex (1,2,3),true,(492841/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 25, 183],⟨areaIndex (1,5,7),true,(458423/1000000)⟩⟩, .regular ⟨.polynomial 39,[200, 41, 23],⟨areaIndex (2,3,8),true,(340933/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(340933/1000000)⟩, ⟨areaIndex (1,5,7),true,(458423/1000000)⟩, ⟨areaIndex (1,2,3),true,(492841/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(468423/1000000)⟩, ⟨areaIndex (0,5,7),true,(359587/1000000)⟩, ⟨areaIndex (0,3,9),true,(158711/500000)⟩,
   ⟨areaIndex (0,3,8),false,(21517/100000)⟩, ⟨areaIndex (0,2,9),true,(4139/8000)⟩, ⟨areaIndex (0,2,7),false,(198311/500000)⟩,
   ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,5,9),true,(141903/200000)⟩, ⟨areaIndex (2,3,5),true,(149549/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[42, 19, 23],⟨areaIndex (2,8,9),true,(9739/31250)⟩⟩, .regular ⟨.polynomial 40,[3, 33, 32, 202, 140],⟨areaIndex (1,2,7),true,(6389/31250)⟩⟩,
   .regular ⟨.polynomial 8,[203, 12, 201, 34, 141],⟨areaIndex (2,7,9),true,(102079/1000000)⟩⟩, .regular ⟨.polynomial 42,[227, 13, 6, 34, 173],⟨areaIndex (0,2,5),true,(298429/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[199, 42, 14, 189, 34],⟨areaIndex (5,8,9),true,(115679/500000)⟩⟩, .regular ⟨.polynomial 44,[31, 37, 9, 206, 23],⟨areaIndex (0,2,7),true,(134163/500000)⟩⟩,
   .regular ⟨.polynomial 11,[224, 5, 217, 6, 35],⟨areaIndex (3,8,9),true,(137559/1000000)⟩⟩, .regular ⟨.polynomial 52,[225, 192, 32, 47, 21],⟨areaIndex (0,5,8),true,(33869/200000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 33, 40, 226, 209, 0, 26],⟨areaIndex (0,2,8),true,(50661/200000)⟩⟩, .regular ⟨.polynomial 45,[20, 48, 41, 14, 210, 12, 188],⟨areaIndex (3,5,7),true,(22851/62500)⟩⟩,
   .regular ⟨.polynomial 46,[42, 221, 195, 17, 205, 49, 186],⟨areaIndex (2,7,8),true,(25643/250000)⟩⟩, .regular ⟨.polynomial 15,[23, 214, 210, 33, 16, 9, 190],⟨areaIndex (1,3,7),true,(106213/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(106213/500000)⟩, ⟨areaIndex (2,7,8),true,(25643/250000)⟩, ⟨areaIndex (3,5,7),true,(22851/62500)⟩,
   ⟨areaIndex (0,2,8),true,(50661/200000)⟩, ⟨areaIndex (0,5,8),true,(33869/200000)⟩, ⟨areaIndex (3,8,9),true,(137559/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(134163/500000)⟩, ⟨areaIndex (5,8,9),true,(115679/500000)⟩, ⟨areaIndex (0,2,5),true,(298429/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(102079/1000000)⟩, ⟨areaIndex (1,2,7),true,(6389/31250)⟩, ⟨areaIndex (2,8,9),true,(9739/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[24, 197, 213, 4, 38, 207, 20],⟨areaIndex (3,5,8),true,(59877/200000)⟩⟩, .regular ⟨.polynomial 18,[239, 200, 25, 216, 22, 10, 188],⟨areaIndex (0,7,9),true,(80507/500000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 217, 223, 11, 45, 201, 189],⟨areaIndex (5,7,9),true,(278791/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 41, 216],⟨areaIndex (0,2,3),true,(184921/250000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 8, 3],⟨areaIndex (0,3,5),true,(6339/25000)⟩⟩, .regular ⟨.polynomial 22,[235, 228, 10],⟨areaIndex (0,3,9),true,(323559/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 6, 219],⟨areaIndex (1,2,3),true,(254937/500000)⟩⟩, .regular ⟨.polynomial 24,[220, 8, 43],⟨areaIndex (2,3,8),true,(343467/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[215, 9, 205],⟨areaIndex (2,5,7),true,(72143/250000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(254937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[204, 223, 48, 16, 18, 161],⟨areaIndex (2,5,7),false,(382477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[205, 3, 241, 14, 205],⟨areaIndex (0,2,8),false,(431513/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(431513/1000000)⟩, ⟨areaIndex (2,5,7),false,(382477/1000000)⟩, ⟨areaIndex (1,2,5),true,(254937/500000)⟩,
   ⟨areaIndex (2,5,7),true,(72143/250000)⟩, ⟨areaIndex (2,3,8),true,(343467/1000000)⟩, ⟨areaIndex (1,2,3),true,(254937/500000)⟩,
   ⟨areaIndex (0,3,9),true,(323559/1000000)⟩, ⟨areaIndex (0,3,5),true,(6339/25000)⟩, ⟨areaIndex (0,2,3),true,(184921/250000)⟩,
   ⟨areaIndex (5,7,9),true,(278791/1000000)⟩, ⟨areaIndex (0,7,9),true,(80507/500000)⟩, ⟨areaIndex (3,5,8),true,(59877/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[206, 4, 242, 15, 6, 223],⟨areaIndex (3,8,9),true,(137999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,7, false⟩,[201, 20, 236, 17, 47, 26, 228],⟨areaIndex (1,7,8),true,(74609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[199, 23, 229, 24, 35, 10, 8],⟨areaIndex (0,3,7),true,(48143/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[200, 24, 230, 25, 44, 18, 238],⟨areaIndex (0,7,8),true,(12477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[201, 25, 231, 26, 236, 8, 3],⟨areaIndex (3,7,8),true,(153457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[201, 16, 45, 237, 232, 216, 14],⟨areaIndex (7,8,9),true,(110451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[169, 20, 9, 231, 256, 39, 254],⟨areaIndex (0,1,7),true,(158931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[170, 21, 10, 232, 213, 14],⟨areaIndex (0,3,7),false,(19073/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[171, 22, 11, 233, 13, 10],⟨areaIndex (1,2,7),true,(107251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[172, 23, 12, 234, 208, 242],⟨areaIndex (1,3,7),false,(39197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[173, 24, 13, 235, 233, 44],⟨areaIndex (2,7,9),true,(102339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[174, 25, 14, 236, 174],⟨areaIndex (3,5,7),false,(131357/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(131357/250000)⟩, ⟨areaIndex (2,7,9),true,(102339/1000000)⟩, ⟨areaIndex (1,3,7),false,(39197/125000)⟩,
   ⟨areaIndex (1,2,7),true,(107251/500000)⟩, ⟨areaIndex (0,3,7),false,(19073/40000)⟩, ⟨areaIndex (0,1,7),true,(158931/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(110451/1000000)⟩, ⟨areaIndex (3,7,8),true,(153457/1000000)⟩, ⟨areaIndex (0,7,8),true,(12477/100000)⟩,
   ⟨areaIndex (0,3,7),true,(48143/125000)⟩, ⟨areaIndex (1,7,8),true,(74609/500000)⟩, ⟨areaIndex (3,8,9),true,(137999/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[175, 23, 231, 16, 262, 45, 260],⟨areaIndex (0,1,8),true,(14281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[176, 24, 232, 17, 15, 246],⟨areaIndex (1,5,8),true,(12003/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[15, 223, 27, 233, 239, 2],⟨areaIndex (3,7,8),false,(123649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 224, 28, 234, 49, 24],⟨areaIndex (5,8,9),true,(60077/250000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 225],⟨areaIndex (2,3,5),true,(753307/1000000)⟩⟩, .regular ⟨.polynomial 31,[226, 11],⟨areaIndex (2,5,9),true,(710301/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 260, 250],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 0,[37, 16, 244],⟨areaIndex (0,2,3),true,(74647/100000)⟩⟩,
   .regular ⟨.polynomial 0,[226, 17, 245],⟨areaIndex (0,2,7),false,(97459/250000)⟩⟩, .regular ⟨.polynomial 33,[39, 31, 10],⟨areaIndex (0,2,9),true,(531679/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 18, 17],⟨areaIndex (0,3,8),false,(99299/500000)⟩⟩, .regular ⟨.polynomial 34,[265, 258, 22],⟨areaIndex (0,3,9),true,(323999/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(323999/1000000)⟩, ⟨areaIndex (0,3,8),false,(99299/500000)⟩, ⟨areaIndex (0,2,9),true,(531679/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(97459/250000)⟩, ⟨areaIndex (0,2,3),true,(74647/100000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩,
   ⟨areaIndex (2,5,9),true,(710301/1000000)⟩, ⟨areaIndex (2,3,5),true,(753307/1000000)⟩, ⟨areaIndex (5,8,9),true,(60077/250000)⟩,
   ⟨areaIndex (3,7,8),false,(123649/500000)⟩, ⟨areaIndex (1,5,8),true,(12003/50000)⟩, ⟨areaIndex (0,1,8),true,(14281/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[40, 20, 233],⟨areaIndex (0,5,7),true,(77423/200000)⟩⟩, .regular ⟨.polynomial 36,[41, 260, 9],⟨areaIndex (0,5,9),true,(502653/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 38, 251],⟨areaIndex (1,2,3),true,(64991/125000)⟩⟩, .regular ⟨.polynomial 38,[13, 25, 236],⟨areaIndex (1,5,7),true,(241139/500000)⟩⟩,
   .regular ⟨.polynomial 39,[253, 41, 23],⟨areaIndex (2,3,8),true,(349029/1000000)⟩⟩, .regular ⟨.polynomial 51,[42, 18, 23],⟨areaIndex (2,8,9),true,(157681/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 33, 32, 255, 193],⟨areaIndex (1,2,7),true,(217701/1000000)⟩⟩, .regular ⟨.polynomial 8,[256, 13, 254, 34, 194],⟨areaIndex (2,7,9),true,(5121/50000)⟩⟩,
   .regular ⟨.polynomial 42,[280, 14, 6, 34, 226],⟨areaIndex (0,2,5),true,(331787/1000000)⟩⟩, .regular ⟨.polynomial 56,[35, 242, 5, 252, 34],⟨areaIndex (1,5,8),true,(241243/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[253, 43, 16, 243, 35],⟨areaIndex (5,8,9),true,(240499/1000000)⟩⟩, .regular ⟨.polynomial 57,[28, 246, 32, 262, 25],⟨areaIndex (0,7,9),true,(161361/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(161361/1000000)⟩, ⟨areaIndex (5,8,9),true,(240499/1000000)⟩, ⟨areaIndex (1,5,8),true,(241243/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(331787/1000000)⟩, ⟨areaIndex (2,7,9),true,(5121/50000)⟩, ⟨areaIndex (1,2,7),true,(217701/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(157681/500000)⟩, ⟨areaIndex (2,3,8),true,(349029/1000000)⟩, ⟨areaIndex (1,5,7),true,(241139/500000)⟩,
   ⟨areaIndex (1,2,3),true,(64991/125000)⟩, ⟨areaIndex (0,5,9),true,(502653/1000000)⟩, ⟨areaIndex (0,5,7),true,(77423/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[33, 39, 11, 261, 24],⟨areaIndex (0,2,7),true,(70011/250000)⟩⟩, .regular ⟨.polynomial 44,[34, 40, 12, 262, 16],⟨areaIndex (3,5,7),true,(377449/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[280, 8, 273, 9, 38],⟨areaIndex (3,8,9),true,(14319/100000)⟩⟩, .regular ⟨.polynomial 52,[281, 248, 35, 50, 24],⟨areaIndex (0,5,8),true,(186023/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 36, 43, 282, 265, 0, 28],⟨areaIndex (0,2,8),true,(52577/200000)⟩⟩, .regular ⟨.polynomial 46,[44, 276, 250, 19, 260, 5, 241],⟨areaIndex (2,7,8),true,(104547/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 269, 265, 35, 18, 11, 245],⟨areaIndex (1,3,7),true,(55741/250000)⟩⟩, .regular ⟨.polynomial 58,[24, 262, 275, 10, 285, 45, 206],⟨areaIndex (0,1,8),true,(58543/500000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 253, 269, 4, 41, 263, 23],⟨areaIndex (3,5,8),true,(314337/1000000)⟩⟩, .regular ⟨.polynomial 18,[295, 256, 25, 272, 26, 13, 244],⟨areaIndex (0,7,9),true,(409/2500)⟩⟩,
   .regular ⟨.polynomial 19,[29, 273, 279, 14, 48, 257, 245],⟨areaIndex (5,7,9),true,(28437/100000)⟩⟩, .regular ⟨.polynomial 59,[3, 289, 279],⟨areaIndex (0,1,3),true,(151543/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(151543/500000)⟩, ⟨areaIndex (5,7,9),true,(28437/100000)⟩, ⟨areaIndex (0,7,9),true,(409/2500)⟩,
   ⟨areaIndex (3,5,8),true,(314337/1000000)⟩, ⟨areaIndex (0,1,8),true,(58543/500000)⟩, ⟨areaIndex (1,3,7),true,(55741/250000)⟩,
   ⟨areaIndex (2,7,8),true,(104547/1000000)⟩, ⟨areaIndex (0,2,8),true,(52577/200000)⟩, ⟨areaIndex (0,5,8),true,(186023/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14319/100000)⟩, ⟨areaIndex (3,5,7),true,(377449/1000000)⟩, ⟨areaIndex (0,2,7),true,(70011/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[11, 45, 273],⟨areaIndex (0,2,3),true,(189547/250000)⟩⟩, .regular ⟨.polynomial 53,[26, 9, 4],⟨areaIndex (0,3,5),true,(150881/500000)⟩⟩,
   .regular ⟨.polynomial 22,[292, 285, 11],⟨areaIndex (0,3,9),true,(32919/100000)⟩⟩, .regular ⟨.polynomial 23,[20, 8, 276],⟨areaIndex (1,2,3),true,(106733/200000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 50, 261],⟨areaIndex (1,5,7),true,(483461/1000000)⟩⟩, .regular ⟨.polynomial 24,[278, 11, 48],⟨areaIndex (2,3,8),true,(87751/250000)⟩⟩,
   .regular ⟨.polynomial 48,[273, 12, 263],⟨areaIndex (2,5,7),true,(290547/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(106733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[262, 281, 53, 19, 23, 219],⟨areaIndex (2,5,7),false,(92953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[263, 3, 299, 16, 263],⟨areaIndex (0,2,8),false,(52997/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,7, false⟩,[258, 23, 293, 18, 51, 5, 285],⟨areaIndex (1,7,8),true,(30549/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[256, 27, 286, 28, 11, 10, 8],⟨areaIndex (0,3,7),true,(392409/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(392409/1000000)⟩, ⟨areaIndex (1,7,8),true,(30549/200000)⟩, ⟨areaIndex (0,2,8),false,(52997/125000)⟩,
   ⟨areaIndex (2,5,7),false,(92953/250000)⟩, ⟨areaIndex (1,2,5),true,(106733/200000)⟩, ⟨areaIndex (2,5,7),true,(290547/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(87751/250000)⟩, ⟨areaIndex (1,5,7),true,(483461/1000000)⟩, ⟨areaIndex (1,2,3),true,(106733/200000)⟩,
   ⟨areaIndex (0,3,9),true,(32919/100000)⟩, ⟨areaIndex (0,3,5),true,(150881/500000)⟩, ⟨areaIndex (0,2,3),true,(189547/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[257, 28, 287, 29, 16, 19, 295],⟨areaIndex (0,7,8),true,(63493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[258, 29, 288, 30, 293, 7, 22],⟨areaIndex (3,7,8),true,(78987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[258, 17, 28, 294, 289, 273, 15],⟨areaIndex (7,8,9),true,(4439/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[226, 25, 8, 288, 313, 15, 311],⟨areaIndex (0,1,7),true,(80149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[227, 26, 9, 289, 270, 14],⟨areaIndex (0,3,7),false,(58749/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[228, 27, 10, 290, 13, 9],⟨areaIndex (1,2,7),true,(225673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[229, 28, 11, 291, 265, 299],⟨areaIndex (1,3,7),false,(4877/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[230, 29, 12, 292, 290, 49],⟨areaIndex (2,7,9),true,(51311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[231, 30, 13, 293, 231],⟨areaIndex (3,5,7),false,(523453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[232, 24, 288, 15, 13, 302],⟨areaIndex (1,5,8),true,(25671/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[13, 279, 28, 289, 295, 1],⟨areaIndex (3,7,8),false,(238333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 280, 29, 290, 53, 24],⟨areaIndex (5,8,9),true,(248793/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(248793/1000000)⟩, ⟨areaIndex (3,7,8),false,(238333/1000000)⟩, ⟨areaIndex (1,5,8),true,(25671/100000)⟩,
   ⟨areaIndex (3,5,7),false,(523453/1000000)⟩, ⟨areaIndex (2,7,9),true,(51311/500000)⟩, ⟨areaIndex (1,3,7),false,(4877/15625)⟩,
   ⟨areaIndex (1,2,7),true,(225673/1000000)⟩, ⟨areaIndex (0,3,7),false,(58749/125000)⟩, ⟨areaIndex (0,1,7),true,(80149/500000)⟩,
   ⟨areaIndex (7,8,9),true,(4439/40000)⟩, ⟨areaIndex (3,7,8),true,(78987/500000)⟩, ⟨areaIndex (0,7,8),true,(63493/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[281, 9],⟨areaIndex (2,5,9),true,(28433/40000)⟩⟩, .regular ⟨.polynomial 0,[36, 13, 298],⟨areaIndex (0,2,3),true,(765453/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[280, 14, 299],⟨areaIndex (0,2,7),false,(382571/1000000)⟩⟩, .regular ⟨.polynomial 33,[38, 29, 7],⟨areaIndex (0,2,9),true,(273133/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 15, 14],⟨areaIndex (0,3,8),false,(23129/125000)⟩⟩, .regular ⟨.polynomial 35,[37, 16, 286],⟨areaIndex (0,5,7),true,(406009/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 313, 6],⟨areaIndex (0,5,9),true,(65977/125000)⟩⟩, .regular ⟨.polynomial 37,[13, 36, 304],⟨areaIndex (1,2,3),true,(541637/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 21, 289],⟨areaIndex (1,5,7),true,(100491/200000)⟩⟩, .regular ⟨.polynomial 2,[306, 26, 43],⟨areaIndex (2,3,5),true,(190249/250000)⟩⟩,
   .regular ⟨.polynomial 39,[307, 40, 20],⟨areaIndex (2,3,8),true,(355521/1000000)⟩⟩, .regular ⟨.polynomial 51,[41, 15, 20],⟨areaIndex (2,8,9),true,(4971/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(4971/15625)⟩, ⟨areaIndex (2,3,8),true,(355521/1000000)⟩, ⟨areaIndex (2,3,5),true,(190249/250000)⟩,
   ⟨areaIndex (1,5,7),true,(100491/200000)⟩, ⟨areaIndex (1,2,3),true,(541637/1000000)⟩, ⟨areaIndex (0,5,9),true,(65977/125000)⟩,
   ⟨areaIndex (0,5,7),true,(406009/1000000)⟩, ⟨areaIndex (0,3,8),false,(23129/125000)⟩, ⟨areaIndex (0,2,9),true,(273133/500000)⟩,
   ⟨areaIndex (0,2,7),false,(382571/1000000)⟩, ⟨areaIndex (0,2,3),true,(765453/1000000)⟩, ⟨areaIndex (2,5,9),true,(28433/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[4, 29, 28, 309, 247],⟨areaIndex (1,2,7),true,(114113/500000)⟩⟩, .regular ⟨.polynomial 8,[310, 12, 308, 30, 248],⟨areaIndex (2,7,9),true,(25669/250000)⟩⟩,
   .regular ⟨.polynomial 42,[334, 13, 7, 30, 280],⟨areaIndex (0,2,5),true,(22373/62500)⟩⟩, .regular ⟨.polynomial 56,[31, 296, 6, 306, 30],⟨areaIndex (1,5,8),true,(6479/25000)⟩⟩,
   .regular ⟨.polynomial 43,[307, 41, 15, 297, 31],⟨areaIndex (5,8,9),true,(62231/250000)⟩⟩, .regular ⟨.polynomial 57,[25, 300, 29, 316, 22],⟨areaIndex (0,7,9),true,(164681/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 35, 12, 315, 21],⟨areaIndex (0,2,7),true,(36243/125000)⟩⟩, .regular ⟨.polynomial 44,[31, 36, 13, 316, 16],⟨areaIndex (3,5,7),true,(99179/250000)⟩⟩,
   .regular ⟨.polynomial 11,[334, 8, 327, 9, 34],⟨areaIndex (3,8,9),true,(147769/1000000)⟩⟩, .regular ⟨.polynomial 52,[335, 302, 32, 48, 22],⟨areaIndex (0,5,8),true,(203771/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 33, 39, 336, 319, 0, 25],⟨areaIndex (0,2,8),true,(54487/200000)⟩⟩, .regular ⟨.polynomial 46,[40, 330, 304, 19, 314, 5, 295],⟨areaIndex (2,7,8),true,(21333/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(21333/200000)⟩, ⟨areaIndex (0,2,8),true,(54487/200000)⟩, ⟨areaIndex (0,5,8),true,(203771/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(147769/1000000)⟩, ⟨areaIndex (3,5,7),true,(99179/250000)⟩, ⟨areaIndex (0,2,7),true,(36243/125000)⟩,
   ⟨areaIndex (0,7,9),true,(164681/1000000)⟩, ⟨areaIndex (5,8,9),true,(62231/250000)⟩, ⟨areaIndex (1,5,8),true,(6479/25000)⟩,
   ⟨areaIndex (0,2,5),true,(22373/62500)⟩, ⟨areaIndex (2,7,9),true,(25669/250000)⟩, ⟨areaIndex (1,2,7),true,(114113/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 15,[22, 323, 319, 32, 45, 11, 299],⟨areaIndex (1,3,7),true,(29039/125000)⟩⟩, .regular ⟨.polynomial 58,[49, 316, 329, 10, 339, 41, 260],⟨areaIndex (0,1,8),true,(122501/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 307, 323, 4, 38, 317, 23],⟨areaIndex (3,5,8),true,(165501/500000)⟩⟩, .regular ⟨.polynomial 18,[349, 310, 25, 326, 51, 13, 298],⟨areaIndex (0,7,9),true,(20851/125000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 327, 333, 14, 44, 311, 299],⟨areaIndex (5,7,9),true,(3613/12500)⟩⟩, .regular ⟨.polynomial 59,[3, 343, 333],⟨areaIndex (0,1,3),true,(308501/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 42, 327],⟨areaIndex (0,2,3),true,(775353/1000000)⟩⟩, .regular ⟨.polynomial 53,[26, 9, 4],⟨areaIndex (0,3,5),true,(349741/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[346, 339, 11],⟨areaIndex (0,3,9),true,(333769/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 8, 330],⟨areaIndex (1,2,3),true,(276769/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 47, 315],⟨areaIndex (1,5,7),true,(100981/200000)⟩⟩, .regular ⟨.polynomial 24,[332, 11, 45],⟨areaIndex (2,3,8),true,(357639/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(357639/1000000)⟩, ⟨areaIndex (1,5,7),true,(100981/200000)⟩, ⟨areaIndex (1,2,3),true,(276769/500000)⟩,
   ⟨areaIndex (0,3,9),true,(333769/1000000)⟩, ⟨areaIndex (0,3,5),true,(349741/1000000)⟩, ⟨areaIndex (0,2,3),true,(775353/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(308501/1000000)⟩, ⟨areaIndex (5,7,9),true,(3613/12500)⟩, ⟨areaIndex (0,7,9),true,(20851/125000)⟩,
   ⟨areaIndex (3,5,8),true,(165501/500000)⟩, ⟨areaIndex (0,1,8),true,(122501/1000000)⟩, ⟨areaIndex (1,3,7),true,(29039/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 48,[327, 12, 317],⟨areaIndex (2,5,7),true,(58533/200000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(276769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[316, 335, 50, 19, 23, 273],⟨areaIndex (2,5,7),false,(72283/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[317, 3, 353, 16, 317],⟨areaIndex (0,2,8),false,(417341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,7, false⟩,[312, 23, 347, 18, 48, 5, 339],⟨areaIndex (1,7,8),true,(31211/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[310, 27, 340, 28, 11, 10, 8],⟨areaIndex (0,3,7),true,(400013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[311, 28, 341, 29, 16, 19, 349],⟨areaIndex (0,7,8),true,(32421/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[312, 29, 342, 30, 347, 7, 22],⟨areaIndex (3,7,8),true,(162049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[312, 17, 28, 348, 343, 327, 15],⟨areaIndex (7,8,9),true,(55707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[280, 25, 8, 342, 367, 15, 365],⟨areaIndex (0,1,7),true,(20317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[281, 26, 9, 343, 324, 14],⟨areaIndex (0,3,7),false,(231523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[282, 27, 10, 344, 13, 9],⟨areaIndex (1,2,7),true,(235369/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(235369/1000000)⟩, ⟨areaIndex (0,3,7),false,(231523/500000)⟩, ⟨areaIndex (0,1,7),true,(20317/125000)⟩,
   ⟨areaIndex (7,8,9),true,(55707/500000)⟩, ⟨areaIndex (3,7,8),true,(162049/1000000)⟩, ⟨areaIndex (0,7,8),true,(32421/250000)⟩,
   ⟨areaIndex (0,3,7),true,(400013/1000000)⟩, ⟨areaIndex (1,7,8),true,(31211/200000)⟩, ⟨areaIndex (0,2,8),false,(417341/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(72283/200000)⟩, ⟨areaIndex (1,2,5),true,(276769/500000)⟩, ⟨areaIndex (2,5,7),true,(58533/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[283, 28, 11, 345, 319, 353],⟨areaIndex (1,3,7),false,(155287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[284, 29, 12, 346, 344, 48],⟨areaIndex (2,7,9),true,(102893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[285, 30, 13, 347, 285],⟨areaIndex (3,5,7),false,(104267/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[286, 24, 342, 15, 13, 356],⟨areaIndex (1,5,8),true,(34221/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[13, 333, 28, 343, 349, 1],⟨areaIndex (3,7,8),false,(229103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 334, 29, 344, 52, 24],⟨areaIndex (5,8,9),true,(257287/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[335, 9],⟨areaIndex (2,5,9),true,(22227/31250)⟩⟩, .regular ⟨.polynomial 0,[36, 13, 352],⟨areaIndex (0,2,3),true,(782957/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[334, 14, 353],⟨areaIndex (0,2,7),false,(374967/1000000)⟩⟩, .regular ⟨.polynomial 33,[38, 29, 7],⟨areaIndex (0,2,9),true,(111929/200000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 15, 14],⟨areaIndex (0,3,8),false,(171313/1000000)⟩⟩, .regular ⟨.polynomial 35,[37, 16, 340],⟨areaIndex (0,5,7),true,(85291/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(85291/200000)⟩, ⟨areaIndex (0,3,8),false,(171313/1000000)⟩, ⟨areaIndex (0,2,9),true,(111929/200000)⟩,
   ⟨areaIndex (0,2,7),false,(374967/1000000)⟩, ⟨areaIndex (0,2,3),true,(782957/1000000)⟩, ⟨areaIndex (2,5,9),true,(22227/31250)⟩,
   ⟨areaIndex (5,8,9),true,(257287/1000000)⟩, ⟨areaIndex (3,7,8),false,(229103/1000000)⟩, ⟨areaIndex (1,5,8),true,(34221/125000)⟩,
   ⟨areaIndex (3,5,7),false,(104267/200000)⟩, ⟨areaIndex (2,7,9),true,(102893/1000000)⟩, ⟨areaIndex (1,3,7),false,(155287/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[38, 367, 6],⟨areaIndex (0,5,9),true,(277029/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 36, 358],⟨areaIndex (1,2,3),true,(560681/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 21, 343],⟨areaIndex (1,5,7),true,(522823/1000000)⟩⟩, .regular ⟨.polynomial 2,[360, 26, 43],⟨areaIndex (2,3,5),true,(782381/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[361, 40, 20],⟨areaIndex (2,3,8),true,(180857/500000)⟩⟩, .regular ⟨.polynomial 51,[41, 15, 20],⟨areaIndex (2,8,9),true,(80243/250000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 29, 28, 363, 301],⟨areaIndex (1,2,7),true,(118837/500000)⟩⟩, .regular ⟨.polynomial 61,[37, 362, 34, 5, 345],⟨areaIndex (1,3,9),true,(15541/62500)⟩⟩,
   .regular ⟨.polynomial 42,[388, 13, 7, 30, 334],⟨areaIndex (0,2,5),true,(383757/1000000)⟩⟩, .regular ⟨.polynomial 56,[31, 350, 6, 360, 30],⟨areaIndex (1,5,8),true,(276971/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 353, 28, 369, 21],⟨areaIndex (0,7,9),true,(42113/250000)⟩⟩, .regular ⟨.polynomial 44,[29, 34, 11, 368, 20],⟨areaIndex (0,2,7),true,(37579/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(37579/125000)⟩, ⟨areaIndex (0,7,9),true,(42113/250000)⟩, ⟨areaIndex (1,5,8),true,(276971/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(383757/1000000)⟩, ⟨areaIndex (1,3,9),true,(15541/62500)⟩, ⟨areaIndex (1,2,7),true,(118837/500000)⟩,
   ⟨areaIndex (2,8,9),true,(80243/250000)⟩, ⟨areaIndex (2,3,8),true,(180857/500000)⟩, ⟨areaIndex (2,3,5),true,(782381/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(522823/1000000)⟩, ⟨areaIndex (1,2,3),true,(560681/1000000)⟩, ⟨areaIndex (0,5,9),true,(277029/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[30, 35, 12, 369, 15],⟨areaIndex (3,5,7),true,(417983/1000000)⟩⟩, .regular ⟨.polynomial 62,[370, 44, 36, 356, 22],⟨areaIndex (2,7,9),true,(103769/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[388, 8, 381, 9, 34],⟨areaIndex (3,8,9),true,(152129/1000000)⟩⟩, .regular ⟨.polynomial 52,[389, 356, 32, 48, 22],⟨areaIndex (0,5,8),true,(45023/200000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 33, 39, 390, 373, 0, 25],⟨areaIndex (0,2,8),true,(57397/200000)⟩⟩, .regular ⟨.polynomial 46,[40, 384, 358, 19, 368, 6, 349],⟨areaIndex (2,7,8),true,(108717/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 377, 373, 32, 45, 11, 353],⟨areaIndex (1,3,7),true,(241007/1000000)⟩⟩, .regular ⟨.polynomial 58,[49, 370, 383, 10, 393, 41, 314],⟨areaIndex (0,1,8),true,(63869/500000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 361, 377, 4, 38, 371, 23],⟨areaIndex (3,5,8),true,(69847/200000)⟩⟩, .regular ⟨.polynomial 63,[364, 11, 380, 0, 13, 362, 32],⟨areaIndex (5,8,9),true,(261973/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[404, 365, 26, 381, 52, 8, 353],⟨areaIndex (0,7,9),true,(85299/500000)⟩⟩, .regular ⟨.polynomial 19,[19, 382, 388, 9, 45, 366, 354],⟨areaIndex (5,7,9),true,(295959/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(295959/1000000)⟩, ⟨areaIndex (0,7,9),true,(85299/500000)⟩, ⟨areaIndex (5,8,9),true,(261973/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(69847/200000)⟩, ⟨areaIndex (0,1,8),true,(63869/500000)⟩, ⟨areaIndex (1,3,7),true,(241007/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108717/1000000)⟩, ⟨areaIndex (0,2,8),true,(57397/200000)⟩, ⟨areaIndex (0,5,8),true,(45023/200000)⟩,
   ⟨areaIndex (3,8,9),true,(152129/1000000)⟩, ⟨areaIndex (2,7,9),true,(103769/1000000)⟩, ⟨areaIndex (3,5,7),true,(417983/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 59,[4, 398, 388],⟨areaIndex (0,1,3),true,(156869/500000)⟩⟩, .regular ⟨.polynomial 55,[13, 43, 382],⟨areaIndex (0,2,3),true,(158729/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 3, 12],⟨areaIndex (0,2,9),true,(574999/1000000)⟩⟩, .regular ⟨.polynomial 53,[28, 11, 6],⟨areaIndex (0,3,5),true,(403037/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[402, 395, 13],⟨areaIndex (0,3,9),true,(338129/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 10, 386],⟨areaIndex (1,2,3),true,(571681/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[394, 20, 9],⟨areaIndex (1,3,5),true,(359603/500000)⟩⟩, .regular ⟨.polynomial 60,[21, 50, 372],⟨areaIndex (1,5,7),true,(263013/500000)⟩⟩,
   .regular ⟨.polynomial 24,[389, 14, 48],⟨areaIndex (2,3,8),true,(181883/500000)⟩⟩, .regular ⟨.polynomial 48,[384, 15, 374],⟨areaIndex (2,5,7),true,(294717/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (1,2,5),true,(571681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[373, 392, 53, 23, 26, 330],⟨areaIndex (2,5,7),false,(175353/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(175353/500000)⟩, ⟨areaIndex (1,2,5),true,(571681/1000000)⟩, ⟨areaIndex (2,5,7),true,(294717/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(181883/500000)⟩, ⟨areaIndex (1,5,7),true,(263013/500000)⟩, ⟨areaIndex (1,3,5),true,(359603/500000)⟩,
   ⟨areaIndex (1,2,3),true,(571681/1000000)⟩, ⟨areaIndex (0,3,9),true,(338129/1000000)⟩, ⟨areaIndex (0,3,5),true,(403037/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(574999/1000000)⟩, ⟨areaIndex (0,2,3),true,(158729/200000)⟩, ⟨areaIndex (0,1,3),true,(156869/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[374, 3, 410, 19, 374],⟨areaIndex (0,2,8),false,(205607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,7, false⟩,[369, 15, 404, 21, 51, 5, 396],⟨areaIndex (1,7,8),true,(79991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[367, 24, 397, 31, 13, 12, 9],⟨areaIndex (0,3,7),true,(81513/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[368, 25, 398, 32, 19, 22, 406],⟨areaIndex (0,7,8),true,(133273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[369, 26, 399, 33, 404, 7, 25],⟨areaIndex (3,7,8),true,(83/500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[369, 20, 31, 405, 400, 384, 17],⟨areaIndex (7,8,9),true,(1751/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[337, 29, 8, 399, 424, 17, 422],⟨areaIndex (0,1,7),true,(6589/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[338, 30, 9, 400, 381, 15],⟨areaIndex (0,3,7),false,(227809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[339, 31, 10, 401, 14, 9],⟨areaIndex (1,2,7),true,(244377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[340, 32, 11, 402, 376, 14],⟨areaIndex (1,3,7),false,(61417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[341, 33, 12, 403, 341],⟨areaIndex (3,5,7),false,(519283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[342, 26, 398, 14, 12, 16],⟨areaIndex (1,5,8),true,(146933/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(146933/500000)⟩, ⟨areaIndex (3,5,7),false,(519283/1000000)⟩, ⟨areaIndex (1,3,7),false,(61417/200000)⟩,
   ⟨areaIndex (1,2,7),true,(244377/1000000)⟩, ⟨areaIndex (0,3,7),false,(227809/500000)⟩, ⟨areaIndex (0,1,7),true,(6589/40000)⟩,
   ⟨areaIndex (7,8,9),true,(1751/15625)⟩, ⟨areaIndex (3,7,8),true,(83/500)⟩, ⟨areaIndex (0,7,8),true,(133273/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(81513/200000)⟩, ⟨areaIndex (1,7,8),true,(79991/500000)⟩, ⟨areaIndex (0,2,8),false,(205607/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[12, 389, 30, 399, 405, 1],⟨areaIndex (3,7,8),false,(13701/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 390, 31, 400, 54, 25],⟨areaIndex (5,8,9),true,(133547/500000)⟩⟩,
   .regular ⟨.polynomial 31,[391, 8],⟨areaIndex (2,5,9),true,(355957/500000)⟩⟩, .regular ⟨.polynomial 0,[39, 12, 408],⟨areaIndex (0,2,3),true,(801197/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[390, 13, 409],⟨areaIndex (0,2,7),false,(73483/200000)⟩⟩, .regular ⟨.polynomial 50,[9, 13, 12],⟨areaIndex (0,3,8),false,(31269/200000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 14, 395],⟨areaIndex (0,5,7),true,(112847/250000)⟩⟩, .regular ⟨.polynomial 36,[39, 422, 5],⟨areaIndex (0,5,9),true,(585209/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 37, 413],⟨areaIndex (1,2,3),true,(36149/62500)⟩⟩, .regular ⟨.polynomial 65,[12, 416, 43],⟨areaIndex (1,2,9),true,(220573/500000)⟩⟩,
   .regular ⟨.polynomial 66,[422, 10, 37],⟨areaIndex (1,3,5),true,(736101/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 21, 400],⟨areaIndex (1,5,7),true,(17089/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(17089/31250)⟩, ⟨areaIndex (1,3,5),true,(736101/1000000)⟩, ⟨areaIndex (1,2,9),true,(220573/500000)⟩,
   ⟨areaIndex (1,2,3),true,(36149/62500)⟩, ⟨areaIndex (0,5,9),true,(585209/1000000)⟩, ⟨areaIndex (0,5,7),true,(112847/250000)⟩,
   ⟨areaIndex (0,3,8),false,(31269/200000)⟩, ⟨areaIndex (0,2,7),false,(73483/200000)⟩, ⟨areaIndex (0,2,3),true,(801197/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(355957/500000)⟩, ⟨areaIndex (5,8,9),true,(133547/500000)⟩, ⟨areaIndex (3,7,8),false,(13701/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 67,[27, 411, 39],⟨areaIndex (2,3,5),true,(806001/1000000)⟩⟩, .regular ⟨.polynomial 39,[418, 43, 20],⟨areaIndex (2,3,8),true,(367717/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 48, 20],⟨areaIndex (2,8,9),true,(6491/20000)⟩⟩, .regular ⟨.polynomial 40,[6, 29, 28, 420, 358],⟨areaIndex (1,2,7),true,(49311/200000)⟩⟩,
   .regular ⟨.polynomial 42,[444, 13, 8, 29, 390],⟨areaIndex (0,2,5),true,(25781/62500)⟩⟩, .regular ⟨.polynomial 56,[30, 406, 5, 416, 29],⟨areaIndex (1,5,8),true,(29661/100000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 409, 27, 425, 20],⟨areaIndex (0,7,9),true,(43329/250000)⟩⟩, .regular ⟨.polynomial 44,[28, 33, 12, 424, 20],⟨areaIndex (0,2,7),true,(39019/125000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 34, 13, 425, 15],⟨areaIndex (3,5,7),true,(220589/500000)⟩⟩, .regular ⟨.polynomial 68,[9, 412, 428, 0, 23],⟨areaIndex (5,7,9),true,(299221/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[427, 0, 36, 413, 23],⟨areaIndex (2,7,9),true,(10637/100000)⟩⟩, .regular ⟨.polynomial 11,[445, 8, 438, 9, 34],⟨areaIndex (3,8,9),true,(78281/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(78281/500000)⟩, ⟨areaIndex (2,7,9),true,(10637/100000)⟩, ⟨areaIndex (5,7,9),true,(299221/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(220589/500000)⟩, ⟨areaIndex (0,2,7),true,(39019/125000)⟩, ⟨areaIndex (0,7,9),true,(43329/250000)⟩,
   ⟨areaIndex (1,5,8),true,(29661/100000)⟩, ⟨areaIndex (0,2,5),true,(25781/62500)⟩, ⟨areaIndex (1,2,7),true,(49311/200000)⟩,
   ⟨areaIndex (2,8,9),true,(6491/20000)⟩, ⟨areaIndex (2,3,8),true,(367717/1000000)⟩, ⟨areaIndex (2,3,5),true,(806001/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 52,[446, 413, 32, 51, 23],⟨areaIndex (0,5,8),true,(62943/250000)⟩⟩, .regular ⟨.polynomial 69,[16, 440, 428, 53, 15, 447, 36],⟨areaIndex (1,3,9),true,(51893/200000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 34, 40, 448, 431, 1, 27],⟨areaIndex (0,2,8),true,(304731/1000000)⟩⟩, .regular ⟨.polynomial 46,[41, 442, 416, 48, 426, 8, 407],⟨areaIndex (2,7,8),true,(111089/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 435, 431, 33, 47, 12, 411],⟨areaIndex (1,3,7),true,(49913/200000)⟩⟩, .regular ⟨.polynomial 58,[52, 428, 441, 12, 451, 42, 372],⟨areaIndex (0,1,8),true,(66541/500000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 429, 37, 43, 442, 44, 373],⟨areaIndex (1,7,8),true,(80219/500000)⟩⟩, .regular ⟨.polynomial 16,[27, 420, 436, 6, 40, 430, 26],⟨areaIndex (3,5,8),true,(36969/100000)⟩⟩,
   .regular ⟨.polynomial 63,[423, 14, 439, 0, 6, 421, 34],⟨areaIndex (5,8,9),true,(56073/200000)⟩⟩, .regular ⟨.polynomial 19,[20, 440, 22, 10, 46, 424, 412],⟨areaIndex (5,7,9),true,(310331/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 456, 446],⟨areaIndex (0,1,3),true,(159541/500000)⟩⟩, .regular ⟨.polynomial 55,[15, 44, 440],⟨areaIndex (0,2,3),true,(812717/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(812717/1000000)⟩, ⟨areaIndex (0,1,3),true,(159541/500000)⟩, ⟨areaIndex (5,7,9),true,(310331/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(56073/200000)⟩, ⟨areaIndex (3,5,8),true,(36969/100000)⟩, ⟨areaIndex (1,7,8),true,(80219/500000)⟩,
   ⟨areaIndex (0,1,8),true,(66541/500000)⟩, ⟨areaIndex (1,3,7),true,(49913/200000)⟩, ⟨areaIndex (2,7,8),true,(111089/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(304731/1000000)⟩, ⟨areaIndex (1,3,9),true,(51893/200000)⟩, ⟨areaIndex (0,5,8),true,(62943/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 71,[16, 29, 48],⟨areaIndex (0,2,5),true,(206417/500000)⟩⟩, .regular ⟨.polynomial 53,[31, 12, 5],⟨areaIndex (0,3,5),true,(465117/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[460, 453, 14],⟨areaIndex (0,3,9),true,(171281/500000)⟩⟩, .regular ⟨.polynomial 23,[23, 10, 444],⟨areaIndex (1,2,3),true,(1841/3125)⟩⟩,
   .regular ⟨.polynomial 64,[452, 22, 8],⟨areaIndex (1,3,5),true,(7593/10000)⟩⟩, .regular ⟨.polynomial 60,[23, 10, 430],⟨areaIndex (1,5,7),true,(17189/31250)⟩⟩,
   .regular ⟨.polynomial 24,[447, 14, 49],⟨areaIndex (2,3,8),true,(370089/1000000)⟩⟩, .regular ⟨.polynomial 48,[442, 15, 432],⟨areaIndex (2,5,7),true,(297089/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 21, 10],⟨areaIndex (2,5,9),true,(71379/100000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(1841/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[432, 451, 55, 26, 9, 389],⟨areaIndex (2,5,7),false,(339699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,7, false⟩,[427, 14, 462, 22, 52, 5, 454],⟨areaIndex (1,7,8),true,(41177/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(41177/250000)⟩, ⟨areaIndex (2,5,7),false,(339699/1000000)⟩, ⟨areaIndex (1,2,5),true,(1841/3125)⟩,
   ⟨areaIndex (2,5,9),true,(71379/100000)⟩, ⟨areaIndex (2,5,7),true,(297089/1000000)⟩, ⟨areaIndex (2,3,8),true,(370089/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(17189/31250)⟩, ⟨areaIndex (1,3,5),true,(7593/10000)⟩, ⟨areaIndex (1,2,3),true,(1841/3125)⟩,
   ⟨areaIndex (0,3,9),true,(171281/500000)⟩, ⟨areaIndex (0,3,5),true,(465117/1000000)⟩, ⟨areaIndex (0,2,5),true,(206417/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[425, 25, 455, 32, 13, 12, 9],⟨areaIndex (0,3,7),true,(41527/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[426, 26, 456, 33, 19, 22, 464],⟨areaIndex (0,7,8),true,(13757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[427, 27, 457, 34, 462, 7, 26],⟨areaIndex (3,7,8),true,(34021/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[394, 30, 7, 456, 481, 16, 479],⟨areaIndex (0,1,7),true,(167053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[395, 31, 8, 457, 438, 14],⟨areaIndex (0,3,7),false,(223491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[396, 32, 9, 458, 13, 7],⟨areaIndex (1,2,7),true,(63343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[397, 33, 10, 459, 433, 13],⟨areaIndex (1,3,7),false,(150617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[398, 34, 11, 460, 398],⟨areaIndex (3,5,7),false,(516911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[399, 24, 455, 13, 10, 15],⟨areaIndex (1,5,8),true,(158989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[10, 446, 29, 456, 462, 1],⟨areaIndex (3,7,8),false,(208419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 447, 30, 457, 13, 24],⟨areaIndex (5,8,9),true,(2243/8000)⟩⟩, .regular ⟨.polynomial 0,[39, 10, 464],⟨areaIndex (0,2,3),true,(410211/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(410211/500000)⟩, ⟨areaIndex (5,8,9),true,(2243/8000)⟩, ⟨areaIndex (3,7,8),false,(208419/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(158989/500000)⟩, ⟨areaIndex (3,5,7),false,(516911/1000000)⟩, ⟨areaIndex (1,3,7),false,(150617/500000)⟩,
   ⟨areaIndex (1,2,7),true,(63343/250000)⟩, ⟨areaIndex (0,3,7),false,(223491/500000)⟩, ⟨areaIndex (0,1,7),true,(167053/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(34021/200000)⟩, ⟨areaIndex (0,7,8),true,(13757/100000)⟩, ⟨areaIndex (0,3,7),true,(41527/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 0,[446, 11, 465],⟨areaIndex (0,2,7),false,(35971/100000)⟩⟩, .regular ⟨.polynomial 50,[8, 11, 10],⟨areaIndex (0,3,8),false,(139307/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 12, 451],⟨areaIndex (0,5,7),true,(241171/500000)⟩⟩, .regular ⟨.polynomial 36,[38, 478, 4],⟨areaIndex (0,5,9),true,(625147/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 35, 469],⟨areaIndex (1,2,3),true,(595937/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 17, 454],⟨areaIndex (1,5,7),true,(287843/500000)⟩⟩,
   .regular ⟨.polynomial 67,[23, 465, 34],⟨areaIndex (2,3,5),true,(832779/1000000)⟩⟩, .regular ⟨.polynomial 39,[472, 39, 16],⟨areaIndex (2,3,8),true,(187097/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 24, 22, 473, 411],⟨areaIndex (1,2,7),true,(51121/200000)⟩⟩, .regular ⟨.polynomial 42,[497, 24, 5, 23, 443],⟨areaIndex (0,2,5),true,(447397/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 461, 21, 477, 15],⟨areaIndex (0,7,9),true,(8989/50000)⟩⟩, .regular ⟨.polynomial 44,[22, 27, 8, 476, 15],⟨areaIndex (0,2,7),true,(81363/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(81363/250000)⟩, ⟨areaIndex (0,7,9),true,(8989/50000)⟩, ⟨areaIndex (0,2,5),true,(447397/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(51121/200000)⟩, ⟨areaIndex (2,3,8),true,(187097/500000)⟩, ⟨areaIndex (2,3,5),true,(832779/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(287843/500000)⟩, ⟨areaIndex (1,2,3),true,(595937/1000000)⟩, ⟨areaIndex (0,5,9),true,(625147/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(241171/500000)⟩, ⟨areaIndex (0,3,8),false,(139307/1000000)⟩, ⟨areaIndex (0,2,7),false,(35971/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[23, 28, 9, 477, 11],⟨areaIndex (3,5,7),true,(233841/500000)⟩⟩, .regular ⟨.polynomial 72,[24, 462, 23, 0, 15],⟨areaIndex (0,5,7),true,(247/500)⟩⟩,
   .regular ⟨.polynomial 68,[8, 465, 481, 1, 19],⟨areaIndex (5,7,9),true,(322119/1000000)⟩⟩, .regular ⟨.polynomial 62,[480, 0, 31, 466, 19],⟨areaIndex (2,7,9),true,(27851/250000)⟩⟩,
   .regular ⟨.polynomial 52,[498, 465, 26, 44, 18],⟨areaIndex (0,5,8),true,(285517/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 27, 33, 499, 482, 0, 21],⟨areaIndex (0,2,8),true,(163227/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 7, 34, 39, 483, 14, 22],⟨areaIndex (0,2,9),true,(299497/500000)⟩⟩, .regular ⟨.polynomial 46,[35, 494, 468, 0, 478, 8, 459],⟨areaIndex (2,7,8),true,(57293/500000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 479, 492, 10, 502, 34, 423],⟨areaIndex (0,1,8),true,(138997/1000000)⟩⟩, .regular ⟨.polynomial 73,[503, 5, 496, 486, 42, 1, 20],⟨areaIndex (3,8,9),true,(16197/100000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 471, 487, 5, 33, 481, 21],⟨areaIndex (3,5,8),true,(78659/200000)⟩⟩, .regular ⟨.polynomial 59,[2, 505, 495],⟨areaIndex (0,1,3),true,(324997/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(324997/1000000)⟩, ⟨areaIndex (3,5,8),true,(78659/200000)⟩, ⟨areaIndex (3,8,9),true,(16197/100000)⟩,
   ⟨areaIndex (0,1,8),true,(138997/1000000)⟩, ⟨areaIndex (2,7,8),true,(57293/500000)⟩, ⟨areaIndex (0,2,9),true,(299497/500000)⟩,
   ⟨areaIndex (0,2,8),true,(163227/500000)⟩, ⟨areaIndex (0,5,8),true,(285517/1000000)⟩, ⟨areaIndex (2,7,9),true,(27851/250000)⟩,
   ⟨areaIndex (5,7,9),true,(322119/1000000)⟩, ⟨areaIndex (0,5,7),true,(247/500)⟩, ⟨areaIndex (3,5,7),true,(233841/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 55,[12, 35, 489],⟨areaIndex (0,2,3),true,(416861/500000)⟩⟩, .regular ⟨.polynomial 71,[13, 11, 38],⟨areaIndex (0,2,5),true,(479753/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 9, 3],⟨areaIndex (0,3,5),true,(107901/200000)⟩⟩, .regular ⟨.polynomial 22,[509, 502, 5],⟨areaIndex (0,3,9),true,(34797/100000)⟩⟩,
   .regular ⟨.polynomial 74,[20, 487, 5],⟨areaIndex (2,3,5),true,(860489/1000000)⟩⟩, .regular ⟨.polynomial 48,[488, 9, 478],⟨areaIndex (2,5,7),true,(150293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[476, 495, 41, 18, 4, 433],⟨areaIndex (2,5,7),false,(162239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[477, 496, 42, 19, 4, 2],⟨areaIndex (3,5,7),true,(469491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[469, 16, 499, 23, 8, 7, 4],⟨areaIndex (0,3,7),true,(8479/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[470, 17, 500, 24, 12, 15, 508],⟨areaIndex (0,7,8),true,(14293/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[437, 2, 4, 499, 437],⟨areaIndex (3,5,7),false,(256707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[4, 484, 15, 494, 500, 0],⟨areaIndex (3,7,8),false,(24057/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(24057/125000)⟩, ⟨areaIndex (3,5,7),false,(256707/500000)⟩, ⟨areaIndex (0,7,8),true,(14293/100000)⟩,
   ⟨areaIndex (0,3,7),true,(8479/20000)⟩, ⟨areaIndex (3,5,7),true,(469491/1000000)⟩, ⟨areaIndex (2,5,7),false,(162239/500000)⟩,
   ⟨areaIndex (2,5,7),true,(150293/500000)⟩, ⟨areaIndex (2,3,5),true,(860489/1000000)⟩, ⟨areaIndex (0,3,9),true,(34797/100000)⟩,
   ⟨areaIndex (0,3,5),true,(107901/200000)⟩, ⟨areaIndex (0,2,5),true,(479753/1000000)⟩, ⟨areaIndex (0,2,3),true,(416861/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 0,[482, 3, 501],⟨areaIndex (0,2,7),false,(35103/100000)⟩⟩, .regular ⟨.polynomial 35,[20, 3, 486],⟨areaIndex (0,5,7),true,(521447/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 8, 0, 503, 3],⟨areaIndex (0,2,7),true,(342663/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 4, 6, 9, 504],⟨areaIndex (0,5,7),false,(283819/500000)⟩⟩,
   .regular ⟨.polynomial 75,[3, 4, 6, 505, 7],⟨areaIndex (2,7,8),false,(16/125)⟩⟩, .regular ⟨.polynomial 76,[2, 490, 7, 11, 0],⟨areaIndex (0,5,7),true,(146153/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(146153/250000)⟩, ⟨areaIndex (2,7,8),false,(16/125)⟩, ⟨areaIndex (0,5,7),false,(283819/500000)⟩,
   ⟨areaIndex (0,2,7),true,(342663/1000000)⟩, ⟨areaIndex (0,5,7),true,(521447/1000000)⟩, ⟨areaIndex (0,2,7),false,(35103/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,5,7)) (low := (146153/250000))
    (high := (283819/500000)) hb40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmpStage0
