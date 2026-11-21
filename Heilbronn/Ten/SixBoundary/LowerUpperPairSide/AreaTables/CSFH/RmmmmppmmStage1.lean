module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((177819/1000000),(7689/10000)), ((113113/1000000),(201211/500000)), ((18887/40000),(881577/1000000)), ((61113/100000),(907/1000)), ((113113/1000000),(81589/100000)), ((305557/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16817/40000),(34213/40000)), ((14679/100000),(2921/5000)), ((206113/1000000),(134061/200000)), ((16553/50000),(76847/100000)), ((807113/1000000),(1)), ((15127/125000),(296213/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(281619862081/500000000000)⟩, ⟨areaIndex (2,4,9),false,(185135666103/250000000000)⟩, ⟨areaIndex (2,3,8),false,(70365037081/100000000000)⟩,
   ⟨areaIndex (2,3,5),false,(38243509/40000000)⟩, ⟨areaIndex (2,3,4),false,(426747117/500000000)⟩, ⟨areaIndex (1,4,9),false,(886887/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(989480491/1000000000)⟩, ⟨areaIndex (1,2,9),false,(14226814177/31250000000)⟩, ⟨areaIndex (1,2,4),false,(48029/62500)⟩,
   ⟨areaIndex (0,3,9),false,(12281/15625)⟩, ⟨areaIndex (0,2,9),false,(13711467781/20000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,9),false,(374469248219/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(38194738113/62500000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(118425591/1000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (281619862081/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (185135666103/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (70365037081/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (38243509/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (426747117/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (886887/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989480491/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (14226814177/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48029/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (12281/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (13711467781/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (374469248219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38194738113/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (118425591/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 2 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 7 0 2 3 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,1,7,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 4 3 5 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 1 2 3 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 55, 30],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 37, 34],⟨areaIndex (4,8,9),false,(514887/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 32, 27],⟨areaIndex (3,5,7),false,(96261/125000)⟩⟩, .regular ⟨.polynomial 3,[61, 46, 57, 54, 12],⟨areaIndex (0,2,8),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 28, 0, 34, 6],⟨areaIndex (0,2,7),true,(5347/50000)⟩⟩, .regular ⟨.polynomial 5,[36, 32, 35, 33, 9],⟨areaIndex (2,5,7),true,(106021/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 35, 57, 37, 17],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 7,[43, 29, 40, 33, 5],⟨areaIndex (1,2,8),true,(100787/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 42, 52, 43, 20],⟨areaIndex (4,7,9),true,(120823/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 60, 23, 67, 33, 61, 8],⟨areaIndex (2,5,8),true,(117861/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 54, 37, 60, 40, 57, 20],⟨areaIndex (3,4,7),true,(113541/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 68, 55, 52, 70, 38, 12],⟨areaIndex (0,1,7),true,(105113/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(105113/1000000)⟩, ⟨areaIndex (3,4,7),true,(113541/1000000)⟩, ⟨areaIndex (2,5,8),true,(117861/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(120823/1000000)⟩, ⟨areaIndex (1,2,8),true,(100787/1000000)⟩, ⟨areaIndex (3,5,8),true,(101599/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(106021/1000000)⟩, ⟨areaIndex (0,2,7),true,(5347/50000)⟩, ⟨areaIndex (0,2,8),true,(14391/125000)⟩,
   ⟨areaIndex (3,5,7),false,(96261/125000)⟩, ⟨areaIndex (4,8,9),false,(514887/1000000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 26, 41, 58, 63, 6, 9],⟨areaIndex (0,2,8),true,(32577/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 57, 47],⟨areaIndex (0,1,9),true,(291113/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[25, 9, 44],⟨areaIndex (0,3,7),false,(345353/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 63, 41],⟨areaIndex (0,2,4),true,(79077/250000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 52, 42],⟨areaIndex (1,2,4),true,(286787/1000000)⟩⟩, .regular ⟨.polynomial 17,[47, 44, 6],⟨areaIndex (2,3,4),true,(299541/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 8, 34],⟨areaIndex (2,4,5),true,(303861/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 42, 10],⟨areaIndex (2,4,9),true,(306823/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 38, 34],⟨areaIndex (3,5,7),true,(287599/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,9),false,(696139/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(693177/1000000)⟩⟩, .regular ⟨.polynomial 22,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(693177/1000000)⟩, ⟨areaIndex (2,4,9),false,(696139/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(287599/1000000)⟩, ⟨areaIndex (2,4,9),true,(306823/1000000)⟩, ⟨areaIndex (2,4,5),true,(303861/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(299541/1000000)⟩, ⟨areaIndex (1,2,4),true,(286787/1000000)⟩, ⟨areaIndex (0,2,4),true,(79077/250000)⟩,
   ⟨areaIndex (0,3,7),false,(345353/500000)⟩, ⟨areaIndex (0,1,9),true,(291113/1000000)⟩, ⟨areaIndex (0,2,8),true,(32577/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,3,4),false,(696139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[37, 50, 71, 22, 80, 9, 46],⟨areaIndex (3,4,7),true,(62233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[13, 46, 73, 79, 77, 49, 45],⟨areaIndex (4,5,8),true,(118043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[2, 1, 56, 59, 87, 13],⟨areaIndex (0,2,7),true,(134971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[3, 2, 57, 60, 41, 83],⟨areaIndex (0,3,7),false,(127371/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 3, 58, 61, 62, 12],⟨areaIndex (2,5,7),true,(33327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 4, 59, 62, 7, 53],⟨areaIndex (3,5,7),false,(652237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 5, 60, 63, 10, 7],⟨areaIndex (4,5,7),false,(548849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 27, 24, 63, 96, 95, 94],⟨areaIndex (0,1,8),true,(117169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[35, 48, 58, 59, 97, 0, 21],⟨areaIndex (0,1,7),true,(64851/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64851/500000)⟩, ⟨areaIndex (0,1,8),true,(117169/1000000)⟩, ⟨areaIndex (4,5,7),false,(548849/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(652237/1000000)⟩, ⟨areaIndex (2,5,7),true,(33327/250000)⟩, ⟨areaIndex (0,3,7),false,(127371/200000)⟩,
   ⟨areaIndex (0,2,7),true,(134971/1000000)⟩, ⟨areaIndex (4,5,8),true,(118043/1000000)⟩, ⟨areaIndex (3,4,7),true,(62233/500000)⟩,
   ⟨areaIndex (2,3,4),false,(696139/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[36, 49, 59, 60, 18, 56, 55],⟨areaIndex (3,4,7),true,(127103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 51, 55, 30, 95, 93, 7],⟨areaIndex (0,2,8),true,(11577/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 52, 56, 31, 69, 6],⟨areaIndex (2,5,8),true,(2993/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 53, 54, 10, 22, 15, 79],⟨areaIndex (1,2,8),true,(157353/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 84, 74],⟨areaIndex (0,1,9),true,(157851/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 89, 67],⟨areaIndex (0,2,4),true,(11601/31250)⟩⟩,
   .regular ⟨.polynomial 27,[2, 78, 68],⟨areaIndex (1,2,4),true,(343353/1000000)⟩⟩, .regular ⟨.polynomial 28,[73, 70, 6],⟨areaIndex (2,3,4),true,(313103/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[70, 5, 15],⟨areaIndex (2,4,5),true,(330763/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 60, 59],⟨areaIndex (4,5,7),true,(304043/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[77, 73, 76, 1, 19],⟨areaIndex (2,5,7),true,(68451/500000)⟩⟩, .regular ⟨.polynomial 31,[103, 68, 96, 78, 24],⟨areaIndex (0,3,5),true,(105587/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(105587/1000000)⟩, ⟨areaIndex (2,5,7),true,(68451/500000)⟩, ⟨areaIndex (4,5,7),true,(304043/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(330763/1000000)⟩, ⟨areaIndex (2,3,4),true,(313103/1000000)⟩, ⟨areaIndex (1,2,4),true,(343353/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(11601/31250)⟩, ⟨areaIndex (0,1,9),true,(157851/500000)⟩, ⟨areaIndex (1,2,8),true,(157353/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2993/25000)⟩, ⟨areaIndex (0,2,8),true,(11577/62500)⟩, ⟨areaIndex (3,4,7),true,(127103/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[1, 99, 62, 106, 72, 0, 17],⟨areaIndex (2,5,8),true,(27351/200000)⟩⟩, .regular ⟨.polynomial 11,[83, 7, 93, 6, 8, 76, 27],⟨areaIndex (0,1,7),true,(3441/25000)⟩⟩,
   .regular ⟨.polynomial 32,[29, 76, 64, 6, 43, 77, 27],⟨areaIndex (3,7,8),true,(5889/62500)⟩⟩, .regular ⟨.polynomial 13,[1, 95, 85],⟨areaIndex (0,1,9),true,(8091/25000)⟩⟩,
   .regular ⟨.polynomial 33,[82, 76, 1],⟨areaIndex (2,3,8),true,(8757/31250)⟩⟩, .regular ⟨.polynomial 18,[79, 4, 24],⟨areaIndex (2,4,5),true,(173899/500000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(326101/500000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (2,4,5),false,(686897/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(326101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[68, 4, 108, 19, 9, 88],⟨areaIndex (3,5,8),true,(105687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 7, 103, 109, 107, 79, 12],⟨areaIndex (4,5,8),true,(61909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[67, 85, 95, 19, 66, 4],⟨areaIndex (2,8,9),false,(274719/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(274719/500000)⟩, ⟨areaIndex (4,5,8),true,(61909/500000)⟩, ⟨areaIndex (3,5,8),true,(105687/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(326101/500000)⟩, ⟨areaIndex (2,4,5),false,(686897/1000000)⟩, ⟨areaIndex (2,4,9),false,(326101/500000)⟩,
   ⟨areaIndex (2,4,5),true,(173899/500000)⟩, ⟨areaIndex (2,3,8),true,(8757/31250)⟩, ⟨areaIndex (0,1,9),true,(8091/25000)⟩,
   ⟨areaIndex (3,7,8),true,(5889/62500)⟩, ⟨areaIndex (0,1,7),true,(3441/25000)⟩, ⟨areaIndex (2,5,8),true,(27351/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 23, 87, 90, 118, 18],⟨areaIndex (0,2,7),true,(30379/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 24, 88, 91, 72, 114],⟨areaIndex (0,3,7),false,(309879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 25, 89, 92, 37, 83],⟨areaIndex (3,5,7),false,(317537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 26, 90, 93, 7, 37],⟨areaIndex (4,5,7),false,(534637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 77, 87, 88, 20, 84, 83],⟨areaIndex (3,4,7),true,(26051/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 79, 14, 7, 123, 121, 4],⟨areaIndex (0,2,8),true,(190811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 80, 81, 7, 23, 42, 106],⟨areaIndex (1,2,8),true,(168903/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 115, 93],⟨areaIndex (0,2,4),true,(376811/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 104, 94],⟨areaIndex (1,2,4),true,(354903/1000000)⟩⟩, .regular ⟨.polynomial 28,[99, 96, 4],⟨areaIndex (2,3,4),true,(63251/200000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 21, 11],⟨areaIndex (2,4,5),true,(353573/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 20, 85],⟨areaIndex (3,5,7),true,(292911/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(292911/1000000)⟩, ⟨areaIndex (2,4,5),true,(353573/1000000)⟩, ⟨areaIndex (2,3,4),true,(63251/200000)⟩,
   ⟨areaIndex (1,2,4),true,(354903/1000000)⟩, ⟨areaIndex (0,2,4),true,(376811/1000000)⟩, ⟨areaIndex (1,2,8),true,(168903/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(190811/1000000)⟩, ⟨areaIndex (3,4,7),true,(26051/200000)⟩, ⟨areaIndex (4,5,7),false,(534637/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(317537/500000)⟩, ⟨areaIndex (0,3,7),false,(309879/500000)⟩, ⟨areaIndex (0,2,7),true,(30379/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 30,[13, 87, 86],⟨areaIndex (4,5,7),true,(154909/500000)⟩⟩, .regular ⟨.polynomial 5,[104, 100, 103, 2, 16],⟨areaIndex (2,5,7),true,(149377/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 105, 26, 50, 80],⟨areaIndex (0,2,5),true,(19/200)⟩⟩, .regular ⟨.polynomial 31,[0, 96, 124, 106, 19],⟨areaIndex (0,3,5),true,(106823/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 127, 90, 134, 100, 0, 14],⟨areaIndex (2,5,8),true,(28517/200000)⟩⟩, .regular ⟨.polynomial 11,[111, 9, 121, 8, 25, 104, 22],⟨areaIndex (0,1,7),true,(75243/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 104, 92, 8, 20, 105, 22],⟨areaIndex (3,7,8),true,(19357/200000)⟩⟩, .regular ⟨.polynomial 13,[1, 123, 113],⟨areaIndex (0,1,9),true,(168243/500000)⟩⟩,
   .regular ⟨.polynomial 33,[110, 104, 1],⟨areaIndex (2,3,8),true,(56557/200000)⟩⟩, .regular ⟨.polynomial 18,[107, 4, 22],⟨areaIndex (2,4,5),true,(359403/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(640597/1000000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (2,4,5),false,(136749/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(136749/200000)⟩, ⟨areaIndex (2,4,9),false,(640597/1000000)⟩, ⟨areaIndex (2,4,5),true,(359403/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(56557/200000)⟩, ⟨areaIndex (0,1,9),true,(168243/500000)⟩, ⟨areaIndex (3,7,8),true,(19357/200000)⟩,
   ⟨areaIndex (0,1,7),true,(75243/500000)⟩, ⟨areaIndex (2,5,8),true,(28517/200000)⟩, ⟨areaIndex (0,3,5),true,(106823/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19/200)⟩, ⟨areaIndex (2,5,7),true,(149377/1000000)⟩, ⟨areaIndex (4,5,7),true,(154909/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(640597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[96, 4, 136, 19, 9, 116],⟨areaIndex (3,5,8),true,(106383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[24, 7, 131, 137, 135, 107, 13],⟨areaIndex (4,5,8),true,(25107/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[95, 113, 123, 20, 94, 4],⟨areaIndex (2,8,9),false,(270321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 23, 115, 118, 146, 20],⟨areaIndex (0,2,7),true,(155457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 24, 116, 119, 100, 142],⟨areaIndex (0,3,7),false,(614851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 25, 117, 120, 65, 111],⟨areaIndex (3,5,7),false,(157537/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 26, 118, 121, 7, 65],⟨areaIndex (4,5,7),false,(529641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 105, 115, 116, 22, 112, 111],⟨areaIndex (3,4,7),true,(131403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 107, 14, 7, 151, 18, 4],⟨areaIndex (0,2,8),true,(193609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 108, 109, 7, 25, 70, 134],⟨areaIndex (1,2,8),true,(171647/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 143, 121],⟨areaIndex (0,2,4),true,(379609/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(379609/1000000)⟩, ⟨areaIndex (1,2,8),true,(171647/1000000)⟩, ⟨areaIndex (0,2,8),true,(193609/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(131403/1000000)⟩, ⟨areaIndex (4,5,7),false,(529641/1000000)⟩, ⟨areaIndex (3,5,7),false,(157537/250000)⟩,
   ⟨areaIndex (0,3,7),false,(614851/1000000)⟩, ⟨areaIndex (0,2,7),true,(155457/1000000)⟩, ⟨areaIndex (2,8,9),false,(270321/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25107/200000)⟩, ⟨areaIndex (3,5,8),true,(106383/1000000)⟩, ⟨areaIndex (2,3,4),false,(640597/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[1, 132, 122],⟨areaIndex (1,2,4),true,(357647/1000000)⟩⟩, .regular ⟨.polynomial 28,[127, 124, 4],⟨areaIndex (2,3,4),true,(317403/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[124, 21, 11],⟨areaIndex (2,4,5),true,(2257/6250)⟩⟩, .regular ⟨.polynomial 34,[13, 20, 113],⟨areaIndex (3,5,7),true,(37021/125000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 115, 114],⟨areaIndex (4,5,7),true,(62307/200000)⟩⟩, .regular ⟨.polynomial 5,[132, 128, 131, 2, 16],⟨areaIndex (2,5,7),true,(153179/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[162, 133, 26, 78, 108],⟨areaIndex (0,2,5),true,(23837/250000)⟩⟩, .regular ⟨.polynomial 31,[0, 124, 152, 134, 19],⟨areaIndex (0,3,5),true,(107363/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 155, 118, 162, 128, 0, 14],⟨areaIndex (2,5,8),true,(7219/50000)⟩⟩, .regular ⟨.polynomial 11,[139, 9, 149, 8, 25, 132, 22],⟨areaIndex (0,1,7),true,(77941/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 132, 120, 8, 20, 133, 22],⟨areaIndex (3,7,8),true,(24481/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 151, 141],⟨areaIndex (0,1,9),true,(170941/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(170941/500000)⟩, ⟨areaIndex (3,7,8),true,(24481/250000)⟩, ⟨areaIndex (0,1,7),true,(77941/500000)⟩,
   ⟨areaIndex (2,5,8),true,(7219/50000)⟩, ⟨areaIndex (0,3,5),true,(107363/1000000)⟩, ⟨areaIndex (0,2,5),true,(23837/250000)⟩,
   ⟨areaIndex (2,5,7),true,(153179/1000000)⟩, ⟨areaIndex (4,5,7),true,(62307/200000)⟩, ⟨areaIndex (3,5,7),true,(37021/125000)⟩,
   ⟨areaIndex (2,4,5),true,(2257/6250)⟩, ⟨areaIndex (2,3,4),true,(317403/1000000)⟩, ⟨areaIndex (1,2,4),true,(357647/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[138, 132, 1],⟨areaIndex (2,3,8),true,(70981/250000)⟩⟩, .regular ⟨.polynomial 18,[135, 4, 22],⟨areaIndex (2,4,5),true,(72583/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(127417/200000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (2,4,5),false,(682597/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(127417/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[124, 4, 164, 19, 9, 144],⟨areaIndex (3,5,8),true,(26673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[24, 7, 159, 165, 163, 135, 13],⟨areaIndex (4,5,8),true,(63027/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[123, 141, 151, 20, 122, 4],⟨areaIndex (2,8,9),false,(26899/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 23, 143, 146, 174, 20],⟨areaIndex (0,2,7),true,(78361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 24, 144, 147, 128, 170],⟨areaIndex (0,3,7),false,(613331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 25, 145, 148, 93, 139],⟨areaIndex (3,5,7),false,(314311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 26, 146, 149, 7, 93],⟨areaIndex (4,5,7),false,(527979/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(527979/1000000)⟩, ⟨areaIndex (3,5,7),false,(314311/500000)⟩, ⟨areaIndex (0,3,7),false,(613331/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(78361/500000)⟩, ⟨areaIndex (2,8,9),false,(26899/50000)⟩, ⟨areaIndex (4,5,8),true,(63027/500000)⟩,
   ⟨areaIndex (3,5,8),true,(26673/250000)⟩, ⟨areaIndex (2,3,4),false,(127417/200000)⟩, ⟨areaIndex (2,4,5),false,(682597/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(127417/200000)⟩, ⟨areaIndex (2,4,5),true,(72583/200000)⟩, ⟨areaIndex (2,3,8),true,(70981/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 133, 143, 144, 22, 140, 139],⟨areaIndex (3,4,7),true,(8237/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 135, 14, 7, 179, 18, 4],⟨areaIndex (0,2,8),true,(19433/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 136, 137, 7, 25, 98, 162],⟨areaIndex (1,2,8),true,(86189/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 171, 149],⟨areaIndex (0,2,4),true,(38033/100000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 160, 150],⟨areaIndex (1,2,4),true,(179189/500000)⟩⟩, .regular ⟨.polynomial 28,[155, 152, 4],⟨areaIndex (2,3,4),true,(9931/31250)⟩⟩,
   .regular ⟨.polynomial 29,[152, 21, 11],⟨areaIndex (2,4,5),true,(181717/500000)⟩⟩, .regular ⟨.polynomial 34,[13, 20, 141],⟨areaIndex (3,5,7),true,(18601/62500)⟩⟩,
   .regular ⟨.polynomial 30,[13, 143, 142],⟨areaIndex (4,5,7),true,(156027/500000)⟩⟩, .regular ⟨.polynomial 36,[171, 156, 4, 159, 16],⟨areaIndex (1,2,7),true,(46521/500000)⟩⟩,
   .regular ⟨.polynomial 5,[161, 157, 160, 3, 17],⟨areaIndex (2,5,7),true,(154361/1000000)⟩⟩, .regular ⟨.polynomial 35,[191, 162, 27, 107, 137],⟨areaIndex (0,2,5),true,(191/2000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(191/2000)⟩, ⟨areaIndex (2,5,7),true,(154361/1000000)⟩, ⟨areaIndex (1,2,7),true,(46521/500000)⟩,
   ⟨areaIndex (4,5,7),true,(156027/500000)⟩, ⟨areaIndex (3,5,7),true,(18601/62500)⟩, ⟨areaIndex (2,4,5),true,(181717/500000)⟩,
   ⟨areaIndex (2,3,4),true,(9931/31250)⟩, ⟨areaIndex (1,2,4),true,(179189/500000)⟩, ⟨areaIndex (0,2,4),true,(38033/100000)⟩,
   ⟨areaIndex (1,2,8),true,(86189/500000)⟩, ⟨areaIndex (0,2,8),true,(19433/100000)⟩, ⟨areaIndex (3,4,7),true,(8237/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[0, 153, 181, 163, 20],⟨areaIndex (0,3,5),true,(26891/250000)⟩⟩, .regular ⟨.polynomial 9,[2, 184, 147, 191, 157, 0, 15],⟨areaIndex (2,5,8),true,(144947/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[168, 10, 178, 9, 26, 161, 23],⟨areaIndex (0,1,7),true,(157741/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 161, 149, 9, 21, 162, 23],⟨areaIndex (3,7,8),true,(49191/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 180, 170],⟨areaIndex (0,1,9),true,(343741/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 175, 167],⟨areaIndex (1,2,3),true,(139521/500000)⟩⟩,
   .regular ⟨.polynomial 33,[168, 162, 2],⟨areaIndex (2,3,8),true,(142191/500000)⟩⟩, .regular ⟨.polynomial 18,[165, 5, 24],⟨areaIndex (2,4,5),true,(364001/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(635999/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(139521/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(21319/31250)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(635999/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(635999/1000000)⟩, ⟨areaIndex (2,4,5),false,(21319/31250)⟩, ⟨areaIndex (1,2,5),true,(139521/500000)⟩,
   ⟨areaIndex (2,4,9),false,(635999/1000000)⟩, ⟨areaIndex (2,4,5),true,(364001/1000000)⟩, ⟨areaIndex (2,3,8),true,(142191/500000)⟩,
   ⟨areaIndex (1,2,3),true,(139521/500000)⟩, ⟨areaIndex (0,1,9),true,(343741/1000000)⟩, ⟨areaIndex (3,7,8),true,(49191/500000)⟩,
   ⟨areaIndex (0,1,7),true,(157741/1000000)⟩, ⟨areaIndex (2,5,8),true,(144947/1000000)⟩, ⟨areaIndex (0,3,5),true,(26891/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[155, 5, 195, 22, 11, 175],⟨areaIndex (3,5,8),true,(106811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 9, 190, 196, 194, 166, 16],⟨areaIndex (4,5,8),true,(25243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[154, 172, 182, 23, 153, 5],⟨areaIndex (2,8,9),false,(537157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 26, 174, 177, 205, 23],⟨areaIndex (0,2,7),true,(31419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 27, 175, 178, 159, 201],⟨areaIndex (0,3,7),false,(612857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 28, 176, 179, 11, 24],⟨areaIndex (1,2,7),true,(93207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 29, 177, 180, 125, 171],⟨areaIndex (3,5,7),false,(314073/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 30, 178, 181, 8, 125],⟨areaIndex (4,5,7),false,(6593/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 165, 175, 176, 26, 172, 171],⟨areaIndex (3,4,7),true,(131919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 167, 17, 8, 211, 21, 5],⟨areaIndex (0,2,8),true,(24323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 168, 169, 8, 29, 12, 4],⟨areaIndex (1,2,8),true,(172729/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 203, 181],⟨areaIndex (0,2,4),true,(47573/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(47573/125000)⟩, ⟨areaIndex (1,2,8),true,(172729/1000000)⟩, ⟨areaIndex (0,2,8),true,(24323/125000)⟩,
   ⟨areaIndex (3,4,7),true,(131919/1000000)⟩, ⟨areaIndex (4,5,7),false,(6593/12500)⟩, ⟨areaIndex (3,5,7),false,(314073/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93207/1000000)⟩, ⟨areaIndex (0,3,7),false,(612857/1000000)⟩, ⟨areaIndex (0,2,7),true,(31419/200000)⟩,
   ⟨areaIndex (2,8,9),false,(537157/1000000)⟩, ⟨areaIndex (4,5,8),true,(25243/200000)⟩, ⟨areaIndex (3,5,8),true,(106811/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[6, 194, 186],⟨areaIndex (1,2,3),true,(279207/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 193, 183],⟨areaIndex (1,2,4),true,(358729/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[188, 185, 5],⟨areaIndex (2,3,4),true,(317919/1000000)⟩⟩, .regular ⟨.polynomial 29,[185, 25, 13],⟨areaIndex (2,4,5),true,(182081/500000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 24, 174],⟨areaIndex (3,5,7),true,(298193/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 176, 175],⟨areaIndex (4,5,7),true,(62443/200000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 189, 4, 192, 18],⟨areaIndex (1,2,7),true,(93283/1000000)⟩⟩, .regular ⟨.polynomial 5,[194, 190, 193, 3, 19],⟨areaIndex (2,5,7),true,(154731/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[224, 195, 31, 22, 170],⟨areaIndex (0,2,5),true,(47781/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 186, 214, 196, 22],⟨areaIndex (0,3,5),true,(53817/500000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 217, 180, 224, 190, 0, 17],⟨areaIndex (2,5,8),true,(72563/500000)⟩⟩, .regular ⟨.polynomial 11,[201, 11, 211, 9, 30, 194, 26],⟨areaIndex (0,1,7),true,(158371/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(158371/1000000)⟩, ⟨areaIndex (2,5,8),true,(72563/500000)⟩, ⟨areaIndex (0,3,5),true,(53817/500000)⟩,
   ⟨areaIndex (0,2,5),true,(47781/500000)⟩, ⟨areaIndex (2,5,7),true,(154731/1000000)⟩, ⟨areaIndex (1,2,7),true,(93283/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(62443/200000)⟩, ⟨areaIndex (3,5,7),true,(298193/1000000)⟩, ⟨areaIndex (2,4,5),true,(182081/500000)⟩,
   ⟨areaIndex (2,3,4),true,(317919/1000000)⟩, ⟨areaIndex (1,2,4),true,(358729/1000000)⟩, ⟨areaIndex (1,2,3),true,(279207/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[7, 194, 182, 9, 23, 195, 25],⟨areaIndex (3,7,8),true,(1971/20000)⟩⟩, .regular ⟨.polynomial 13,[1, 213, 203],⟨areaIndex (0,1,9),true,(344371/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 208, 200],⟨areaIndex (1,2,3),true,(279283/1000000)⟩⟩, .regular ⟨.polynomial 33,[201, 195, 2],⟨areaIndex (2,3,8),true,(5691/20000)⟩⟩,
   .regular ⟨.polynomial 18,[198, 5, 26],⟨areaIndex (2,4,5),true,(364341/1000000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(635659/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(279283/1000000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(682081/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(635659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[188, 5, 228, 23, 11, 208],⟨areaIndex (3,5,8),true,(53427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[29, 9, 223, 229, 227, 199, 16],⟨areaIndex (4,5,8),true,(25253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[187, 205, 215, 24, 186, 5],⟨areaIndex (2,8,9),false,(536899/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(536899/1000000)⟩, ⟨areaIndex (4,5,8),true,(25253/200000)⟩, ⟨areaIndex (3,5,8),true,(53427/500000)⟩,
   ⟨areaIndex (2,3,4),false,(635659/1000000)⟩, ⟨areaIndex (2,4,5),false,(682081/1000000)⟩, ⟨areaIndex (1,2,5),true,(279283/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(635659/1000000)⟩, ⟨areaIndex (2,4,5),true,(364341/1000000)⟩, ⟨areaIndex (2,3,8),true,(5691/20000)⟩,
   ⟨areaIndex (1,2,3),true,(279283/1000000)⟩, ⟨areaIndex (0,1,9),true,(344371/1000000)⟩, ⟨areaIndex (3,7,8),true,(1971/20000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 27, 207, 210, 238, 24],⟨areaIndex (0,2,7),true,(4913/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 28, 208, 211, 192, 234],⟨areaIndex (0,3,7),false,(153177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 29, 209, 212, 11, 24],⟨areaIndex (1,2,7),true,(2917/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 30, 210, 213, 158, 204],⟨areaIndex (3,5,7),false,(627997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 31, 211, 214, 8, 158],⟨areaIndex (4,5,7),false,(527267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 198, 208, 209, 26, 205, 204],⟨areaIndex (3,4,7),true,(131959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 200, 17, 8, 244, 21, 5],⟨areaIndex (0,2,8),true,(7787/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 201, 202, 8, 29, 12, 4],⟨areaIndex (1,2,8),true,(172949/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 236, 214],⟨areaIndex (0,2,4),true,(15227/40000)⟩⟩, .regular ⟨.polynomial 38,[6, 227, 219],⟨areaIndex (1,2,3),true,(17459/62500)⟩⟩,
   .regular ⟨.polynomial 27,[2, 226, 216],⟨areaIndex (1,2,4),true,(358949/1000000)⟩⟩, .regular ⟨.polynomial 28,[221, 218, 5],⟨areaIndex (2,3,4),true,(317959/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(317959/1000000)⟩, ⟨areaIndex (1,2,4),true,(358949/1000000)⟩, ⟨areaIndex (1,2,3),true,(17459/62500)⟩,
   ⟨areaIndex (0,2,4),true,(15227/40000)⟩, ⟨areaIndex (1,2,8),true,(172949/1000000)⟩, ⟨areaIndex (0,2,8),true,(7787/40000)⟩,
   ⟨areaIndex (3,4,7),true,(131959/1000000)⟩, ⟨areaIndex (4,5,7),false,(527267/1000000)⟩, ⟨areaIndex (3,5,7),false,(627997/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2917/31250)⟩, ⟨areaIndex (0,3,7),false,(153177/250000)⟩, ⟨areaIndex (0,2,7),true,(4913/31250)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[218, 25, 13],⟨areaIndex (2,4,5),true,(364391/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 24, 207],⟨areaIndex (3,5,7),true,(74601/250000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 209, 208],⟨areaIndex (4,5,7),true,(62453/200000)⟩⟩, .regular ⟨.polynomial 36,[5, 222, 4, 225, 18],⟨areaIndex (1,2,7),true,(18677/200000)⟩⟩,
   .regular ⟨.polynomial 5,[227, 223, 226, 3, 19],⟨areaIndex (2,5,7),true,(154847/1000000)⟩⟩, .regular ⟨.polynomial 35,[257, 228, 31, 22, 203],⟨areaIndex (0,2,5),true,(11951/125000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 219, 247, 229, 22],⟨areaIndex (0,3,5),true,(107661/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 250, 213, 257, 223, 0, 17],⟨areaIndex (2,5,8),true,(145183/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[234, 11, 244, 9, 30, 227, 26],⟨areaIndex (0,1,7),true,(158593/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 227, 215, 9, 23, 228, 25],⟨areaIndex (3,7,8),true,(6163/62500)⟩⟩,
   .regular ⟨.polynomial 13,[1, 246, 236],⟨areaIndex (0,1,9),true,(344593/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 241, 233],⟨areaIndex (1,2,3),true,(55877/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(55877/200000)⟩, ⟨areaIndex (0,1,9),true,(344593/1000000)⟩, ⟨areaIndex (3,7,8),true,(6163/62500)⟩,
   ⟨areaIndex (0,1,7),true,(158593/1000000)⟩, ⟨areaIndex (2,5,8),true,(145183/1000000)⟩, ⟨areaIndex (0,3,5),true,(107661/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(11951/125000)⟩, ⟨areaIndex (2,5,7),true,(154847/1000000)⟩, ⟨areaIndex (1,2,7),true,(18677/200000)⟩,
   ⟨areaIndex (4,5,7),true,(62453/200000)⟩, ⟨areaIndex (3,5,7),true,(74601/250000)⟩, ⟨areaIndex (2,4,5),true,(364391/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[234, 228, 2],⟨areaIndex (2,3,8),true,(4447/15625)⟩⟩, .regular ⟨.polynomial 18,[231, 5, 26],⟨areaIndex (2,4,5),true,(11389/31250)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(19861/31250)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(55877/200000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(682041/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(19861/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[221, 5, 261, 23, 11, 241],⟨areaIndex (3,5,8),true,(106869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[29, 9, 256, 262, 260, 232, 16],⟨areaIndex (4,5,8),true,(126281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[220, 238, 248, 24, 219, 5],⟨areaIndex (2,8,9),false,(268409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 27, 240, 243, 271, 24],⟨areaIndex (0,2,7),true,(19657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 28, 241, 244, 225, 267],⟨areaIndex (0,3,7),false,(306331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 29, 242, 245, 11, 24],⟨areaIndex (1,2,7),true,(93407/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93407/1000000)⟩, ⟨areaIndex (0,3,7),false,(306331/500000)⟩, ⟨areaIndex (0,2,7),true,(19657/125000)⟩,
   ⟨areaIndex (2,8,9),false,(268409/500000)⟩, ⟨areaIndex (4,5,8),true,(126281/1000000)⟩, ⟨areaIndex (3,5,8),true,(106869/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(19861/31250)⟩, ⟨areaIndex (2,4,5),false,(682041/1000000)⟩, ⟨areaIndex (1,2,5),true,(55877/200000)⟩,
   ⟨areaIndex (2,4,9),false,(19861/31250)⟩, ⟨areaIndex (2,4,5),true,(11389/31250)⟩, ⟨areaIndex (2,3,8),true,(4447/15625)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 30, 243, 246, 191, 237],⟨areaIndex (3,5,7),false,(12559/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 31, 244, 247, 8, 191],⟨areaIndex (4,5,7),false,(527213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 231, 241, 242, 26, 238, 237],⟨areaIndex (3,4,7),true,(32993/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 233, 17, 8, 277, 21, 5],⟨areaIndex (0,2,8),true,(97361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 234, 235, 8, 29, 12, 4],⟨areaIndex (1,2,8),true,(86527/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 269, 247],⟨areaIndex (0,2,4),true,(190361/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 260, 252],⟨areaIndex (1,2,3),true,(279407/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 259, 249],⟨areaIndex (1,2,4),true,(179527/500000)⟩⟩,
   .regular ⟨.polynomial 28,[254, 251, 5],⟨areaIndex (2,3,4),true,(79493/250000)⟩⟩, .regular ⟨.polynomial 29,[251, 25, 13],⟨areaIndex (2,4,5),true,(22779/62500)⟩⟩,
   .regular ⟨.polynomial 34,[15, 24, 240],⟨areaIndex (3,5,7),true,(298477/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 242, 241],⟨areaIndex (4,5,7),true,(312281/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(312281/1000000)⟩, ⟨areaIndex (3,5,7),true,(298477/1000000)⟩, ⟨areaIndex (2,4,5),true,(22779/62500)⟩,
   ⟨areaIndex (2,3,4),true,(79493/250000)⟩, ⟨areaIndex (1,2,4),true,(179527/500000)⟩, ⟨areaIndex (1,2,3),true,(279407/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(190361/500000)⟩, ⟨areaIndex (1,2,8),true,(86527/500000)⟩, ⟨areaIndex (0,2,8),true,(97361/500000)⟩,
   ⟨areaIndex (3,4,7),true,(32993/250000)⟩, ⟨areaIndex (4,5,7),false,(527213/1000000)⟩, ⟨areaIndex (3,5,7),false,(12559/20000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[5, 255, 4, 258, 18],⟨areaIndex (1,2,7),true,(3737/40000)⟩⟩, .regular ⟨.polynomial 5,[260, 256, 259, 3, 19],⟨areaIndex (2,5,7),true,(38721/250000)⟩⟩,
   .regular ⟨.polynomial 35,[290, 261, 31, 22, 236],⟨areaIndex (0,2,5),true,(47813/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 252, 280, 262, 22],⟨areaIndex (0,3,5),true,(107669/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 283, 246, 290, 256, 0, 17],⟨areaIndex (2,5,8),true,(145201/1000000)⟩⟩, .regular ⟨.polynomial 11,[267, 11, 277, 9, 30, 260, 26],⟨areaIndex (0,1,7),true,(6347/40000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 260, 248, 9, 23, 261, 25],⟨areaIndex (3,7,8),true,(24657/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 279, 269],⟨areaIndex (0,1,9),true,(13787/40000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 274, 266],⟨areaIndex (1,2,3),true,(11177/40000)⟩⟩, .regular ⟨.polynomial 33,[267, 261, 2],⟨areaIndex (2,3,8),true,(71157/250000)⟩⟩,
   .regular ⟨.polynomial 18,[264, 5, 26],⟨areaIndex (2,4,5),true,(182241/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(317759/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(317759/500000)⟩, ⟨areaIndex (2,4,5),true,(182241/500000)⟩, ⟨areaIndex (2,3,8),true,(71157/250000)⟩,
   ⟨areaIndex (1,2,3),true,(11177/40000)⟩, ⟨areaIndex (0,1,9),true,(13787/40000)⟩, ⟨areaIndex (3,7,8),true,(24657/250000)⟩,
   ⟨areaIndex (0,1,7),true,(6347/40000)⟩, ⟨areaIndex (2,5,8),true,(145201/1000000)⟩, ⟨areaIndex (0,3,5),true,(107669/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47813/500000)⟩, ⟨areaIndex (2,5,7),true,(38721/250000)⟩, ⟨areaIndex (1,2,7),true,(3737/40000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(11177/40000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(170507/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(317759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[254, 5, 294, 23, 11, 274],⟨areaIndex (3,5,8),true,(53437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[29, 9, 289, 295, 293, 265, 16],⟨areaIndex (4,5,8),true,(63143/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[253, 271, 281, 24, 252, 5],⟨areaIndex (2,8,9),false,(536793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 27, 273, 276, 304, 24],⟨areaIndex (0,2,7),true,(157271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 28, 274, 277, 258, 300],⟨areaIndex (0,3,7),false,(612647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 29, 275, 278, 11, 24],⟨areaIndex (1,2,7),true,(93433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 30, 276, 279, 224, 270],⟨areaIndex (3,5,7),false,(125587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 31, 277, 280, 8, 224],⟨areaIndex (4,5,7),false,(105439/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 264, 274, 275, 26, 271, 270],⟨areaIndex (3,4,7),true,(16497/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16497/125000)⟩, ⟨areaIndex (4,5,7),false,(105439/200000)⟩, ⟨areaIndex (3,5,7),false,(125587/200000)⟩,
   ⟨areaIndex (1,2,7),true,(93433/1000000)⟩, ⟨areaIndex (0,3,7),false,(612647/1000000)⟩, ⟨areaIndex (0,2,7),true,(157271/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(536793/1000000)⟩, ⟨areaIndex (4,5,8),true,(63143/500000)⟩, ⟨areaIndex (3,5,8),true,(53437/500000)⟩,
   ⟨areaIndex (2,3,4),false,(317759/500000)⟩, ⟨areaIndex (2,4,5),false,(170507/250000)⟩, ⟨areaIndex (1,2,5),true,(11177/40000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 266, 17, 8, 310, 21, 5],⟨areaIndex (0,2,8),true,(194739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 267, 268, 8, 29, 12, 4],⟨areaIndex (1,2,8),true,(173099/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 302, 280],⟨areaIndex (0,2,4),true,(380739/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 293, 285],⟨areaIndex (1,2,3),true,(279433/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 292, 282],⟨areaIndex (1,2,4),true,(359099/1000000)⟩⟩, .regular ⟨.polynomial 28,[287, 284, 5],⟨areaIndex (2,3,4),true,(39747/125000)⟩⟩,
   .regular ⟨.polynomial 29,[284, 25, 13],⟨areaIndex (2,4,5),true,(364487/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 24, 273],⟨areaIndex (3,5,7),true,(149251/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 275, 274],⟨areaIndex (4,5,7),true,(156143/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 288, 4, 291, 18],⟨areaIndex (1,2,7),true,(93441/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[293, 289, 292, 3, 19],⟨areaIndex (2,5,7),true,(9681/62500)⟩⟩, .regular ⟨.polynomial 35,[323, 294, 31, 22, 269],⟨areaIndex (0,2,5),true,(95633/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(95633/1000000)⟩, ⟨areaIndex (2,5,7),true,(9681/62500)⟩, ⟨areaIndex (1,2,7),true,(93441/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(156143/500000)⟩, ⟨areaIndex (3,5,7),true,(149251/500000)⟩, ⟨areaIndex (2,4,5),true,(364487/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(39747/125000)⟩, ⟨areaIndex (1,2,4),true,(359099/1000000)⟩, ⟨areaIndex (1,2,3),true,(279433/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(380739/1000000)⟩, ⟨areaIndex (1,2,8),true,(173099/1000000)⟩, ⟨areaIndex (0,2,8),true,(194739/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[0, 285, 313, 295, 22],⟨areaIndex (0,3,5),true,(13459/125000)⟩⟩, .regular ⟨.polynomial 9,[2, 316, 279, 323, 289, 0, 17],⟨areaIndex (2,5,8),true,(145207/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[300, 11, 310, 9, 30, 293, 26],⟨areaIndex (0,1,7),true,(9919/62500)⟩⟩, .regular ⟨.polynomial 32,[7, 293, 281, 9, 23, 294, 25],⟨areaIndex (3,7,8),true,(49317/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 312, 302],⟨areaIndex (0,1,9),true,(5386/15625)⟩⟩, .regular ⟨.polynomial 37,[7, 307, 299],⟨areaIndex (1,2,3),true,(279441/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[300, 294, 2],⟨areaIndex (2,3,8),true,(142317/500000)⟩⟩, .regular ⟨.polynomial 18,[297, 5, 26],⟨areaIndex (2,4,5),true,(364493/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,9),false,(635507/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(279441/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(85253/125000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(635507/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(635507/1000000)⟩, ⟨areaIndex (2,4,5),false,(85253/125000)⟩, ⟨areaIndex (1,2,5),true,(279441/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(635507/1000000)⟩, ⟨areaIndex (2,4,5),true,(364493/1000000)⟩, ⟨areaIndex (2,3,8),true,(142317/500000)⟩,
   ⟨areaIndex (1,2,3),true,(279441/1000000)⟩, ⟨areaIndex (0,1,9),true,(5386/15625)⟩, ⟨areaIndex (3,7,8),true,(49317/500000)⟩,
   ⟨areaIndex (0,1,7),true,(9919/62500)⟩, ⟨areaIndex (2,5,8),true,(145207/1000000)⟩, ⟨areaIndex (0,3,5),true,(13459/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[287, 5, 327, 23, 11, 307],⟨areaIndex (3,5,8),true,(26719/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[29, 9, 322, 328, 326, 298, 16],⟨areaIndex (4,5,8),true,(126287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[286, 304, 314, 24, 285, 5],⟨areaIndex (2,8,9),false,(33549/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 27, 306, 309, 337, 24],⟨areaIndex (0,2,7),true,(157277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[4, 28, 307, 310, 10, 23],⟨areaIndex (1,2,7),true,(93443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 29, 308, 311, 256, 302],⟨areaIndex (3,5,7),false,(62793/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 30, 309, 312, 7, 256],⟨areaIndex (4,5,7),false,(52719/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 296, 306, 307, 25, 303, 302],⟨areaIndex (3,4,7),true,(65989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 298, 16, 7, 342, 20, 4],⟨areaIndex (0,2,8),true,(97373/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 299, 300, 7, 28, 11, 4],⟨areaIndex (1,2,8),true,(173117/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 334, 312],⟨areaIndex (0,2,4),true,(190373/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 325, 317],⟨areaIndex (1,2,3),true,(279443/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(279443/1000000)⟩, ⟨areaIndex (0,2,4),true,(190373/500000)⟩, ⟨areaIndex (1,2,8),true,(173117/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(97373/500000)⟩, ⟨areaIndex (3,4,7),true,(65989/500000)⟩, ⟨areaIndex (4,5,7),false,(52719/100000)⟩,
   ⟨areaIndex (3,5,7),false,(62793/100000)⟩, ⟨areaIndex (1,2,7),true,(93443/1000000)⟩, ⟨areaIndex (0,2,7),true,(157277/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(33549/62500)⟩, ⟨areaIndex (4,5,8),true,(126287/1000000)⟩, ⟨areaIndex (3,5,8),true,(26719/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[2, 324, 314],⟨areaIndex (1,2,4),true,(359117/1000000)⟩⟩, .regular ⟨.polynomial 28,[319, 316, 5],⟨areaIndex (2,3,4),true,(158989/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 22, 304],⟨areaIndex (3,5,7),true,(29851/100000)⟩⟩, .regular ⟨.polynomial 11,[325, 4, 335, 2, 22, 318, 18],⟨areaIndex (0,1,7),true,(31743/200000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 318, 306, 2, 15, 319, 17],⟨areaIndex (3,7,8),true,(98637/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 307, 332, 317, 19, 0, 268],⟨areaIndex (1,7,8),true,(121703/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 338, 328],⟨areaIndex (0,1,9),true,(68943/200000)⟩⟩, .regular ⟨.polynomial 40,[331, 1, 310],⟨areaIndex (1,4,7),true,(307703/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[326, 320, 3],⟨areaIndex (2,3,8),true,(284637/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(284637/1000000)⟩, ⟨areaIndex (1,4,7),true,(307703/1000000)⟩, ⟨areaIndex (0,1,9),true,(68943/200000)⟩,
   ⟨areaIndex (1,7,8),true,(121703/1000000)⟩, ⟨areaIndex (3,7,8),true,(98637/1000000)⟩, ⟨areaIndex (0,1,7),true,(31743/200000)⟩,
   ⟨areaIndex (3,5,7),true,(29851/100000)⟩, ⟨areaIndex (2,3,4),true,(158989/500000)⟩, ⟨areaIndex (1,2,4),true,(359117/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(68943/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(359117/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(307703/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(158989/500000)⟩, ⟨areaIndex (2,3,8),true,(284637/1000000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmStage1
