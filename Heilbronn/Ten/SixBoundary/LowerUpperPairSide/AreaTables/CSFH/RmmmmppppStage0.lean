module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((9039/62500),(7689/10000)), ((27181/250000),(201211/500000)), ((416331/1000000),(881577/1000000)), ((156767/250000),(907/1000)), ((369207/1000000),(844051/1000000)), ((156767/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((241341/500000),(6823/8000)), ((120333/1000000),(565491/1000000)), ((84921/500000),(605747/1000000)), ((152833/500000),(379779/500000)), ((71/100),(1)), ((120333/1000000),(29519/50000))]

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
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(107255705779/125000000000)⟩, ⟨areaIndex (2,3,5),false,(961281217/1000000000)⟩, ⟨areaIndex (2,3,4),false,(156602617/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(844051/1000000)⟩, ⟨areaIndex (1,3,5),false,(247472167/250000000)⟩, ⟨areaIndex (1,2,9),false,(22813847707/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(772853/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(7419905381/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(7561728567/50000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(369207/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156767/250000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1145365569/10000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(950243391/2500000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (107255705779/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (961281217/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (156602617/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (844051/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (247472167/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (22813847707/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (772853/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7419905381/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (7561728567/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (369207/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156767/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1145365569/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (950243391/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 1 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 2 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 2 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 2 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 2 3 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 9 2 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 8 0 1 2 3

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 9 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 0 2 3 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 1 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 1 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 8 0 2 3 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,1,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,4,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (3,5,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,1,3) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,7) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 8 2 3 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 7 0 1 3 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,1,4) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,4,5) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,5,7) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,0,1,7,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 8 3 4 5 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 5 7 0 1 4 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,3,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,3,5,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,3,7,8)

def clause84 : Clause := [(relation84.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 52, 27],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 49, 27],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 43, 21],⟨areaIndex (0,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 3,[4, 30, 24],⟨areaIndex (3,5,7),false,(387641/500000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 39, 61, 43, 15],⟨areaIndex (1,2,5),true,(102203/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 39, 64, 41, 12],⟨areaIndex (0,1,9),true,(997/8000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 31, 61, 42, 14],⟨areaIndex (1,2,3),true,(145731/500000)⟩⟩, .regular ⟨.polynomial 7,[67, 29, 61, 43, 15],⟨areaIndex (1,2,4),true,(190193/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 31, 62, 35, 10],⟨areaIndex (0,2,7),true,(31893/200000)⟩⟩, .regular ⟨.polynomial 9,[37, 32, 36, 33, 11],⟨areaIndex (2,5,7),true,(19731/125000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 27, 45, 39, 11],⟨areaIndex (1,3,4),true,(52549/250000)⟩⟩, .regular ⟨.polynomial 11,[60, 34, 56, 38, 8],⟨areaIndex (3,4,7),true,(102153/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(102153/1000000)⟩, ⟨areaIndex (1,3,4),true,(52549/250000)⟩, ⟨areaIndex (2,5,7),true,(19731/125000)⟩,
   ⟨areaIndex (0,2,7),true,(31893/200000)⟩, ⟨areaIndex (1,2,4),true,(190193/1000000)⟩, ⟨areaIndex (1,2,3),true,(145731/500000)⟩,
   ⟨areaIndex (0,1,9),true,(997/8000)⟩, ⟨areaIndex (1,2,5),true,(102203/1000000)⟩, ⟨areaIndex (3,5,7),false,(387641/500000)⟩,
   ⟨areaIndex (0,2,7),false,(127/250)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 30, 52, 38, 10],⟨areaIndex (3,8,9),true,(12507/125000)⟩⟩, .regular ⟨.polynomial 13,[7, 38, 60, 49, 21],⟨areaIndex (1,3,9),true,(128863/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 74, 37, 73, 41, 72, 16],⟨areaIndex (0,1,7),true,(98009/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 63, 47, 70, 52, 66, 26],⟨areaIndex (2,4,8),true,(22531/200000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 63, 38, 75, 52, 67, 25],⟨areaIndex (1,4,9),true,(22857/125000)⟩⟩, .regular ⟨.polynomial 17,[1, 64, 35, 68, 39, 65, 26],⟨areaIndex (4,8,9),true,(100301/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 66, 30, 73, 38, 68, 17],⟨areaIndex (2,5,8),true,(62351/500000)⟩⟩, .regular ⟨.polynomial 19,[74, 49, 44, 4, 66, 57, 27],⟨areaIndex (1,3,7),true,(143521/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 50, 43, 6, 47, 3, 25],⟨areaIndex (3,4,7),true,(60201/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 2, 37, 16, 53, 49, 21],⟨areaIndex (1,3,8),true,(23369/200000)⟩⟩,
   .regular ⟨.polynomial 22,[82, 38, 15, 66, 77, 54, 33],⟨areaIndex (2,4,8),true,(121649/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 36, 58, 45, 18, 38, 24],⟨areaIndex (1,4,9),true,(237741/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(237741/1000000)⟩, ⟨areaIndex (2,4,8),true,(121649/1000000)⟩, ⟨areaIndex (1,3,8),true,(23369/200000)⟩,
   ⟨areaIndex (3,4,7),true,(60201/500000)⟩, ⟨areaIndex (1,3,7),true,(143521/1000000)⟩, ⟨areaIndex (2,5,8),true,(62351/500000)⟩,
   ⟨areaIndex (4,8,9),true,(100301/1000000)⟩, ⟨areaIndex (1,4,9),true,(22857/125000)⟩, ⟨areaIndex (2,4,8),true,(22531/200000)⟩,
   ⟨areaIndex (0,1,7),true,(98009/1000000)⟩, ⟨areaIndex (1,3,9),true,(128863/1000000)⟩, ⟨areaIndex (3,8,9),true,(12507/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[79, 36, 50, 67, 72, 14, 20],⟨areaIndex (0,2,8),true,(33913/250000)⟩⟩, .regular ⟨.polynomial 25,[53, 55, 60, 44, 20, 39, 32],⟨areaIndex (5,7,9),true,(95363/500000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 0, 43, 45, 50, 40, 27],⟨areaIndex (4,7,9),true,(12509/125000)⟩⟩, .regular ⟨.polynomial 27,[83, 75, 5],⟨areaIndex (0,1,3),true,(60569/200000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 68, 15],⟨areaIndex (0,3,9),true,(35757/125000)⟩⟩, .regular ⟨.polynomial 29,[67, 9, 56],⟨areaIndex (1,2,3),true,(329521/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[57, 53, 9],⟨areaIndex (2,3,4),true,(153201/500000)⟩⟩, .regular ⟨.polynomial 31,[54, 50, 4],⟨areaIndex (2,4,9),true,(35759/125000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (1,2,5),true,(329521/1000000)⟩⟩, .regular ⟨.polynomial 33,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(346799/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(346799/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(329521/1000000)⟩, ⟨areaIndex (2,4,9),true,(35759/125000)⟩, ⟨areaIndex (2,3,4),true,(153201/500000)⟩,
   ⟨areaIndex (1,2,3),true,(329521/1000000)⟩, ⟨areaIndex (0,3,9),true,(35757/125000)⟩, ⟨areaIndex (0,1,3),true,(60569/200000)⟩,
   ⟨areaIndex (4,7,9),true,(12509/125000)⟩, ⟨areaIndex (5,7,9),true,(95363/500000)⟩, ⟨areaIndex (0,2,8),true,(33913/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[46, 68, 80, 92, 91, 6, 5],⟨areaIndex (2,3,8),true,(8947/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[47, 69, 81, 93, 28, 75, 60],⟨areaIndex (2,7,8),true,(10133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[47, 1, 86, 13, 47],⟨areaIndex (0,2,8),false,(219883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[48, 2, 87, 14, 89, 67],⟨areaIndex (3,5,8),true,(21967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[49, 3, 88, 15, 11, 65],⟨areaIndex (3,8,9),true,(62327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[50, 4, 89, 16, 87, 65, 58],⟨areaIndex (4,5,8),true,(121841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[47, 61, 72, 80, 14, 97, 13],⟨areaIndex (0,3,7),true,(186313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[48, 62, 73, 81, 99, 18, 83],⟨areaIndex (0,7,8),true,(101693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[49, 63, 74, 82, 33, 13, 59],⟨areaIndex (3,4,7),true,(160383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[50, 64, 75, 83, 23, 8, 4],⟨areaIndex (3,7,8),true,(33513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[51, 65, 76, 84, 78, 23, 28],⟨areaIndex (4,7,8),true,(100327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,9, true⟩,[52, 66, 77, 85, 23, 15],⟨areaIndex (4,7,9),true,(21353/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(21353/200000)⟩, ⟨areaIndex (4,7,8),true,(100327/1000000)⟩, ⟨areaIndex (3,7,8),true,(33513/200000)⟩,
   ⟨areaIndex (3,4,7),true,(160383/1000000)⟩, ⟨areaIndex (0,7,8),true,(101693/1000000)⟩, ⟨areaIndex (0,3,7),true,(186313/500000)⟩,
   ⟨areaIndex (4,5,8),true,(121841/1000000)⟩, ⟨areaIndex (3,8,9),true,(62327/500000)⟩, ⟨areaIndex (3,5,8),true,(21967/200000)⟩,
   ⟨areaIndex (0,2,8),false,(219883/500000)⟩, ⟨areaIndex (2,7,8),true,(10133/100000)⟩, ⟨areaIndex (2,3,8),true,(8947/25000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,7,9, false⟩,[51, 6, 79, 80, 78, 0, 22],⟨areaIndex (7,8,9),true,(26321/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[51, 4, 72, 76, 109, 21, 107],⟨areaIndex (0,1,7),true,(151769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[52, 5, 73, 77, 59, 101],⟨areaIndex (0,3,7),false,(304591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[53, 6, 74, 78, 18, 86, 84],⟨areaIndex (1,5,7),true,(343611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[54, 7, 75, 79, 18, 69],⟨areaIndex (3,5,7),false,(311939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[55, 8, 76, 80, 17, 18],⟨areaIndex (4,5,7),false,(533079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 66, 8, 14, 109, 107, 45],⟨areaIndex (0,2,8),true,(19429/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 67, 9, 15, 25, 22, 93],⟨areaIndex (1,2,8),true,(191783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 68, 10, 16, 84, 46],⟨areaIndex (2,5,8),true,(65621/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 69, 10, 15, 115, 114, 7],⟨areaIndex (0,1,8),true,(138881/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 20],⟨areaIndex (0,2,3),true,(709873/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 71],⟨areaIndex (2,3,5),true,(35059/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(35059/50000)⟩, ⟨areaIndex (0,2,3),true,(709873/1000000)⟩, ⟨areaIndex (0,1,8),true,(138881/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(65621/500000)⟩, ⟨areaIndex (1,2,8),true,(191783/1000000)⟩, ⟨areaIndex (0,2,8),true,(19429/100000)⟩,
   ⟨areaIndex (4,5,7),false,(533079/1000000)⟩, ⟨areaIndex (3,5,7),false,(311939/500000)⟩, ⟨areaIndex (1,5,7),true,(343611/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(304591/500000)⟩, ⟨areaIndex (0,1,7),true,(151769/1000000)⟩, ⟨areaIndex (7,8,9),true,(26321/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[69, 5, 108],⟨areaIndex (2,3,8),false,(150839/250000)⟩⟩, .regular ⟨.polynomial 37,[6, 105, 38],⟨areaIndex (0,2,4),true,(408939/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[110, 102, 21],⟨areaIndex (0,3,9),true,(155327/500000)⟩⟩, .regular ⟨.polynomial 39,[90, 86, 18],⟨areaIndex (2,3,4),true,(346383/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[91, 26, 18],⟨areaIndex (2,3,8),true,(72379/200000)⟩⟩, .regular ⟨.polynomial 41,[42, 8, 23],⟨areaIndex (2,4,5),true,(93683/250000)⟩⟩,
   .regular ⟨.polynomial 42,[89, 85, 18],⟨areaIndex (2,4,9),true,(58553/200000)⟩⟩, .regular ⟨.polynomial 43,[29, 86, 18],⟨areaIndex (2,8,9),true,(149807/500000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 21, 80],⟨areaIndex (4,5,7),true,(9849/31250)⟩⟩, .regular ⟨.polynomial 8,[10, 92, 7, 96, 71],⟨areaIndex (0,2,7),true,(20763/125000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 4, 37, 6, 36],⟨areaIndex (1,2,4),true,(261987/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 94, 98, 5, 73],⟨areaIndex (2,5,7),true,(31947/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(31947/200000)⟩, ⟨areaIndex (1,2,4),true,(261987/1000000)⟩, ⟨areaIndex (0,2,7),true,(20763/125000)⟩,
   ⟨areaIndex (4,5,7),true,(9849/31250)⟩, ⟨areaIndex (2,8,9),true,(149807/500000)⟩, ⟨areaIndex (2,4,9),true,(58553/200000)⟩,
   ⟨areaIndex (2,4,5),true,(93683/250000)⟩, ⟨areaIndex (2,3,8),true,(72379/200000)⟩, ⟨areaIndex (2,3,4),true,(346383/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(155327/500000)⟩, ⟨areaIndex (0,2,4),true,(408939/1000000)⟩, ⟨areaIndex (2,3,8),false,(150839/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[122, 7, 120, 12, 81],⟨areaIndex (3,5,8),true,(27751/250000)⟩⟩, .regular ⟨.polynomial 10,[43, 90, 108, 9, 39],⟨areaIndex (1,3,4),true,(17079/62500)⟩⟩,
   .regular ⟨.polynomial 47,[131, 14, 124, 41, 78],⟨areaIndex (0,2,5),true,(48417/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 92, 121, 15, 39],⟨areaIndex (0,3,5),true,(107/1000)⟩⟩,
   .regular ⟨.polynomial 49,[111, 88, 24, 3, 23],⟨areaIndex (1,5,8),true,(38653/250000)⟩⟩, .regular ⟨.polynomial 12,[125, 9, 117, 12, 38],⟨areaIndex (3,8,9),true,(139893/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 126, 110, 19, 22, 129, 89],⟨areaIndex (2,4,8),true,(136267/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 16, 11, 130, 12, 127, 88],⟨areaIndex (4,8,9),true,(116629/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 128, 92, 21, 42, 4, 29],⟨areaIndex (2,5,8),true,(30111/200000)⟩⟩, .regular ⟨.polynomial 50,[17, 123, 98, 26, 15, 129, 47],⟨areaIndex (0,4,8),true,(93861/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[23, 112, 107, 32, 19, 120, 90],⟨areaIndex (1,3,7),true,(78547/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 2, 99, 50, 115, 23, 47],⟨areaIndex (1,3,8),true,(39503/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(39503/200000)⟩, ⟨areaIndex (1,3,7),true,(78547/500000)⟩, ⟨areaIndex (0,4,8),true,(93861/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(30111/200000)⟩, ⟨areaIndex (4,8,9),true,(116629/1000000)⟩, ⟨areaIndex (2,4,8),true,(136267/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(139893/1000000)⟩, ⟨areaIndex (1,5,8),true,(38653/250000)⟩, ⟨areaIndex (0,3,5),true,(107/1000)⟩,
   ⟨areaIndex (0,2,5),true,(48417/500000)⟩, ⟨areaIndex (1,3,4),true,(17079/62500)⟩, ⟨areaIndex (3,5,8),true,(27751/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[54, 42, 24, 116, 51, 100, 88],⟨areaIndex (2,4,8),true,(137393/1000000)⟩⟩, .regular ⟨.polynomial 52,[26, 97, 9, 47, 10, 39, 51],⟨areaIndex (0,7,8),true,(102631/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 116, 121, 105, 53, 100, 93],⟨areaIndex (5,7,9),true,(4443/20000)⟩⟩, .regular ⟨.polynomial 26,[23, 0, 104, 106, 21, 101, 53],⟨areaIndex (4,7,9),true,(66399/500000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 136, 4],⟨areaIndex (0,1,3),true,(107349/250000)⟩⟩, .regular ⟨.polynomial 53,[31, 7, 121],⟨areaIndex (0,1,4),true,(162871/500000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 8, 5],⟨areaIndex (0,2,4),true,(53193/125000)⟩⟩, .regular ⟨.polynomial 28,[139, 131, 13],⟨areaIndex (0,3,9),true,(325893/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 132, 12],⟨areaIndex (0,4,9),true,(30349/100000)⟩⟩, .regular ⟨.polynomial 29,[131, 10, 120],⟨areaIndex (1,2,3),true,(171547/500000)⟩⟩,
   .regular ⟨.polynomial 56,[126, 17, 52],⟨areaIndex (1,4,5),true,(369453/1000000)⟩⟩, .regular ⟨.polynomial 57,[10, 14, 53],⟨areaIndex (2,4,5),true,(409789/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(409789/1000000)⟩, ⟨areaIndex (1,4,5),true,(369453/1000000)⟩, ⟨areaIndex (1,2,3),true,(171547/500000)⟩,
   ⟨areaIndex (0,4,9),true,(30349/100000)⟩, ⟨areaIndex (0,3,9),true,(325893/1000000)⟩, ⟨areaIndex (0,2,4),true,(53193/125000)⟩,
   ⟨areaIndex (0,1,4),true,(162871/500000)⟩, ⟨areaIndex (0,1,3),true,(107349/250000)⟩, ⟨areaIndex (4,7,9),true,(66399/500000)⟩,
   ⟨areaIndex (5,7,9),true,(4443/20000)⟩, ⟨areaIndex (0,7,8),true,(102631/1000000)⟩, ⟨areaIndex (2,4,8),true,(137393/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[119, 115, 8],⟨areaIndex (2,4,9),true,(159399/500000)⟩⟩, .regular ⟨.polynomial 58,[24, 51, 109],⟨areaIndex (3,5,7),true,(371569/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[24],⟨areaIndex (0,1,4),false,(45421/62500)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(171547/500000)⟩⟩,
   .regular ⟨.polynomial 34,[36],⟨areaIndex (2,4,5),false,(653617/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(590211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[3, 134, 20, 44, 43, 8, 38],⟨areaIndex (2,3,8),true,(390659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[4, 135, 21, 45, 33, 141, 126],⟨areaIndex (2,7,8),true,(20471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[5, 136, 22, 46, 61, 21, 59],⟨areaIndex (3,7,8),true,(23163/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[114, 2, 153, 50, 114],⟨areaIndex (0,2,8),false,(406987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[115, 3, 154, 51, 30, 46],⟨areaIndex (3,5,8),true,(120149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[116, 4, 155, 52, 15, 132],⟨areaIndex (3,8,9),true,(30531/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30531/200000)⟩, ⟨areaIndex (3,5,8),true,(120149/1000000)⟩, ⟨areaIndex (0,2,8),false,(406987/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23163/125000)⟩, ⟨areaIndex (2,7,8),true,(20471/200000)⟩, ⟨areaIndex (2,3,8),true,(390659/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(590211/1000000)⟩, ⟨areaIndex (2,4,5),false,(653617/1000000)⟩, ⟨areaIndex (1,2,5),true,(171547/500000)⟩,
   ⟨areaIndex (0,1,4),false,(45421/62500)⟩, ⟨areaIndex (3,5,7),true,(371569/1000000)⟩, ⟨areaIndex (2,4,9),true,(159399/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[57, 3, 22, 156, 154, 125, 39],⟨areaIndex (4,5,8),true,(31729/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[114, 128, 139, 147, 20, 50, 17],⟨areaIndex (0,3,7),true,(425253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[115, 129, 140, 148, 20, 19, 17],⟨areaIndex (0,4,7),true,(166451/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[116, 130, 141, 149, 53, 56, 151],⟨areaIndex (0,7,8),true,(30749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[117, 131, 142, 150, 38, 48, 127],⟨areaIndex (3,4,7),true,(181387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[118, 132, 143, 151, 29, 10, 5],⟨areaIndex (3,7,8),true,(210309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[119, 133, 144, 152, 146, 29, 34],⟨areaIndex (4,7,8),true,(6679/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[119, 8, 38, 31, 145, 129, 28],⟨areaIndex (7,8,9),true,(118769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[14, 3, 139, 143, 176, 27, 26],⟨areaIndex (0,1,7),true,(182679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[15, 4, 140, 144, 58, 26],⟨areaIndex (0,2,7),true,(44727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[16, 5, 141, 145, 127, 169],⟨areaIndex (0,3,7),false,(591919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[17, 6, 142, 146, 19, 154, 24],⟨areaIndex (1,5,7),true,(391993/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(391993/1000000)⟩, ⟨areaIndex (0,3,7),false,(591919/1000000)⟩, ⟨areaIndex (0,2,7),true,(44727/250000)⟩,
   ⟨areaIndex (0,1,7),true,(182679/1000000)⟩, ⟨areaIndex (7,8,9),true,(118769/1000000)⟩, ⟨areaIndex (4,7,8),true,(6679/62500)⟩,
   ⟨areaIndex (3,7,8),true,(210309/1000000)⟩, ⟨areaIndex (3,4,7),true,(181387/1000000)⟩, ⟨areaIndex (0,7,8),true,(30749/250000)⟩,
   ⟨areaIndex (0,4,7),true,(166451/500000)⟩, ⟨areaIndex (0,3,7),true,(425253/1000000)⟩, ⟨areaIndex (4,5,8),true,(31729/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[18, 7, 143, 147, 60, 24],⟨areaIndex (2,5,7),true,(10941/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[19, 8, 144, 148, 87, 138],⟨areaIndex (3,5,7),false,(606513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[88, 24, 1, 149, 28, 22],⟨areaIndex (1,2,7),true,(50699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[62, 9, 19, 150, 48, 47, 165],⟨areaIndex (0,5,7),true,(96711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 136, 10, 17, 35, 181, 7],⟨areaIndex (0,1,8),true,(81173/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 137, 11, 18, 66, 50, 7],⟨areaIndex (0,2,8),true,(207093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 138, 12, 19, 32, 26, 3],⟨areaIndex (1,2,8),true,(111133/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 23],⟨areaIndex (0,2,3),true,(732201/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 140],⟨areaIndex (2,3,5),true,(140441/200000)⟩⟩, .regular ⟨.polynomial 60,[4, 177, 45],⟨areaIndex (0,1,3),true,(452861/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[139, 20, 157],⟨areaIndex (0,2,7),false,(372393/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 49, 46],⟨areaIndex (0,2,4),true,(438347/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(438347/1000000)⟩, ⟨areaIndex (0,2,7),false,(372393/1000000)⟩, ⟨areaIndex (0,1,3),true,(452861/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(140441/200000)⟩, ⟨areaIndex (0,2,3),true,(732201/1000000)⟩, ⟨areaIndex (1,2,8),true,(111133/500000)⟩,
   ⟨areaIndex (0,2,8),true,(207093/1000000)⟩, ⟨areaIndex (0,1,8),true,(81173/500000)⟩, ⟨areaIndex (0,5,7),true,(96711/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50699/500000)⟩, ⟨areaIndex (3,5,7),false,(606513/1000000)⟩, ⟨areaIndex (2,5,7),true,(10941/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 61,[180, 20, 18],⟨areaIndex (0,3,7),true,(85261/200000)⟩⟩, .regular ⟨.polynomial 38,[181, 173, 25],⟨areaIndex (0,3,9),true,(67731/200000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 51, 161],⟨areaIndex (1,2,3),true,(87873/250000)⟩⟩, .regular ⟨.polynomial 39,[162, 158, 22],⟨areaIndex (2,3,4),true,(367387/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[163, 32, 22],⟨areaIndex (2,3,8),true,(12677/31250)⟩⟩, .regular ⟨.polynomial 41,[52, 56, 28],⟨areaIndex (2,4,5),true,(25929/62500)⟩⟩,
   .regular ⟨.polynomial 43,[34, 157, 22],⟨areaIndex (2,8,9),true,(78531/250000)⟩⟩, .regular ⟨.polynomial 44,[30, 24, 151],⟨areaIndex (4,5,7),true,(16339/50000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 163, 8, 167, 38],⟨areaIndex (0,2,7),true,(46111/250000)⟩⟩, .regular ⟨.polynomial 45,[6, 3, 41, 5, 107],⟨areaIndex (1,2,4),true,(149873/500000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 165, 169, 4, 40],⟨areaIndex (2,5,7),true,(176017/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 160, 67, 7, 109],⟨areaIndex (0,3,4),true,(118417/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(118417/1000000)⟩, ⟨areaIndex (2,5,7),true,(176017/1000000)⟩, ⟨areaIndex (1,2,4),true,(149873/500000)⟩,
   ⟨areaIndex (0,2,7),true,(46111/250000)⟩, ⟨areaIndex (4,5,7),true,(16339/50000)⟩, ⟨areaIndex (2,8,9),true,(78531/250000)⟩,
   ⟨areaIndex (2,4,5),true,(25929/62500)⟩, ⟨areaIndex (2,3,8),true,(12677/31250)⟩, ⟨areaIndex (2,3,4),true,(367387/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(87873/250000)⟩, ⟨areaIndex (0,3,9),true,(67731/200000)⟩, ⟨areaIndex (0,3,7),true,(85261/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[68, 7, 192, 15, 153],⟨areaIndex (3,5,8),true,(61029/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 162, 180, 9, 111],⟨areaIndex (1,3,4),true,(290039/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[203, 17, 70, 46, 150],⟨areaIndex (0,2,5),true,(51529/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 164, 193, 18, 46],⟨areaIndex (0,3,5),true,(7161/62500)⟩⟩,
   .regular ⟨.polynomial 49,[183, 160, 28, 3, 26],⟨areaIndex (1,5,8),true,(87519/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 172, 38, 176, 18],⟨areaIndex (3,4,7),true,(189601/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[67, 7, 30, 177, 28],⟨areaIndex (1,2,7),true,(3303/31250)⟩⟩, .regular ⟨.polynomial 65,[199, 70, 193, 14, 45],⟨areaIndex (3,5,8),true,(1271/10000)⟩⟩,
   .regular ⟨.polynomial 12,[200, 13, 192, 15, 46],⟨areaIndex (3,8,9),true,(164477/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 201, 185, 25, 26, 9, 164],⟨areaIndex (2,4,8),true,(74163/500000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 20, 15, 10, 57, 202, 163],⟨areaIndex (4,8,9),true,(32863/250000)⟩⟩, .regular ⟨.polynomial 18,[12, 203, 167, 27, 51, 7, 36],⟨areaIndex (2,5,8),true,(40627/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(40627/250000)⟩, ⟨areaIndex (4,8,9),true,(32863/250000)⟩, ⟨areaIndex (2,4,8),true,(74163/500000)⟩,
   ⟨areaIndex (3,8,9),true,(164477/1000000)⟩, ⟨areaIndex (3,5,8),true,(1271/10000)⟩, ⟨areaIndex (1,2,7),true,(3303/31250)⟩,
   ⟨areaIndex (3,4,7),true,(189601/1000000)⟩, ⟨areaIndex (1,5,8),true,(87519/500000)⟩, ⟨areaIndex (0,3,5),true,(7161/62500)⟩,
   ⟨areaIndex (0,2,5),true,(51529/500000)⟩, ⟨areaIndex (1,3,4),true,(290039/1000000)⟩, ⟨areaIndex (3,5,8),true,(61029/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[20, 198, 173, 30, 18, 204, 122],⟨areaIndex (0,4,8),true,(101443/1000000)⟩⟩, .regular ⟨.polynomial 19,[29, 187, 182, 40, 23, 6, 165],⟨areaIndex (1,3,7),true,(5443/31250)⟩⟩,
   .regular ⟨.polynomial 66,[22, 9, 175, 31, 29, 190, 57],⟨areaIndex (1,3,8),true,(57481/250000)⟩⟩, .regular ⟨.polynomial 67,[29, 171, 0, 35, 207, 39, 37],⟨areaIndex (0,1,8),true,(2597/15625)⟩⟩,
   .regular ⟨.polynomial 25,[31, 190, 195, 179, 60, 174, 167],⟨areaIndex (5,7,9),true,(112053/500000)⟩⟩, .regular ⟨.polynomial 26,[25, 0, 178, 180, 23, 175, 127],⟨areaIndex (4,7,9),true,(2857/20000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 210, 3],⟨areaIndex (0,1,3),true,(122283/250000)⟩⟩, .regular ⟨.polynomial 53,[3, 6, 195],⟨areaIndex (0,1,4),true,(360651/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 7, 10],⟨areaIndex (0,2,4),true,(228431/500000)⟩⟩, .regular ⟨.polynomial 28,[213, 205, 12],⟨areaIndex (0,3,9),true,(350477/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 206, 11],⟨areaIndex (0,4,9),true,(65179/200000)⟩⟩, .regular ⟨.polynomial 29,[16, 9, 194],⟨areaIndex (1,2,3),true,(46609/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(46609/125000)⟩, ⟨areaIndex (0,4,9),true,(65179/200000)⟩, ⟨areaIndex (0,3,9),true,(350477/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(228431/500000)⟩, ⟨areaIndex (0,1,4),true,(360651/1000000)⟩, ⟨areaIndex (0,1,3),true,(122283/250000)⟩,
   ⟨areaIndex (4,7,9),true,(2857/20000)⟩, ⟨areaIndex (5,7,9),true,(112053/500000)⟩, ⟨areaIndex (0,1,8),true,(2597/15625)⟩,
   ⟨areaIndex (1,3,8),true,(57481/250000)⟩, ⟨areaIndex (1,3,7),true,(5443/31250)⟩, ⟨areaIndex (0,4,8),true,(101443/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 56,[200, 19, 59],⟨areaIndex (1,4,5),true,(197477/500000)⟩⟩, .regular ⟨.polynomial 30,[196, 192, 19],⟨areaIndex (2,3,4),true,(375601/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 14, 61],⟨areaIndex (2,4,5),true,(1751/4000)⟩⟩, .regular ⟨.polynomial 31,[194, 190, 9],⟨areaIndex (2,4,9),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 58, 184],⟨areaIndex (3,5,7),true,(430409/1000000)⟩⟩, .regular ⟨.polynomial 59,[27],⟨areaIndex (0,1,4),false,(709961/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(46609/125000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (3,4,5),false,(59559/200000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(624399/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(2249/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[4, 210, 21, 18, 50, 10, 8],⟨areaIndex (2,3,8),true,(21029/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[5, 211, 22, 19, 38, 28, 202],⟨areaIndex (2,7,8),true,(13349/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13349/125000)⟩, ⟨areaIndex (2,3,8),true,(21029/50000)⟩, ⟨areaIndex (2,3,4),false,(2249/4000)⟩,
   ⟨areaIndex (2,4,5),false,(624399/1000000)⟩, ⟨areaIndex (3,4,5),false,(59559/200000)⟩, ⟨areaIndex (1,2,5),true,(46609/125000)⟩,
   ⟨areaIndex (0,1,4),false,(709961/1000000)⟩, ⟨areaIndex (3,5,7),true,(430409/1000000)⟩, ⟨areaIndex (2,4,9),true,(6577/20000)⟩,
   ⟨areaIndex (2,4,5),true,(1751/4000)⟩, ⟨areaIndex (2,3,4),true,(375601/1000000)⟩, ⟨areaIndex (1,4,5),true,(197477/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[6, 212, 23, 20, 47, 22, 30],⟨areaIndex (3,7,8),true,(105407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[190, 208, 48, 40, 37, 11],⟨areaIndex (3,4,7),true,(38429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[191, 3, 230, 56, 191],⟨areaIndex (0,2,8),false,(188533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,5, false⟩,[192, 4, 231, 57, 240, 189, 187],⟨areaIndex (1,5,8),false,(227933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[193, 5, 232, 58, 36, 55],⟨areaIndex (3,5,8),true,(31857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[194, 6, 233, 59, 19, 210],⟨areaIndex (3,8,9),true,(43803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[67, 5, 74, 234, 232, 203, 46],⟨areaIndex (4,5,8),true,(12973/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[192, 206, 217, 36, 24, 59, 21],⟨areaIndex (0,3,7),true,(228271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[193, 207, 218, 37, 24, 23, 21],⟨areaIndex (0,4,7),true,(359673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[194, 208, 219, 38, 29, 63, 229],⟨areaIndex (0,7,8),true,(16397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[195, 209, 220, 39, 31, 11, 4],⟨areaIndex (3,7,8),true,(1891/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[196, 210, 221, 40, 223, 37, 36],⟨areaIndex (4,7,8),true,(3537/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3537/31250)⟩, ⟨areaIndex (3,7,8),true,(1891/8000)⟩, ⟨areaIndex (0,7,8),true,(16397/125000)⟩,
   ⟨areaIndex (0,4,7),true,(359673/1000000)⟩, ⟨areaIndex (0,3,7),true,(228271/500000)⟩, ⟨areaIndex (4,5,8),true,(12973/100000)⟩,
   ⟨areaIndex (3,8,9),true,(43803/250000)⟩, ⟨areaIndex (3,5,8),true,(31857/250000)⟩, ⟨areaIndex (1,5,8),false,(227933/500000)⟩,
   ⟨areaIndex (0,2,8),false,(188533/500000)⟩, ⟨areaIndex (3,4,7),true,(38429/200000)⟩, ⟨areaIndex (3,7,8),true,(105407/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[196, 7, 43, 33, 222, 206, 31],⟨areaIndex (7,8,9),true,(30863/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[15, 11, 216, 220, 253, 30, 29],⟨areaIndex (0,1,7),true,(101397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[16, 12, 217, 221, 66, 29],⟨areaIndex (0,2,7),true,(196679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[17, 13, 218, 222, 204, 51],⟨areaIndex (0,3,7),false,(576421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, false⟩,[18, 14, 219, 223, 204, 30, 29],⟨areaIndex (0,7,9),false,(352539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[19, 15, 220, 224, 22, 232, 28],⟨areaIndex (1,5,7),true,(41857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[20, 16, 221, 225, 69, 27],⟨areaIndex (2,5,7),true,(47139/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[21, 17, 222, 226, 21],⟨areaIndex (3,4,7),false,(301/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[22, 18, 223, 227, 166, 217],⟨areaIndex (3,5,7),false,(59157/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[23, 19, 224, 228, 24, 25],⟨areaIndex (4,5,7),false,(467097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[168, 29, 3, 229, 34, 27],⟨areaIndex (1,2,7),true,(115749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 215, 12, 18, 40, 260, 9],⟨areaIndex (0,1,8),true,(7157/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(7157/40000)⟩, ⟨areaIndex (1,2,7),true,(115749/1000000)⟩, ⟨areaIndex (4,5,7),false,(467097/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(59157/100000)⟩, ⟨areaIndex (3,4,7),false,(301/800)⟩, ⟨areaIndex (2,5,7),true,(47139/250000)⟩,
   ⟨areaIndex (1,5,7),true,(41857/100000)⟩, ⟨areaIndex (0,7,9),false,(352539/1000000)⟩, ⟨areaIndex (0,3,7),false,(576421/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(196679/1000000)⟩, ⟨areaIndex (0,1,7),true,(101397/500000)⟩, ⟨areaIndex (7,8,9),true,(30863/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 216, 13, 19, 76, 57, 9],⟨areaIndex (0,2,8),true,(222131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 217, 14, 20, 37, 30, 2],⟨areaIndex (1,2,8),true,(25891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[4, 218, 14, 19, 37, 8],⟨areaIndex (1,5,8),true,(24361/125000)⟩⟩, .regular ⟨.polynomial 68,[3, 50, 239],⟨areaIndex (0,1,4),true,(46671/125000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 20, 235],⟨areaIndex (0,2,3),true,(746221/1000000)⟩⟩, .regular ⟨.polynomial 0,[218, 21, 236],⟨areaIndex (0,2,7),false,(21319/62500)⟩⟩,
   .regular ⟨.polynomial 37,[5, 53, 56],⟨areaIndex (0,2,4),true,(4719/10000)⟩⟩, .regular ⟨.polynomial 61,[259, 21, 20],⟨areaIndex (0,3,7),true,(460551/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[260, 252, 26],⟨areaIndex (0,3,9),true,(90303/250000)⟩⟩, .regular ⟨.polynomial 62,[10, 55, 240],⟨areaIndex (1,2,3),true,(15317/40000)⟩⟩,
   .regular ⟨.polynomial 69,[246, 7, 27],⟨areaIndex (1,4,5),true,(208809/500000)⟩⟩, .regular ⟨.polynomial 39,[242, 238, 33],⟨areaIndex (2,3,4),true,(75629/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(75629/200000)⟩, ⟨areaIndex (1,4,5),true,(208809/500000)⟩, ⟨areaIndex (1,2,3),true,(15317/40000)⟩,
   ⟨areaIndex (0,3,9),true,(90303/250000)⟩, ⟨areaIndex (0,3,7),true,(460551/1000000)⟩, ⟨areaIndex (0,2,4),true,(4719/10000)⟩,
   ⟨areaIndex (0,2,7),false,(21319/62500)⟩, ⟨areaIndex (0,2,3),true,(746221/1000000)⟩, ⟨areaIndex (0,1,4),true,(46671/125000)⟩,
   ⟨areaIndex (1,5,8),true,(24361/125000)⟩, ⟨areaIndex (1,2,8),true,(25891/100000)⟩, ⟨areaIndex (0,2,8),true,(222131/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[243, 17, 43],⟨areaIndex (2,3,5),true,(142393/200000)⟩⟩, .regular ⟨.polynomial 40,[244, 37, 26],⟨areaIndex (2,3,8),true,(436167/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[64, 62, 31],⟨areaIndex (2,4,5),true,(110141/250000)⟩⟩, .regular ⟨.polynomial 43,[39, 238, 26],⟨areaIndex (2,8,9),true,(80811/250000)⟩⟩,
   .regular ⟨.polynomial 70,[35, 29, 232],⟨areaIndex (3,5,7),true,(456803/1000000)⟩⟩, .regular ⟨.polynomial 44,[34, 29, 233],⟨areaIndex (4,5,7),true,(167957/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 3, 47, 6, 188],⟨areaIndex (1,2,4),true,(170729/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 246, 250, 4, 45],⟨areaIndex (2,5,7),true,(47659/250000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 241, 270, 8, 47],⟨areaIndex (0,3,4),true,(7913/62500)⟩⟩, .regular ⟨.polynomial 72,[2, 242, 10, 9, 48],⟨areaIndex (1,3,4),true,(303773/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[283, 9, 78, 51, 230],⟨areaIndex (0,2,5),true,(110047/1000000)⟩⟩, .regular ⟨.polynomial 73,[284, 239, 269, 29, 43],⟨areaIndex (0,5,7),true,(26091/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(26091/250000)⟩, ⟨areaIndex (0,2,5),true,(110047/1000000)⟩, ⟨areaIndex (1,3,4),true,(303773/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(7913/62500)⟩, ⟨areaIndex (2,5,7),true,(47659/250000)⟩, ⟨areaIndex (1,2,4),true,(170729/500000)⟩,
   ⟨areaIndex (4,5,7),true,(167957/500000)⟩, ⟨areaIndex (3,5,7),true,(456803/1000000)⟩, ⟨areaIndex (2,8,9),true,(80811/250000)⟩,
   ⟨areaIndex (2,4,5),true,(110141/250000)⟩, ⟨areaIndex (2,3,8),true,(436167/1000000)⟩, ⟨areaIndex (2,3,5),true,(142393/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 48,[1, 245, 274, 11, 51],⟨areaIndex (0,3,5),true,(122433/1000000)⟩⟩, .regular ⟨.polynomial 74,[14, 241, 31, 42, 27],⟨areaIndex (1,5,8),true,(997/5000)⟩⟩,
   .regular ⟨.polynomial 75,[36, 244, 18, 260, 33],⟨areaIndex (1,3,7),true,(17499/100000)⟩⟩, .regular ⟨.polynomial 11,[19, 254, 42, 258, 31],⟨areaIndex (0,2,7),true,(202739/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 255, 43, 259, 22],⟨areaIndex (3,4,7),true,(223629/1000000)⟩⟩, .regular ⟨.polynomial 64,[2, 9, 35, 260, 32],⟨areaIndex (1,2,7),true,(61097/500000)⟩⟩,
   .regular ⟨.polynomial 76,[261, 12, 257, 13, 34],⟨areaIndex (2,5,7),true,(9797/50000)⟩⟩, .regular ⟨.polynomial 65,[283, 79, 277, 17, 52],⟨areaIndex (3,5,8),true,(147657/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[284, 16, 276, 18, 53],⟨areaIndex (3,8,9),true,(93651/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 285, 269, 28, 31, 12, 248],⟨areaIndex (2,4,8),true,(162447/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 25, 18, 13, 66, 286, 247],⟨areaIndex (4,8,9),true,(14617/100000)⟩⟩, .regular ⟨.polynomial 18,[4, 287, 251, 30, 59, 10, 43],⟨areaIndex (2,5,8),true,(174691/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(174691/1000000)⟩, ⟨areaIndex (4,8,9),true,(14617/100000)⟩, ⟨areaIndex (2,4,8),true,(162447/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(93651/500000)⟩, ⟨areaIndex (3,5,8),true,(147657/1000000)⟩, ⟨areaIndex (2,5,7),true,(9797/50000)⟩,
   ⟨areaIndex (1,2,7),true,(61097/500000)⟩, ⟨areaIndex (3,4,7),true,(223629/1000000)⟩, ⟨areaIndex (0,2,7),true,(202739/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(17499/100000)⟩, ⟨areaIndex (1,5,8),true,(997/5000)⟩, ⟨areaIndex (0,3,5),true,(122433/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 77,[257, 50, 18, 288, 7, 282, 39],⟨areaIndex (0,4,8),true,(108587/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 271, 266, 47, 28, 7, 249],⟨areaIndex (1,3,7),true,(47693/250000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 12, 259, 36, 25, 274, 65],⟨areaIndex (1,3,8),true,(66341/250000)⟩⟩, .regular ⟨.polynomial 78,[35, 255, 275, 15, 2, 45, 41],⟨areaIndex (0,1,8),true,(192423/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[35, 256, 26, 16, 292, 9, 43],⟨areaIndex (0,2,8),true,(225063/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 293, 2],⟨areaIndex (0,1,3),true,(550787/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 5, 278],⟨areaIndex (0,1,4),true,(39401/100000)⟩⟩, .regular ⟨.polynomial 79,[15, 35, 274],⟨areaIndex (0,2,3),true,(75629/100000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 7, 10],⟨areaIndex (0,2,4),true,(496097/1000000)⟩⟩, .regular ⟨.polynomial 28,[297, 289, 12],⟨areaIndex (0,3,9),true,(186651/500000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 290, 11],⟨areaIndex (0,4,9),true,(347757/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 9, 278],⟨areaIndex (1,2,3),true,(202983/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(202983/500000)⟩, ⟨areaIndex (0,4,9),true,(347757/1000000)⟩, ⟨areaIndex (0,3,9),true,(186651/500000)⟩,
   ⟨areaIndex (0,2,4),true,(496097/1000000)⟩, ⟨areaIndex (0,2,3),true,(75629/100000)⟩, ⟨areaIndex (0,1,4),true,(39401/100000)⟩,
   ⟨areaIndex (0,1,3),true,(550787/1000000)⟩, ⟨areaIndex (0,2,8),true,(225063/1000000)⟩, ⟨areaIndex (0,1,8),true,(192423/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(66341/250000)⟩, ⟨areaIndex (1,3,7),true,(47693/250000)⟩, ⟨areaIndex (0,4,8),true,(108587/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[279, 275, 19],⟨areaIndex (2,3,4),true,(409629/1000000)⟩⟩, .regular ⟨.polynomial 80,[35, 13, 17],⟨areaIndex (2,3,5),true,(151703/200000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 14, 67],⟨areaIndex (2,4,5),true,(116717/250000)⟩⟩, .regular ⟨.polynomial 58,[19, 64, 267],⟨areaIndex (3,5,7),true,(59629/125000)⟩⟩,
   .regular ⟨.polynomial 59,[30],⟨areaIndex (0,1,4),false,(696227/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(202983/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(590371/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,3,4),false,(133283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[3, 292, 19, 16, 12, 8, 7],⟨areaIndex (2,3,8),true,(453773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[4, 293, 20, 17, 29, 27, 284],⟨areaIndex (2,7,8),true,(112211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[271, 289, 50, 30, 37, 9],⟨areaIndex (3,4,7),true,(112519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,5, false⟩,[272, 2, 311, 18, 320, 269, 267],⟨areaIndex (1,5,8),false,(103877/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(103877/250000)⟩, ⟨areaIndex (3,4,7),true,(112519/500000)⟩, ⟨areaIndex (2,7,8),true,(112211/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(453773/1000000)⟩, ⟨areaIndex (2,3,4),false,(133283/250000)⟩, ⟨areaIndex (2,4,5),false,(590371/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(202983/500000)⟩, ⟨areaIndex (0,1,4),false,(696227/1000000)⟩, ⟨areaIndex (3,5,7),true,(59629/125000)⟩,
   ⟨areaIndex (2,4,5),true,(116717/250000)⟩, ⟨areaIndex (2,3,5),true,(151703/200000)⟩, ⟨areaIndex (2,3,4),true,(409629/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[273, 3, 312, 19, 14, 289],⟨areaIndex (3,8,9),true,(199903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[69, 74, 75, 313, 311, 282, 43],⟨areaIndex (4,5,8),true,(132191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[271, 285, 296, 32, 20, 18, 16],⟨areaIndex (0,3,7),true,(487539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[272, 286, 297, 33, 20, 18, 16],⟨areaIndex (0,4,7),true,(387419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[273, 287, 298, 34, 24, 23, 308],⟨areaIndex (0,7,8),true,(70091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[274, 288, 299, 35, 26, 8, 4],⟨areaIndex (3,7,8),true,(26499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[275, 289, 300, 36, 302, 32, 31],⟨areaIndex (4,7,8),true,(60697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 8, 294, 298, 23, 22],⟨areaIndex (0,2,7),true,(218467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[12, 9, 295, 299, 281, 47],⟨areaIndex (0,3,7),false,(557831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 10, 296, 300, 19, 18],⟨areaIndex (2,5,7),true,(53439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[14, 11, 297, 301, 14],⟨areaIndex (3,4,7),false,(86783/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[15, 12, 298, 302, 241, 292],⟨areaIndex (3,5,7),false,(287171/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(287171/500000)⟩, ⟨areaIndex (3,4,7),false,(86783/250000)⟩, ⟨areaIndex (2,5,7),true,(53439/250000)⟩,
   ⟨areaIndex (0,3,7),false,(557831/1000000)⟩, ⟨areaIndex (0,2,7),true,(218467/1000000)⟩, ⟨areaIndex (4,7,8),true,(60697/500000)⟩,
   ⟨areaIndex (3,7,8),true,(26499/100000)⟩, ⟨areaIndex (0,7,8),true,(70091/500000)⟩, ⟨areaIndex (0,4,7),true,(387419/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(487539/1000000)⟩, ⟨areaIndex (4,5,8),true,(132191/1000000)⟩, ⟨areaIndex (3,8,9),true,(199903/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[242, 20, 2, 303, 24, 18],⟨areaIndex (1,2,7),true,(137301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 289, 7, 41, 29, 50, 5],⟨areaIndex (0,2,8),true,(242563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 290, 8, 42, 26, 20, 1],⟨areaIndex (1,2,8),true,(304761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 291, 9, 43, 25, 5],⟨areaIndex (2,5,8),true,(11111/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[4, 292, 10, 44, 4],⟨areaIndex (3,5,8),false,(6761/31250)⟩⟩, .regular ⟨.polynomial 0,[9, 14, 308],⟨areaIndex (0,2,3),true,(399503/500000)⟩⟩,
   .regular ⟨.polynomial 0,[291, 15, 309],⟨areaIndex (0,2,7),false,(310107/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 42, 45],⟨areaIndex (0,2,4),true,(513597/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[332, 15, 14],⟨areaIndex (0,3,7),true,(124543/250000)⟩⟩, .regular ⟨.polynomial 62,[8, 43, 312],⟨areaIndex (1,2,3),true,(421073/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[313, 309, 23],⟨areaIndex (2,3,4),true,(205519/500000)⟩⟩, .regular ⟨.polynomial 3,[314, 13, 31],⟨areaIndex (2,3,5),true,(195947/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(195947/250000)⟩, ⟨areaIndex (2,3,4),true,(205519/500000)⟩, ⟨areaIndex (1,2,3),true,(421073/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(124543/250000)⟩, ⟨areaIndex (0,2,4),true,(513597/1000000)⟩, ⟨areaIndex (0,2,7),false,(310107/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(399503/500000)⟩, ⟨areaIndex (3,5,8),false,(6761/31250)⟩, ⟨areaIndex (2,5,8),true,(11111/62500)⟩,
   ⟨areaIndex (1,2,8),true,(304761/1000000)⟩, ⟨areaIndex (0,2,8),true,(242563/1000000)⟩, ⟨areaIndex (1,2,7),true,(137301/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[315, 26, 18],⟨areaIndex (2,3,8),true,(470201/1000000)⟩⟩, .regular ⟨.polynomial 41,[51, 9, 23],⟨areaIndex (2,4,5),true,(236207/500000)⟩⟩,
   .regular ⟨.polynomial 70,[54, 20, 302],⟨areaIndex (3,5,7),true,(505647/1000000)⟩⟩, .regular ⟨.polynomial 44,[25, 20, 303],⟨areaIndex (4,5,7),true,(69317/200000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 2, 34, 5, 258],⟨areaIndex (1,2,4),true,(201647/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 316, 320, 3, 33],⟨areaIndex (2,5,7),true,(54783/250000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 311, 340, 7, 35],⟨areaIndex (0,3,4),true,(29131/200000)⟩⟩, .regular ⟨.polynomial 81,[352, 15, 337, 37, 31],⟨areaIndex (0,2,5),true,(65327/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 313, 342, 8, 37],⟨areaIndex (0,3,5),true,(2881/20000)⟩⟩, .regular ⟨.polynomial 82,[9, 309, 3, 61, 21],⟨areaIndex (2,5,8),true,(733/4000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 321, 30, 325, 23],⟨areaIndex (0,2,7),true,(118629/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 322, 31, 326, 16],⟨areaIndex (3,4,7),true,(53117/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(53117/200000)⟩, ⟨areaIndex (0,2,7),true,(118629/500000)⟩, ⟨areaIndex (2,5,8),true,(733/4000)⟩,
   ⟨areaIndex (0,3,5),true,(2881/20000)⟩, ⟨areaIndex (0,2,5),true,(65327/500000)⟩, ⟨areaIndex (0,3,4),true,(29131/200000)⟩,
   ⟨areaIndex (2,5,7),true,(54783/250000)⟩, ⟨areaIndex (1,2,4),true,(201647/500000)⟩, ⟨areaIndex (4,5,7),true,(69317/200000)⟩,
   ⟨areaIndex (3,5,7),true,(505647/1000000)⟩, ⟨areaIndex (2,4,5),true,(236207/500000)⟩, ⟨areaIndex (2,3,8),true,(470201/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 76,[327, 8, 323, 9, 25],⟨areaIndex (2,5,7),true,(228321/1000000)⟩⟩, .regular ⟨.polynomial 65,[349, 3, 343, 12, 20],⟨areaIndex (0,2,8),true,(280889/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[350, 314, 344, 32, 21],⟨areaIndex (0,7,8),true,(153883/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 351, 335, 21, 24, 8, 314],⟨areaIndex (2,4,8),true,(94729/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 352, 316, 22, 42, 7, 31],⟨areaIndex (2,5,8),true,(200249/1000000)⟩⟩, .regular ⟨.polynomial 77,[322, 2, 13, 353, 5, 347, 29],⟨areaIndex (0,4,8),true,(62021/500000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 0, 2],⟨areaIndex (0,2,4),true,(594389/1000000)⟩⟩, .regular ⟨.polynomial 84,[355, 4, 37],⟨areaIndex (0,3,7),true,(511873/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 3, 42],⟨areaIndex (2,4,5),true,(260949/500000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,3,4),false,(239051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[319, 337, 2, 11, 3, 0],⟨areaIndex (2,4,7),false,(91339/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(91339/1000000)⟩, ⟨areaIndex (2,3,4),false,(239051/500000)⟩, ⟨areaIndex (2,4,5),true,(260949/500000)⟩,
   ⟨areaIndex (0,3,7),true,(511873/1000000)⟩, ⟨areaIndex (0,2,4),true,(594389/1000000)⟩, ⟨areaIndex (0,4,8),true,(62021/500000)⟩,
   ⟨areaIndex (2,5,8),true,(200249/1000000)⟩, ⟨areaIndex (2,4,8),true,(94729/500000)⟩, ⟨areaIndex (0,7,8),true,(153883/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(280889/1000000)⟩, ⟨areaIndex (2,5,7),true,(228321/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  exact false_of_endpoints (l := 334) (u := 0)
    (index := areaIndex (2,4,7)) (low := (93/1000))
    (high := (91339/1000000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppppStage0
