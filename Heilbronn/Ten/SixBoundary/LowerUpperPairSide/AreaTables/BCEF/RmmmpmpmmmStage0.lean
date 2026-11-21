module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((28387/200000),(7689/10000)), ((108377/1000000),(201211/500000)), ((58071/125000),(881577/1000000)), ((151971/250000),(907/1000)), ((108377/1000000),(834863/1000000)), ((151971/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((5143/15625),(391483/500000)), ((120279/1000000),(560599/1000000)), ((1361/5000),(907/1000)), ((180419/500000),(801157/1000000)), ((71/100),(1)), ((120279/1000000),(556159/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(813691/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(99225709289/125000000000)⟩,
   ⟨areaIndex (2,4,5),false,(106647538353/125000000000)⟩, ⟨areaIndex (2,3,5),false,(119599397/125000000)⟩, ⟨areaIndex (2,3,4),false,(858497237/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(989920939/1000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(786721/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,9),false,(745843768643/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(151971/250000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1158054197/10000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(108377/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (813691/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (99225709289/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (106647538353/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119599397/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (858497237/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989920939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (786721/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (745843768643/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151971/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1158054197/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 0 1 2 3 5 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 3 2 4 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 2 5 7 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 3 0 5 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 5 0 3 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 1 4 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 8 0 2 3 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 8 9 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,1,3,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 7 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 0 1 3 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 1 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 0 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,1,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 8 9 0 2 3 4

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,3,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[29, 24, 28, 25, 3],⟨areaIndex (2,3,7),true,(5303/50000)⟩⟩, .regular ⟨.polynomial 1,[56, 35, 48, 41, 12],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 62, 25, 61, 0, 59, 6],⟨areaIndex (0,1,8),true,(101063/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 38, 27, 40, 28, 39, 10],⟨areaIndex (4,5,7),true,(31247/200000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 38, 26, 40, 27, 39, 11],⟨areaIndex (5,7,8),true,(13131/100000)⟩⟩, .regular ⟨.polynomial 5,[49, 32, 46, 33, 48, 4, 14],⟨areaIndex (5,7,9),true,(23313/250000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 30, 24, 60, 54, 32, 10],⟨areaIndex (0,4,7),true,(11973/100000)⟩⟩, .regular ⟨.polynomial 7,[19, 43, 37, 26, 40, 22, 7],⟨areaIndex (1,4,8),true,(133253/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 20, 35, 53, 59, 25, 16],⟨areaIndex (2,4,8),true,(63007/500000)⟩⟩, .regular ⟨.polynomial 9,[28, 29, 35, 22, 37, 21, 14],⟨areaIndex (5,8,9),true,(57739/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 57, 44],⟨areaIndex (0,1,3),true,(287063/1000000)⟩⟩, .regular ⟨.polynomial 11,[64, 4, 36],⟨areaIndex (0,2,4),true,(30573/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(30573/100000)⟩, ⟨areaIndex (0,1,3),true,(287063/1000000)⟩, ⟨areaIndex (5,8,9),true,(57739/500000)⟩,
   ⟨areaIndex (2,4,8),true,(63007/500000)⟩, ⟨areaIndex (1,4,8),true,(133253/1000000)⟩, ⟨areaIndex (0,4,7),true,(11973/100000)⟩,
   ⟨areaIndex (5,7,9),true,(23313/250000)⟩, ⟨areaIndex (5,7,8),true,(13131/100000)⟩, ⟨areaIndex (4,5,7),true,(31247/200000)⟩,
   ⟨areaIndex (0,1,8),true,(101063/1000000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(5303/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 47, 11],⟨areaIndex (1,2,3),true,(14603/50000)⟩⟩, .regular ⟨.polynomial 13,[47, 5, 30],⟨areaIndex (1,3,4),true,(319253/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 5, 31],⟨areaIndex (2,3,4),true,(328767/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 39, 11],⟨areaIndex (2,4,5),true,(68447/200000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 38, 11],⟨areaIndex (2,5,8),true,(31731/100000)⟩⟩, .regular ⟨.polynomial 17,[41, 38, 11],⟨areaIndex (2,5,9),true,(69813/250000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 32, 13],⟨areaIndex (3,5,7),true,(31731/100000)⟩⟩, .regular ⟨.polynomial 19,[34, 32, 9],⟨areaIndex (3,5,9),true,(150739/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (1,2,5),true,(14603/50000)⟩⟩, .regular ⟨.polynomial 21,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (2,4,5),false,(671233/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(131553/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(131553/200000)⟩, ⟨areaIndex (2,4,5),false,(671233/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(14603/50000)⟩, ⟨areaIndex (3,5,9),true,(150739/500000)⟩, ⟨areaIndex (3,5,7),true,(31731/100000)⟩,
   ⟨areaIndex (2,5,9),true,(69813/250000)⟩, ⟨areaIndex (2,5,8),true,(31731/100000)⟩, ⟨areaIndex (2,4,5),true,(68447/200000)⟩,
   ⟨areaIndex (2,3,4),true,(328767/1000000)⟩, ⟨areaIndex (1,3,4),true,(319253/1000000)⟩, ⟨areaIndex (1,2,3),true,(14603/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[35, 58, 71, 21, 84, 33],⟨areaIndex (0,2,8),false,(169807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[36, 59, 72, 22, 80, 12],⟨areaIndex (2,3,8),true,(55613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[35, 25, 74, 79, 72, 10, 45],⟨areaIndex (4,5,7),true,(85537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[36, 1, 74, 79, 73, 11, 46],⟨areaIndex (4,5,8),true,(7439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[3, 50, 70, 81, 83, 2],⟨areaIndex (2,3,7),true,(110251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[36, 0, 64, 68, 87, 17, 79],⟨areaIndex (0,4,7),true,(67909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 45, 13, 4, 90, 19, 87],⟨areaIndex (0,1,8),true,(40223/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 55, 56, 40, 81, 80],⟨areaIndex (0,3,7),false,(153729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 56, 57, 17, 60],⟨areaIndex (2,3,7),true,(28341/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 6, 57, 58, 11, 52],⟨areaIndex (3,5,7),false,(20087/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 7, 58, 59, 61, 50, 14],⟨areaIndex (3,7,9),true,(29531/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[37, 29, 56, 59, 95, 92, 91],⟨areaIndex (0,1,7),true,(114791/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(114791/1000000)⟩, ⟨areaIndex (3,7,9),true,(29531/200000)⟩, ⟨areaIndex (3,5,7),false,(20087/31250)⟩,
   ⟨areaIndex (2,3,7),true,(28341/200000)⟩, ⟨areaIndex (0,3,7),false,(153729/250000)⟩, ⟨areaIndex (0,1,8),true,(40223/250000)⟩,
   ⟨areaIndex (0,4,7),true,(67909/500000)⟩, ⟨areaIndex (2,3,7),true,(110251/1000000)⟩, ⟨areaIndex (4,5,8),true,(7439/62500)⟩,
   ⟨areaIndex (4,5,7),true,(85537/500000)⟩, ⟨areaIndex (2,3,8),true,(55613/500000)⟩, ⟨areaIndex (0,2,8),false,(169807/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[38, 30, 57, 60, 27, 8, 48],⟨areaIndex (4,7,8),true,(99927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[38, 49, 50, 54, 92, 25, 88],⟨areaIndex (0,2,8),true,(169097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[39, 50, 51, 55, 86, 8, 79],⟨areaIndex (0,7,8),true,(61831/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[40, 51, 52, 56, 67, 23, 21],⟨areaIndex (2,5,8),true,(34327/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[41, 52, 53, 57, 7, 65, 61],⟨areaIndex (2,7,8),true,(49763/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[42, 53, 54, 58, 22, 14, 35],⟨areaIndex (5,7,8),true,(26741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[8, 0, 56, 57, 70, 9],⟨areaIndex (2,3,8),true,(7557/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 1, 57, 58, 70, 25, 64],⟨areaIndex (2,8,9),true,(119947/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 58],⟨areaIndex (0,2,3),true,(43711/62500)⟩⟩, .regular ⟨.polynomial 24,[4, 59],⟨areaIndex (2,3,5),true,(43711/62500)⟩⟩,
   .regular ⟨.polynomial 25,[15, 93, 80],⟨areaIndex (0,1,3),true,(86723/250000)⟩⟩, .regular ⟨.polynomial 26,[94, 8, 61],⟨areaIndex (0,3,7),true,(154831/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(154831/500000)⟩, ⟨areaIndex (0,1,3),true,(86723/250000)⟩, ⟨areaIndex (2,3,5),true,(43711/62500)⟩,
   ⟨areaIndex (0,2,3),true,(43711/62500)⟩, ⟨areaIndex (2,8,9),true,(119947/1000000)⟩, ⟨areaIndex (2,3,8),true,(7557/62500)⟩,
   ⟨areaIndex (5,7,8),true,(26741/200000)⟩, ⟨areaIndex (2,7,8),true,(49763/500000)⟩, ⟨areaIndex (2,5,8),true,(34327/100000)⟩,
   ⟨areaIndex (0,7,8),true,(61831/500000)⟩, ⟨areaIndex (0,2,8),true,(169097/500000)⟩, ⟨areaIndex (4,7,8),true,(99927/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[87, 83, 15],⟨areaIndex (1,2,3),true,(65541/200000)⟩⟩, .regular ⟨.polynomial 28,[6, 40, 66],⟨areaIndex (2,3,4),true,(169963/500000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 74, 23],⟨areaIndex (2,4,5),true,(178537/500000)⟩⟩, .regular ⟨.polynomial 30,[68, 65, 14],⟨areaIndex (3,4,7),true,(285927/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 76, 6, 77, 29],⟨areaIndex (2,3,7),true,(35999/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 67, 100, 0, 21],⟨areaIndex (2,3,8),true,(127551/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 8, 103, 33, 60],⟨areaIndex (0,2,5),true,(46571/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 74, 101, 9, 32],⟨areaIndex (0,3,5),true,(27451/250000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 100, 75, 109, 5, 8, 34],⟨areaIndex (0,4,7),true,(1663/10000)⟩⟩, .regular ⟨.polynomial 3,[6, 92, 81, 43, 82, 93, 64],⟨areaIndex (4,5,7),true,(172091/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 92, 17, 94, 18, 93, 65],⟨areaIndex (5,7,8),true,(72819/500000)⟩⟩, .regular ⟨.polynomial 35,[12, 19, 93, 4, 106, 38, 37],⟨areaIndex (0,1,8),true,(5337/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(5337/31250)⟩, ⟨areaIndex (5,7,8),true,(72819/500000)⟩, ⟨areaIndex (4,5,7),true,(172091/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(1663/10000)⟩, ⟨areaIndex (0,3,5),true,(27451/250000)⟩, ⟨areaIndex (0,2,5),true,(46571/500000)⟩,
   ⟨areaIndex (2,3,8),true,(127551/1000000)⟩, ⟨areaIndex (2,3,7),true,(35999/250000)⟩, ⟨areaIndex (3,4,7),true,(285927/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(178537/500000)⟩, ⟨areaIndex (2,3,4),true,(169963/500000)⟩, ⟨areaIndex (1,2,3),true,(65541/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[46, 84, 8, 39, 95, 9, 38],⟨areaIndex (1,4,7),true,(80709/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 33, 5, 52, 6, 78, 39],⟨areaIndex (0,4,8),true,(116583/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 74, 89, 0, 113, 79, 70],⟨areaIndex (2,4,8),true,(129437/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 35, 99, 0, 42, 80, 41],⟨areaIndex (1,4,8),true,(159701/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 105, 8, 85, 9, 29, 73],⟨areaIndex (5,7,9),true,(49967/500000)⟩⟩, .regular ⟨.polynomial 9,[84, 21, 14, 78, 19, 77, 41],⟨areaIndex (5,8,9),true,(20791/125000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 113, 100],⟨areaIndex (0,1,3),true,(22299/62500)⟩⟩, .regular ⟨.polynomial 11,[120, 10, 92],⟨areaIndex (0,2,4),true,(3523/10000)⟩⟩,
   .regular ⟨.polynomial 12,[107, 103, 15],⟨areaIndex (1,2,3),true,(82499/250000)⟩⟩, .regular ⟨.polynomial 40,[108, 8, 94],⟨areaIndex (1,2,4),true,(173709/500000)⟩⟩,
   .regular ⟨.polynomial 13,[104, 6, 87],⟨areaIndex (1,3,4),true,(345701/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 8, 88],⟨areaIndex (2,3,4),true,(87497/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(87497/250000)⟩, ⟨areaIndex (1,3,4),true,(345701/1000000)⟩, ⟨areaIndex (1,2,4),true,(173709/500000)⟩,
   ⟨areaIndex (1,2,3),true,(82499/250000)⟩, ⟨areaIndex (0,2,4),true,(3523/10000)⟩, ⟨areaIndex (0,1,3),true,(22299/62500)⟩,
   ⟨areaIndex (5,8,9),true,(20791/125000)⟩, ⟨areaIndex (5,7,9),true,(49967/500000)⟩, ⟨areaIndex (1,4,8),true,(159701/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(129437/1000000)⟩, ⟨areaIndex (0,4,8),true,(116583/1000000)⟩, ⟨areaIndex (1,4,7),true,(80709/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[97, 96, 14],⟨areaIndex (2,4,5),true,(358091/1000000)⟩⟩, .regular ⟨.polynomial 17,[97, 94, 8],⟨areaIndex (2,5,9),true,(142967/500000)⟩⟩,
   .regular ⟨.polynomial 18,[89, 88, 15],⟨areaIndex (3,5,7),true,(165819/500000)⟩⟩, .regular ⟨.polynomial 19,[90, 88, 9],⟨areaIndex (3,5,9),true,(44041/125000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (1,2,5),true,(82499/250000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(162503/250000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,4),false,(641909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[89, 110, 120, 43, 17, 15, 91],⟨areaIndex (4,7,8),true,(104257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[89, 27, 32, 133, 126, 7, 99],⟨areaIndex (4,5,7),true,(185167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[90, 27, 128, 43, 127, 8, 100],⟨areaIndex (4,5,8),true,(3017/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[89, 29, 117, 121, 139, 27, 26],⟨areaIndex (0,5,7),true,(9527/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[61, 8, 107, 30, 143, 16, 140],⟨areaIndex (0,1,7),true,(120047/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120047/1000000)⟩, ⟨areaIndex (0,5,7),true,(9527/100000)⟩, ⟨areaIndex (4,5,8),true,(3017/25000)⟩,
   ⟨areaIndex (4,5,7),true,(185167/1000000)⟩, ⟨areaIndex (4,7,8),true,(104257/1000000)⟩, ⟨areaIndex (2,3,4),false,(641909/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(162503/250000)⟩, ⟨areaIndex (1,2,5),true,(82499/250000)⟩, ⟨areaIndex (3,5,9),true,(44041/125000)⟩,
   ⟨areaIndex (3,5,7),true,(165819/500000)⟩, ⟨areaIndex (2,5,9),true,(142967/500000)⟩, ⟨areaIndex (2,4,5),true,(358091/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[62, 99, 44, 30, 144, 17, 141],⟨areaIndex (0,1,8),true,(192833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 109, 110, 94, 135, 29],⟨areaIndex (0,3,7),false,(60351/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 110, 111, 16, 9],⟨areaIndex (1,2,7),true,(2423/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 111, 112, 15, 41],⟨areaIndex (2,3,7),true,(150137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 112, 113, 66, 107],⟨areaIndex (3,5,7),false,(317079/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 113, 114, 116, 105, 13],⟨areaIndex (3,7,9),true,(78357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[91, 102, 103, 107, 45, 22, 141],⟨areaIndex (0,2,8),true,(69031/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[92, 103, 104, 108, 45, 18, 17],⟨areaIndex (2,5,8),true,(351007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[93, 104, 105, 109, 4, 117, 113],⟨areaIndex (2,7,8),true,(6291/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 34, 107, 108, 120, 19, 114],⟨areaIndex (2,8,9),true,(121293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[94, 28, 107, 109, 46, 11, 135],⟨areaIndex (0,7,8),true,(137547/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 109],⟨areaIndex (0,2,3),true,(350253/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(350253/500000)⟩, ⟨areaIndex (0,7,8),true,(137547/1000000)⟩, ⟨areaIndex (2,8,9),true,(121293/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6291/62500)⟩, ⟨areaIndex (2,5,8),true,(351007/1000000)⟩, ⟨areaIndex (0,2,8),true,(69031/200000)⟩,
   ⟨areaIndex (3,7,9),true,(78357/500000)⟩, ⟨areaIndex (3,5,7),false,(317079/500000)⟩, ⟨areaIndex (2,3,7),true,(150137/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2423/25000)⟩, ⟨areaIndex (0,3,7),false,(60351/100000)⟩, ⟨areaIndex (0,1,8),true,(192833/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[3, 110],⟨areaIndex (2,3,5),true,(350253/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 144, 131],⟨areaIndex (0,1,3),true,(378833/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[145, 3, 112],⟨areaIndex (0,3,7),true,(323547/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 134, 11],⟨areaIndex (1,2,3),true,(340057/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 39, 125],⟨areaIndex (1,2,4),true,(175669/500000)⟩⟩, .regular ⟨.polynomial 29,[126, 125, 20],⟨areaIndex (2,4,5),true,(371167/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[119, 116, 22],⟨areaIndex (3,4,7),true,(290257/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 127, 26, 128, 25],⟨areaIndex (1,2,7),true,(97481/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 128, 7, 129, 26],⟨areaIndex (2,3,7),true,(75149/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 119, 152, 0, 19],⟨areaIndex (2,3,8),true,(131107/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[163, 9, 50, 29, 112],⟨areaIndex (0,2,5),true,(51207/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 126, 153, 10, 29],⟨areaIndex (0,3,5),true,(114877/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(114877/1000000)⟩, ⟨areaIndex (0,2,5),true,(51207/500000)⟩, ⟨areaIndex (2,3,8),true,(131107/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(75149/500000)⟩, ⟨areaIndex (1,2,7),true,(97481/1000000)⟩, ⟨areaIndex (3,4,7),true,(290257/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(371167/1000000)⟩, ⟨areaIndex (1,2,4),true,(175669/500000)⟩, ⟨areaIndex (1,2,3),true,(340057/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(323547/1000000)⟩, ⟨areaIndex (0,1,3),true,(378833/1000000)⟩, ⟨areaIndex (2,3,5),true,(350253/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[36, 25, 127, 161, 6, 9, 86],⟨areaIndex (0,4,7),true,(178701/1000000)⟩⟩, .regular ⟨.polynomial 4,[133, 143, 16, 145, 17, 144, 116],⟨areaIndex (5,7,8),true,(29533/200000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 134, 7, 33, 145, 8, 88],⟨areaIndex (1,4,7),true,(179109/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 29, 3, 48, 4, 128, 89],⟨areaIndex (0,4,8),true,(1201/10000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 124, 139, 0, 163, 129, 120],⟨areaIndex (2,4,8),true,(64993/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 31, 149, 0, 36, 130, 91],⟨areaIndex (1,4,8),true,(831/5000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 155, 6, 135, 7, 24, 123],⟨areaIndex (5,7,9),true,(103161/1000000)⟩⟩, .regular ⟨.polynomial 9,[134, 21, 13, 128, 18, 127, 36],⟨areaIndex (5,8,9),true,(172837/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[169, 7, 141],⟨areaIndex (0,2,4),true,(364701/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 152, 12],⟨areaIndex (1,2,3),true,(340779/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 7, 143],⟨areaIndex (1,2,4),true,(36959/100000)⟩⟩, .regular ⟨.polynomial 13,[153, 5, 136],⟨areaIndex (1,3,4),true,(1761/5000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(1761/5000)⟩, ⟨areaIndex (1,2,4),true,(36959/100000)⟩, ⟨areaIndex (1,2,3),true,(340779/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(364701/1000000)⟩, ⟨areaIndex (5,8,9),true,(172837/1000000)⟩, ⟨areaIndex (5,7,9),true,(103161/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(831/5000)⟩, ⟨areaIndex (2,4,8),true,(64993/500000)⟩, ⟨areaIndex (0,4,8),true,(1201/10000)⟩,
   ⟨areaIndex (1,4,7),true,(179109/1000000)⟩, ⟨areaIndex (5,7,8),true,(29533/200000)⟩, ⟨areaIndex (0,4,7),true,(178701/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[14, 7, 137],⟨areaIndex (2,3,4),true,(354093/1000000)⟩⟩, .regular ⟨.polynomial 17,[145, 142, 6],⟨areaIndex (2,5,9),true,(289161/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[137, 136, 12],⟨areaIndex (3,5,7),true,(66733/200000)⟩⟩, .regular ⟨.polynomial 19,[138, 136, 7],⟨areaIndex (3,5,9),true,(358837/1000000)⟩⟩,
   .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [21, 38] ⟨areaIndex (0,3,4),true,(59511/500000)⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (1,2,5),true,(340779/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(645907/1000000)⟩⟩, .regular ⟨.polynomial 22,[25],⟨areaIndex (2,3,4),false,(628833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[138, 159, 169, 44, 16, 14, 140],⟨areaIndex (4,7,8),true,(52753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[138, 24, 30, 182, 175, 27, 148],⟨areaIndex (4,5,7),true,(3881/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[139, 24, 177, 39, 176, 28, 149],⟨areaIndex (4,5,8),true,(24409/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[138, 26, 166, 27, 188, 24, 23],⟨areaIndex (0,5,7),true,(48667/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(48667/500000)⟩, ⟨areaIndex (4,5,8),true,(24409/200000)⟩, ⟨areaIndex (4,5,7),true,(3881/20000)⟩,
   ⟨areaIndex (4,7,8),true,(52753/500000)⟩, ⟨areaIndex (2,3,4),false,(628833/1000000)⟩, ⟨areaIndex (2,4,5),false,(645907/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(340779/1000000)⟩, ⟨areaIndex (0,3,4),true,(59511/500000)⟩, ⟨areaIndex (3,5,9),true,(358837/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(66733/200000)⟩, ⟨areaIndex (2,5,9),true,(289161/1000000)⟩, ⟨areaIndex (2,3,4),true,(354093/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[110, 9, 156, 27, 192, 34, 189],⟨areaIndex (0,1,7),true,(30577/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[111, 148, 41, 27, 193, 35, 190],⟨areaIndex (0,1,8),true,(6363/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 158, 159, 143, 9, 26],⟨areaIndex (0,3,7),false,(150123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 159, 160, 16, 9],⟨areaIndex (1,2,7),true,(102281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 160, 161, 15, 39],⟨areaIndex (2,3,7),true,(37961/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 161, 162, 115, 156],⟨areaIndex (3,5,7),false,(79053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 162, 163, 165, 154, 14],⟨areaIndex (3,7,9),true,(158057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[140, 151, 152, 156, 43, 22, 190],⟨areaIndex (0,2,8),true,(43371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[141, 152, 153, 157, 43, 38, 18],⟨areaIndex (2,5,8),true,(44409/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[142, 153, 154, 158, 4, 166, 162],⟨areaIndex (2,7,8),true,(20177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 156, 157, 169, 20, 163],⟨areaIndex (2,8,9),true,(60923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[143, 27, 156, 158, 44, 11, 184],⟨areaIndex (0,7,8),true,(71233/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(71233/500000)⟩, ⟨areaIndex (2,8,9),true,(60923/500000)⟩, ⟨areaIndex (2,7,8),true,(20177/200000)⟩,
   ⟨areaIndex (2,5,8),true,(44409/125000)⟩, ⟨areaIndex (0,2,8),true,(43371/125000)⟩, ⟨areaIndex (3,7,9),true,(158057/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(79053/125000)⟩, ⟨areaIndex (2,3,7),true,(37961/250000)⟩, ⟨areaIndex (1,2,7),true,(102281/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(150123/250000)⟩, ⟨areaIndex (0,1,8),true,(6363/31250)⟩, ⟨areaIndex (0,1,7),true,(30577/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[2, 158],⟨areaIndex (0,2,3),true,(140147/200000)⟩⟩, .regular ⟨.polynomial 24,[3, 159],⟨areaIndex (2,3,5),true,(140147/200000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 193, 180],⟨areaIndex (0,1,3),true,(24351/62500)⟩⟩, .regular ⟨.polynomial 26,[194, 3, 161],⟨areaIndex (0,3,7),true,(164233/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 183, 11],⟨areaIndex (1,2,3),true,(2777/8000)⟩⟩, .regular ⟨.polynomial 41,[13, 38, 174],⟨areaIndex (1,2,4),true,(37439/100000)⟩⟩,
   .regular ⟨.polynomial 29,[175, 174, 20],⟨areaIndex (2,4,5),true,(7601/20000)⟩⟩, .regular ⟨.polynomial 30,[168, 165, 22],⟨areaIndex (3,4,7),true,(145753/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 176, 26, 177, 25],⟨areaIndex (1,2,7),true,(25743/250000)⟩⟩, .regular ⟨.polynomial 0,[32, 177, 7, 178, 26],⟨areaIndex (2,3,7),true,(151877/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[162, 26, 29, 181, 9],⟨areaIndex (3,4,9),false,(3451/5000)⟩⟩, .regular ⟨.polynomial 31,[10, 169, 202, 1, 20],⟨areaIndex (2,3,8),true,(66023/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(66023/500000)⟩, ⟨areaIndex (3,4,9),false,(3451/5000)⟩, ⟨areaIndex (2,3,7),true,(151877/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25743/250000)⟩, ⟨areaIndex (3,4,7),true,(145753/500000)⟩, ⟨areaIndex (2,4,5),true,(7601/20000)⟩,
   ⟨areaIndex (1,2,4),true,(37439/100000)⟩, ⟨areaIndex (1,2,3),true,(2777/8000)⟩, ⟨areaIndex (0,3,7),true,(164233/500000)⟩,
   ⟨areaIndex (0,1,3),true,(24351/62500)⟩, ⟨areaIndex (2,3,5),true,(140147/200000)⟩, ⟨areaIndex (0,2,3),true,(140147/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[213, 10, 48, 30, 162],⟨areaIndex (0,2,5),true,(52689/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 176, 203, 11, 30],⟨areaIndex (0,3,5),true,(116067/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 26, 177, 211, 7, 10, 136],⟨areaIndex (0,4,7),true,(11573/62500)⟩⟩, .regular ⟨.polynomial 4,[183, 193, 17, 195, 18, 194, 166],⟨areaIndex (5,7,8),true,(148437/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 184, 8, 34, 195, 9, 138],⟨areaIndex (1,4,7),true,(92303/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 30, 3, 48, 4, 178, 139],⟨areaIndex (0,4,8),true,(121729/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 174, 189, 0, 213, 179, 170],⟨areaIndex (2,4,8),true,(65103/500000)⟩⟩, .regular ⟨.polynomial 38,[14, 32, 199, 0, 37, 180, 141],⟨areaIndex (1,4,8),true,(42229/250000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 205, 6, 185, 7, 25, 173],⟨areaIndex (5,7,9),true,(10399/100000)⟩⟩, .regular ⟨.polynomial 9,[184, 22, 14, 178, 19, 177, 37],⟨areaIndex (5,8,9),true,(8893/50000)⟩⟩,
   .regular ⟨.polynomial 11,[219, 7, 191],⟨areaIndex (0,2,4),true,(11599/31250)⟩⟩, .regular ⟨.polynomial 12,[14, 202, 13],⟨areaIndex (1,2,3),true,(347849/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(347849/1000000)⟩, ⟨areaIndex (0,2,4),true,(11599/31250)⟩, ⟨areaIndex (5,8,9),true,(8893/50000)⟩,
   ⟨areaIndex (5,7,9),true,(10399/100000)⟩, ⟨areaIndex (1,4,8),true,(42229/250000)⟩, ⟨areaIndex (2,4,8),true,(65103/500000)⟩,
   ⟨areaIndex (0,4,8),true,(121729/1000000)⟩, ⟨areaIndex (1,4,7),true,(92303/500000)⟩, ⟨areaIndex (5,7,8),true,(148437/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11573/62500)⟩, ⟨areaIndex (0,3,5),true,(116067/1000000)⟩, ⟨areaIndex (0,2,5),true,(52689/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[15, 7, 193],⟨areaIndex (1,2,4),true,(190289/500000)⟩⟩, .regular ⟨.polynomial 13,[203, 5, 186],⟨areaIndex (1,3,4),true,(88729/250000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 7, 187],⟨areaIndex (2,3,4),true,(88813/250000)⟩⟩, .regular ⟨.polynomial 17,[195, 192, 6],⟨areaIndex (2,5,9),true,(28999/100000)⟩⟩,
   .regular ⟨.polynomial 18,[187, 186, 12],⟨areaIndex (3,5,7),true,(334437/1000000)⟩⟩, .regular ⟨.polynomial 19,[188, 186, 7],⟨areaIndex (3,5,9),true,(18193/50000)⟩⟩,
   .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [22, 39] ⟨areaIndex (0,3,4),true,(60197/500000)⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (1,2,5),true,(347849/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(161187/250000)⟩⟩, .regular ⟨.polynomial 22,[26],⟨areaIndex (2,3,4),false,(12399/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[188, 209, 219, 45, 16, 14, 190],⟨areaIndex (4,7,8),true,(1657/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[188, 25, 31, 232, 225, 28, 198],⟨areaIndex (4,5,7),true,(99431/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(99431/500000)⟩, ⟨areaIndex (4,7,8),true,(1657/15625)⟩, ⟨areaIndex (2,3,4),false,(12399/20000)⟩,
   ⟨areaIndex (2,4,5),false,(161187/250000)⟩, ⟨areaIndex (1,2,5),true,(347849/1000000)⟩, ⟨areaIndex (0,3,4),true,(60197/500000)⟩,
   ⟨areaIndex (3,5,9),true,(18193/50000)⟩, ⟨areaIndex (3,5,7),true,(334437/1000000)⟩, ⟨areaIndex (2,5,9),true,(28999/100000)⟩,
   ⟨areaIndex (2,3,4),true,(88813/250000)⟩, ⟨areaIndex (1,3,4),true,(88729/250000)⟩, ⟨areaIndex (1,2,4),true,(190289/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[189, 24, 227, 40, 226, 29, 199],⟨areaIndex (4,5,8),true,(122973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[188, 27, 216, 28, 238, 24, 23],⟨areaIndex (0,5,7),true,(98081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[160, 9, 206, 28, 242, 35, 239],⟨areaIndex (0,1,7),true,(123413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[161, 198, 42, 27, 243, 36, 240],⟨areaIndex (0,1,8),true,(6537/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 208, 209, 193, 9, 26],⟨areaIndex (0,3,7),false,(599601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 209, 210, 16, 9],⟨areaIndex (1,2,7),true,(10507/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 210, 211, 15, 40],⟨areaIndex (2,3,7),true,(76159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 211, 212, 165, 206],⟨areaIndex (3,5,7),false,(63193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 212, 213, 215, 204, 14],⟨areaIndex (3,7,9),true,(79449/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[34, 201, 202, 206, 44, 22, 240],⟨areaIndex (0,2,8),true,(69649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[35, 202, 203, 207, 44, 39, 18],⟨areaIndex (2,5,8),true,(35747/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[36, 203, 204, 208, 4, 216, 212],⟨areaIndex (2,7,8),true,(1578/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1578/15625)⟩, ⟨areaIndex (2,5,8),true,(35747/100000)⟩, ⟨areaIndex (0,2,8),true,(69649/200000)⟩,
   ⟨areaIndex (3,7,9),true,(79449/500000)⟩, ⟨areaIndex (3,5,7),false,(63193/100000)⟩, ⟨areaIndex (2,3,7),true,(76159/500000)⟩,
   ⟨areaIndex (1,2,7),true,(10507/100000)⟩, ⟨areaIndex (0,3,7),false,(599601/1000000)⟩, ⟨areaIndex (0,1,8),true,(6537/31250)⟩,
   ⟨areaIndex (0,1,7),true,(123413/1000000)⟩, ⟨areaIndex (0,5,7),true,(98081/1000000)⟩, ⟨areaIndex (4,5,8),true,(122973/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 206, 207, 219, 20, 213],⟨areaIndex (2,8,9),true,(12199/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[193, 27, 206, 208, 45, 11, 234],⟨areaIndex (0,7,8),true,(145049/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 208],⟨areaIndex (0,2,3),true,(350421/500000)⟩⟩, .regular ⟨.polynomial 24,[3, 209],⟨areaIndex (2,3,5),true,(350421/500000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 243, 230],⟨areaIndex (0,1,3),true,(24699/62500)⟩⟩, .regular ⟨.polynomial 26,[244, 3, 211],⟨areaIndex (0,3,7),true,(331049/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 233, 11],⟨areaIndex (1,2,3),true,(87597/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 38, 224],⟨areaIndex (1,2,4),true,(95669/250000)⟩⟩,
   .regular ⟨.polynomial 29,[225, 224, 20],⟨areaIndex (2,4,5),true,(192431/500000)⟩⟩, .regular ⟨.polynomial 30,[218, 215, 22],⟨areaIndex (3,4,7),true,(18253/62500)⟩⟩,
   .regular ⟨.polynomial 42,[2, 226, 26, 227, 25],⟨areaIndex (1,2,7),true,(26343/250000)⟩⟩, .regular ⟨.polynomial 0,[32, 227, 7, 228, 26],⟨areaIndex (2,3,7),true,(152333/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152333/1000000)⟩, ⟨areaIndex (1,2,7),true,(26343/250000)⟩, ⟨areaIndex (3,4,7),true,(18253/62500)⟩,
   ⟨areaIndex (2,4,5),true,(192431/500000)⟩, ⟨areaIndex (1,2,4),true,(95669/250000)⟩, ⟨areaIndex (1,2,3),true,(87597/250000)⟩,
   ⟨areaIndex (0,3,7),true,(331049/1000000)⟩, ⟨areaIndex (0,1,3),true,(24699/62500)⟩, ⟨areaIndex (2,3,5),true,(350421/500000)⟩,
   ⟨areaIndex (0,2,3),true,(350421/500000)⟩, ⟨areaIndex (0,7,8),true,(145049/1000000)⟩, ⟨areaIndex (2,8,9),true,(12199/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[212, 26, 29, 231, 9],⟨areaIndex (3,4,9),false,(679941/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 219, 252, 1, 20],⟨areaIndex (2,3,8),true,(13233/100000)⟩⟩,
   .regular ⟨.polynomial 32,[263, 10, 48, 30, 212],⟨areaIndex (0,2,5),true,(53313/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 226, 253, 11, 30],⟨areaIndex (0,3,5),true,(116471/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 26, 227, 261, 7, 10, 186],⟨areaIndex (0,4,7),true,(23553/125000)⟩⟩, .regular ⟨.polynomial 4,[233, 243, 17, 245, 18, 244, 216],⟨areaIndex (5,7,8),true,(5953/40000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 234, 8, 34, 245, 9, 188],⟨areaIndex (1,4,7),true,(93929/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 30, 3, 48, 4, 228, 189],⟨areaIndex (0,4,8),true,(61337/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 224, 239, 0, 263, 229, 220],⟨areaIndex (2,4,8),true,(13033/100000)⟩⟩, .regular ⟨.polynomial 38,[14, 32, 249, 0, 37, 230, 191],⟨areaIndex (1,4,8),true,(85261/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 255, 6, 235, 7, 25, 223],⟨areaIndex (5,7,9),true,(20873/200000)⟩⟩, .regular ⟨.polynomial 9,[234, 22, 14, 228, 19, 227, 37],⟨areaIndex (5,8,9),true,(11323/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(11323/62500)⟩, ⟨areaIndex (5,7,9),true,(20873/200000)⟩, ⟨areaIndex (1,4,8),true,(85261/500000)⟩,
   ⟨areaIndex (2,4,8),true,(13033/100000)⟩, ⟨areaIndex (0,4,8),true,(61337/500000)⟩, ⟨areaIndex (1,4,7),true,(93929/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5953/40000)⟩, ⟨areaIndex (0,4,7),true,(23553/125000)⟩, ⟨areaIndex (0,3,5),true,(116471/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(53313/500000)⟩, ⟨areaIndex (2,3,8),true,(13233/100000)⟩, ⟨areaIndex (3,4,9),false,(679941/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[269, 7, 241],⟨areaIndex (0,2,4),true,(46803/125000)⟩⟩, .regular ⟨.polynomial 12,[14, 252, 13],⟨areaIndex (1,2,3),true,(70141/200000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 7, 243],⟨areaIndex (1,2,4),true,(38623/100000)⟩⟩, .regular ⟨.polynomial 13,[253, 5, 236],⟨areaIndex (1,3,4),true,(178261/500000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 7, 237],⟨areaIndex (2,3,4),true,(17783/50000)⟩⟩, .regular ⟨.polynomial 17,[245, 242, 6],⟨areaIndex (2,5,9),true,(58073/200000)⟩⟩,
   .regular ⟨.polynomial 18,[237, 236, 12],⟨areaIndex (3,5,7),true,(13393/40000)⟩⟩, .regular ⟨.polynomial 19,[238, 236, 7],⟨areaIndex (3,5,9),true,(5737/15625)⟩⟩,
   .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [22, 39] ⟨areaIndex (0,3,4),true,(15109/125000)⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (1,2,5),true,(70141/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(32217/50000)⟩⟩, .regular ⟨.polynomial 22,[26],⟨areaIndex (2,3,4),false,(307569/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(307569/500000)⟩, ⟨areaIndex (2,4,5),false,(32217/50000)⟩, ⟨areaIndex (1,2,5),true,(70141/200000)⟩,
   ⟨areaIndex (0,3,4),true,(15109/125000)⟩, ⟨areaIndex (3,5,9),true,(5737/15625)⟩, ⟨areaIndex (3,5,7),true,(13393/40000)⟩,
   ⟨areaIndex (2,5,9),true,(58073/200000)⟩, ⟨areaIndex (2,3,4),true,(17783/50000)⟩, ⟨areaIndex (1,3,4),true,(178261/500000)⟩,
   ⟨areaIndex (1,2,4),true,(38623/100000)⟩, ⟨areaIndex (1,2,3),true,(70141/200000)⟩, ⟨areaIndex (0,2,4),true,(46803/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[238, 259, 269, 45, 16, 14, 240],⟨areaIndex (4,7,8),true,(53183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[238, 25, 31, 282, 275, 28, 248],⟨areaIndex (4,5,7),true,(201483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[239, 24, 277, 40, 276, 29, 249],⟨areaIndex (4,5,8),true,(4939/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[238, 27, 266, 28, 288, 24, 23],⟨areaIndex (0,5,7),true,(98389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[210, 9, 256, 28, 292, 35, 289],⟨areaIndex (0,1,7),true,(7749/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[211, 248, 42, 27, 293, 36, 290],⟨areaIndex (0,1,8),true,(212097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 258, 259, 243, 9, 26],⟨areaIndex (0,3,7),false,(599289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 259, 260, 16, 9],⟨areaIndex (1,2,7),true,(26591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 260, 261, 15, 40],⟨areaIndex (2,3,7),true,(19061/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 261, 262, 215, 256],⟨areaIndex (3,5,7),false,(157939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 262, 263, 265, 254, 14],⟨areaIndex (3,7,9),true,(159417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[34, 251, 252, 256, 44, 22, 290],⟨areaIndex (0,2,8),true,(349749/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(349749/1000000)⟩, ⟨areaIndex (3,7,9),true,(159417/1000000)⟩, ⟨areaIndex (3,5,7),false,(157939/250000)⟩,
   ⟨areaIndex (2,3,7),true,(19061/125000)⟩, ⟨areaIndex (1,2,7),true,(26591/250000)⟩, ⟨areaIndex (0,3,7),false,(599289/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(212097/1000000)⟩, ⟨areaIndex (0,1,7),true,(7749/62500)⟩, ⟨areaIndex (0,5,7),true,(98389/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(4939/40000)⟩, ⟨areaIndex (4,5,7),true,(201483/1000000)⟩, ⟨areaIndex (4,7,8),true,(53183/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[35, 252, 253, 257, 44, 39, 18],⟨areaIndex (2,5,8),true,(359433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[36, 253, 254, 258, 4, 266, 262],⟨areaIndex (2,7,8),true,(6321/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[37, 254, 255, 259, 19, 12, 27],⟨areaIndex (5,7,8),true,(149169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 257, 258, 270, 21, 264],⟨areaIndex (2,8,9),true,(122053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[244, 28, 257, 259, 46, 12, 285],⟨areaIndex (0,7,8),true,(146617/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 259],⟨areaIndex (0,2,3),true,(350493/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 260],⟨areaIndex (2,3,5),true,(350493/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 294, 281],⟨areaIndex (0,1,3),true,(398097/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[295, 3, 262],⟨areaIndex (0,3,7),true,(332617/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 284, 12],⟨areaIndex (1,2,3),true,(87963/250000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 39, 275],⟨areaIndex (1,2,4),true,(193611/500000)⟩⟩, .regular ⟨.polynomial 29,[276, 275, 21],⟨areaIndex (2,4,5),true,(387483/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(387483/1000000)⟩, ⟨areaIndex (1,2,4),true,(193611/500000)⟩, ⟨areaIndex (1,2,3),true,(87963/250000)⟩,
   ⟨areaIndex (0,3,7),true,(332617/1000000)⟩, ⟨areaIndex (0,1,3),true,(398097/1000000)⟩, ⟨areaIndex (2,3,5),true,(350493/500000)⟩,
   ⟨areaIndex (0,2,3),true,(350493/500000)⟩, ⟨areaIndex (0,7,8),true,(146617/1000000)⟩, ⟨areaIndex (2,8,9),true,(122053/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(149169/1000000)⟩, ⟨areaIndex (2,7,8),true,(6321/62500)⟩, ⟨areaIndex (2,5,8),true,(359433/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[269, 266, 23],⟨areaIndex (3,4,7),true,(146183/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 277, 27, 278, 26],⟨areaIndex (1,2,7),true,(106507/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[33, 278, 7, 279, 27],⟨areaIndex (2,3,7),true,(152509/1000000)⟩⟩, .regular ⟨.polynomial 44,[263, 27, 30, 282, 9],⟨areaIndex (3,4,9),false,(337169/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 270, 303, 1, 21],⟨areaIndex (2,3,8),true,(4139/31250)⟩⟩, .regular ⟨.polynomial 32,[314, 10, 49, 31, 263],⟨areaIndex (0,2,5),true,(53559/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 277, 304, 11, 31],⟨areaIndex (0,3,5),true,(29159/250000)⟩⟩, .regular ⟨.polynomial 34,[38, 27, 278, 312, 7, 10, 237],⟨areaIndex (0,4,7),true,(38043/200000)⟩⟩,
   .regular ⟨.polynomial 4,[284, 294, 18, 296, 19, 295, 267],⟨areaIndex (5,7,8),true,(29843/200000)⟩⟩, .regular ⟨.polynomial 36,[41, 285, 8, 35, 296, 9, 239],⟨areaIndex (1,4,7),true,(94667/500000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 31, 3, 49, 4, 279, 240],⟨areaIndex (0,4,8),true,(30793/250000)⟩⟩, .regular ⟨.polynomial 8,[17, 275, 290, 0, 314, 280, 271],⟨areaIndex (2,4,8),true,(65203/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(65203/500000)⟩, ⟨areaIndex (0,4,8),true,(30793/250000)⟩, ⟨areaIndex (1,4,7),true,(94667/500000)⟩,
   ⟨areaIndex (5,7,8),true,(29843/200000)⟩, ⟨areaIndex (0,4,7),true,(38043/200000)⟩, ⟨areaIndex (0,3,5),true,(29159/250000)⟩,
   ⟨areaIndex (0,2,5),true,(53559/500000)⟩, ⟨areaIndex (2,3,8),true,(4139/31250)⟩, ⟨areaIndex (3,4,9),false,(337169/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152509/1000000)⟩, ⟨areaIndex (1,2,7),true,(106507/1000000)⟩, ⟨areaIndex (3,4,7),true,(146183/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[14, 33, 300, 0, 38, 281, 242],⟨areaIndex (1,4,8),true,(171259/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 306, 6, 286, 7, 26, 274],⟨areaIndex (5,7,9),true,(26137/250000)⟩⟩,
   .regular ⟨.polynomial 9,[285, 22, 14, 279, 19, 278, 38],⟨areaIndex (5,8,9),true,(183013/1000000)⟩⟩, .regular ⟨.polynomial 11,[320, 7, 292],⟨areaIndex (0,2,4),true,(75243/200000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 303, 13],⟨areaIndex (1,2,3),true,(22001/62500)⟩⟩, .regular ⟨.polynomial 40,[15, 7, 294],⟨areaIndex (1,2,4),true,(388841/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[304, 5, 287],⟨areaIndex (1,3,4),true,(357259/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 7, 288],⟨areaIndex (2,3,4),true,(177927/500000)⟩⟩,
   .regular ⟨.polynomial 17,[296, 293, 6],⟨areaIndex (2,5,9),true,(72637/250000)⟩⟩, .regular ⟨.polynomial 18,[288, 287, 12],⟨areaIndex (3,5,7),true,(67043/200000)⟩⟩,
   .regular ⟨.polynomial 19,[289, 287, 7],⟨areaIndex (3,5,9),true,(369013/1000000)⟩⟩, .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [22, 40] ⟨areaIndex (0,3,4),true,(121093/1000000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(121093/1000000)⟩, ⟨areaIndex (3,5,9),true,(369013/1000000)⟩, ⟨areaIndex (3,5,7),true,(67043/200000)⟩,
   ⟨areaIndex (2,5,9),true,(72637/250000)⟩, ⟨areaIndex (2,3,4),true,(177927/500000)⟩, ⟨areaIndex (1,3,4),true,(357259/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(388841/1000000)⟩, ⟨areaIndex (1,2,3),true,(22001/62500)⟩, ⟨areaIndex (0,2,4),true,(75243/200000)⟩,
   ⟨areaIndex (5,8,9),true,(183013/1000000)⟩, ⟨areaIndex (5,7,9),true,(26137/250000)⟩, ⟨areaIndex (1,4,8),true,(171259/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 20,[7],⟨areaIndex (1,2,5),true,(22001/62500)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(322073/500000)⟩⟩,
   .regular ⟨.polynomial 22,[26],⟨areaIndex (2,3,4),false,(612517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[289, 310, 320, 46, 16, 14, 291],⟨areaIndex (4,7,8),true,(2663/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[289, 25, 31, 333, 326, 28, 299],⟨areaIndex (4,5,7),true,(6343/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[290, 24, 328, 41, 327, 29, 300],⟨areaIndex (4,5,8),true,(123749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[289, 27, 317, 28, 339, 24, 23],⟨areaIndex (0,5,7),true,(98519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[261, 9, 307, 28, 343, 35, 340],⟨areaIndex (0,1,7),true,(124283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[262, 299, 43, 27, 344, 36, 341],⟨areaIndex (0,1,8),true,(106953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 309, 310, 294, 9, 26],⟨areaIndex (0,3,7),false,(299573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 310, 311, 16, 9],⟨areaIndex (1,2,7),true,(53481/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 311, 312, 15, 40],⟨areaIndex (2,3,7),true,(152583/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152583/1000000)⟩, ⟨areaIndex (1,2,7),true,(53481/500000)⟩, ⟨areaIndex (0,3,7),false,(299573/500000)⟩,
   ⟨areaIndex (0,1,8),true,(106953/500000)⟩, ⟨areaIndex (0,1,7),true,(124283/1000000)⟩, ⟨areaIndex (0,5,7),true,(98519/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(123749/1000000)⟩, ⟨areaIndex (4,5,7),true,(6343/31250)⟩, ⟨areaIndex (4,7,8),true,(2663/25000)⟩,
   ⟨areaIndex (2,3,4),false,(612517/1000000)⟩, ⟨areaIndex (2,4,5),false,(322073/500000)⟩, ⟨areaIndex (1,2,5),true,(22001/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 312, 313, 266, 307],⟨areaIndex (3,5,7),false,(631673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 313, 314, 316, 305, 14],⟨areaIndex (3,7,9),true,(19963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[34, 302, 303, 307, 44, 22, 341],⟨areaIndex (0,2,8),true,(87651/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[35, 303, 304, 308, 44, 39, 18],⟨areaIndex (2,5,8),true,(360521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[36, 304, 305, 309, 4, 317, 313],⟨areaIndex (2,7,8),true,(101217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[37, 305, 306, 310, 19, 12, 27],⟨areaIndex (5,7,8),true,(74967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 308, 309, 321, 21, 315],⟨areaIndex (2,8,9),true,(30521/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[295, 28, 308, 310, 46, 12, 336],⟨areaIndex (0,7,8),true,(36881/250000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 310],⟨areaIndex (0,2,3),true,(701067/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 311],⟨areaIndex (2,3,5),true,(701067/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 345, 332],⟨areaIndex (0,1,3),true,(199953/500000)⟩⟩, .regular ⟨.polynomial 26,[346, 3, 313],⟨areaIndex (0,3,7),true,(83381/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(83381/250000)⟩, ⟨areaIndex (0,1,3),true,(199953/500000)⟩, ⟨areaIndex (2,3,5),true,(701067/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(701067/1000000)⟩, ⟨areaIndex (0,7,8),true,(36881/250000)⟩, ⟨areaIndex (2,8,9),true,(30521/250000)⟩,
   ⟨areaIndex (5,7,8),true,(74967/500000)⟩, ⟨areaIndex (2,7,8),true,(101217/1000000)⟩, ⟨areaIndex (2,5,8),true,(360521/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(87651/250000)⟩, ⟨areaIndex (3,7,9),true,(19963/125000)⟩, ⟨areaIndex (3,5,7),false,(631673/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[13, 335, 12],⟨areaIndex (1,2,3),true,(70509/200000)⟩⟩, .regular ⟨.polynomial 41,[14, 39, 326],⟨areaIndex (1,2,4),true,(24331/62500)⟩⟩,
   .regular ⟨.polynomial 29,[327, 326, 21],⟨areaIndex (2,4,5),true,(24311/62500)⟩⟩, .regular ⟨.polynomial 30,[320, 317, 23],⟨areaIndex (3,4,7),true,(7313/25000)⟩⟩,
   .regular ⟨.polynomial 45,[319, 318, 10],⟨areaIndex (3,5,7),true,(167967/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 329, 28, 330, 27],⟨areaIndex (1,2,7),true,(26757/250000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 330, 8, 331, 28],⟨areaIndex (2,3,7),true,(30519/200000)⟩⟩, .regular ⟨.polynomial 44,[315, 28, 31, 334, 10],⟨areaIndex (3,4,9),false,(671289/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 322, 355, 1, 22],⟨areaIndex (2,3,8),true,(66253/500000)⟩⟩, .regular ⟨.polynomial 32,[366, 11, 50, 32, 315],⟨areaIndex (0,2,5),true,(53669/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 329, 356, 12, 32],⟨areaIndex (0,3,5),true,(23343/200000)⟩⟩, .regular ⟨.polynomial 34,[39, 28, 330, 364, 8, 11, 289],⟨areaIndex (0,4,7),true,(23903/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(23903/125000)⟩, ⟨areaIndex (0,3,5),true,(23343/200000)⟩, ⟨areaIndex (0,2,5),true,(53669/500000)⟩,
   ⟨areaIndex (2,3,8),true,(66253/500000)⟩, ⟨areaIndex (3,4,9),false,(671289/1000000)⟩, ⟨areaIndex (2,3,7),true,(30519/200000)⟩,
   ⟨areaIndex (1,2,7),true,(26757/250000)⟩, ⟨areaIndex (3,5,7),true,(167967/500000)⟩, ⟨areaIndex (3,4,7),true,(7313/25000)⟩,
   ⟨areaIndex (2,4,5),true,(24311/62500)⟩, ⟨areaIndex (1,2,4),true,(24331/62500)⟩, ⟨areaIndex (1,2,3),true,(70509/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[41, 336, 8, 35, 347, 9, 290],⟨areaIndex (1,4,7),true,(38009/200000)⟩⟩, .regular ⟨.polynomial 37,[16, 31, 2, 49, 3, 330, 291],⟨areaIndex (0,4,8),true,(61719/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 326, 341, 0, 365, 331, 322],⟨areaIndex (2,4,8),true,(130447/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 33, 351, 0, 38, 332, 293],⟨areaIndex (1,4,8),true,(85811/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 357, 5, 337, 6, 26, 325],⟨areaIndex (5,7,9),true,(52319/500000)⟩⟩, .regular ⟨.polynomial 9,[336, 22, 14, 330, 19, 329, 38],⟨areaIndex (5,8,9),true,(4601/25000)⟩⟩,
   .regular ⟨.polynomial 11,[371, 6, 343],⟨areaIndex (0,2,4),true,(47153/125000)⟩⟩, .regular ⟨.polynomial 12,[13, 354, 12],⟨areaIndex (1,2,3),true,(352623/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 7, 345],⟨areaIndex (1,2,4),true,(390073/1000000)⟩⟩, .regular ⟨.polynomial 13,[355, 5, 338],⟨areaIndex (1,3,4),true,(178811/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 7, 339],⟨areaIndex (2,3,4),true,(355953/1000000)⟩⟩, .regular ⟨.polynomial 17,[347, 344, 6],⟨areaIndex (2,5,9),true,(145319/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(145319/500000)⟩, ⟨areaIndex (2,3,4),true,(355953/1000000)⟩, ⟨areaIndex (1,3,4),true,(178811/500000)⟩,
   ⟨areaIndex (1,2,4),true,(390073/1000000)⟩, ⟨areaIndex (1,2,3),true,(352623/1000000)⟩, ⟨areaIndex (0,2,4),true,(47153/125000)⟩,
   ⟨areaIndex (5,8,9),true,(4601/25000)⟩, ⟨areaIndex (5,7,9),true,(52319/500000)⟩, ⟨areaIndex (1,4,8),true,(85811/500000)⟩,
   ⟨areaIndex (2,4,8),true,(130447/1000000)⟩, ⟨areaIndex (0,4,8),true,(61719/500000)⟩, ⟨areaIndex (1,4,7),true,(38009/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 19,[339, 337, 6],⟨areaIndex (3,5,9),true,(9251/25000)⟩⟩, .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [21, 39] ⟨areaIndex (0,3,4),true,(60599/500000)⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(352623/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(644047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (2,3,4),false,(38189/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[339, 360, 370, 45, 15, 13, 341],⟨areaIndex (4,7,8),true,(53299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[339, 23, 30, 383, 376, 27, 349],⟨areaIndex (4,5,7),true,(40767/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[340, 22, 378, 40, 377, 28, 350],⟨areaIndex (4,5,8),true,(24781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[339, 25, 367, 26, 389, 22, 21],⟨areaIndex (0,5,7),true,(49289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[311, 28, 357, 26, 393, 34, 390],⟨areaIndex (0,1,7),true,(31117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[312, 349, 42, 25, 394, 35, 391],⟨areaIndex (0,1,8),true,(214991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 359, 360, 344, 9, 24],⟨areaIndex (0,3,7),false,(299537/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(299537/500000)⟩, ⟨areaIndex (0,1,8),true,(214991/1000000)⟩, ⟨areaIndex (0,1,7),true,(31117/250000)⟩,
   ⟨areaIndex (0,5,7),true,(49289/500000)⟩, ⟨areaIndex (4,5,8),true,(24781/200000)⟩, ⟨areaIndex (4,5,7),true,(40767/200000)⟩,
   ⟨areaIndex (4,7,8),true,(53299/500000)⟩, ⟨areaIndex (2,3,4),false,(38189/62500)⟩, ⟨areaIndex (2,4,5),false,(644047/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(352623/1000000)⟩, ⟨areaIndex (0,3,4),true,(60599/500000)⟩, ⟨areaIndex (3,5,9),true,(9251/25000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 360, 361, 15, 9],⟨areaIndex (1,2,7),true,(26811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 361, 362, 14, 39],⟨areaIndex (2,3,7),true,(152633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 362, 363, 316, 357],⟨areaIndex (3,5,7),false,(631631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 363, 364, 366, 355, 14],⟨areaIndex (3,7,9),true,(79931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[32, 352, 353, 357, 43, 21, 391],⟨areaIndex (0,2,8),true,(8777/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[33, 353, 354, 358, 43, 38, 17],⟨areaIndex (2,5,8),true,(180561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[34, 354, 355, 359, 4, 367, 363],⟨areaIndex (2,7,8),true,(101261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[35, 355, 356, 360, 38, 12, 26],⟨areaIndex (5,7,8),true,(18803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 358, 359, 371, 20, 365],⟨areaIndex (2,8,9),true,(122099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[345, 27, 358, 360, 45, 12, 386],⟨areaIndex (0,7,8),true,(148039/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 360],⟨areaIndex (0,2,3),true,(701111/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 361],⟨areaIndex (2,3,5),true,(701111/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(701111/1000000)⟩, ⟨areaIndex (0,2,3),true,(701111/1000000)⟩, ⟨areaIndex (0,7,8),true,(148039/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(122099/1000000)⟩, ⟨areaIndex (5,7,8),true,(18803/125000)⟩, ⟨areaIndex (2,7,8),true,(101261/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(180561/500000)⟩, ⟨areaIndex (0,2,8),true,(8777/25000)⟩, ⟨areaIndex (3,7,9),true,(79931/500000)⟩,
   ⟨areaIndex (3,5,7),false,(631631/1000000)⟩, ⟨areaIndex (2,3,7),true,(152633/1000000)⟩, ⟨areaIndex (1,2,7),true,(26811/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[13, 395, 382],⟨areaIndex (0,1,3),true,(400991/1000000)⟩⟩, .regular ⟨.polynomial 26,[396, 3, 363],⟨areaIndex (0,3,7),true,(334039/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 385, 12],⟨areaIndex (1,2,3),true,(352877/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 38, 376],⟨areaIndex (1,2,4),true,(390289/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[377, 376, 21],⟨areaIndex (2,4,5),true,(77967/200000)⟩⟩, .regular ⟨.polynomial 30,[370, 367, 23],⟨areaIndex (3,4,7),true,(146299/500000)⟩⟩,
   .regular ⟨.polynomial 45,[369, 368, 10],⟨areaIndex (3,5,7),true,(42053/125000)⟩⟩, .regular ⟨.polynomial 42,[3, 379, 28, 380, 27],⟨areaIndex (1,2,7),true,(26819/250000)⟩⟩,
   .regular ⟨.polynomial 0,[33, 380, 8, 381, 28],⟨areaIndex (2,3,7),true,(152639/1000000)⟩⟩, .regular ⟨.polynomial 44,[365, 28, 31, 384, 10],⟨areaIndex (3,4,9),false,(334779/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 372, 405, 1, 22],⟨areaIndex (2,3,8),true,(26507/200000)⟩⟩, .regular ⟨.polynomial 32,[416, 11, 48, 32, 365],⟨areaIndex (0,2,5),true,(53721/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(53721/500000)⟩, ⟨areaIndex (2,3,8),true,(26507/200000)⟩, ⟨areaIndex (3,4,9),false,(334779/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152639/1000000)⟩, ⟨areaIndex (1,2,7),true,(26819/250000)⟩, ⟨areaIndex (3,5,7),true,(42053/125000)⟩,
   ⟨areaIndex (3,4,7),true,(146299/500000)⟩, ⟨areaIndex (2,4,5),true,(77967/200000)⟩, ⟨areaIndex (1,2,4),true,(390289/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(352877/1000000)⟩, ⟨areaIndex (0,3,7),true,(334039/1000000)⟩, ⟨areaIndex (0,1,3),true,(400991/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 33,[0, 379, 406, 12, 32],⟨areaIndex (0,3,5),true,(58377/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 28, 380, 414, 8, 11, 339],⟨areaIndex (0,4,7),true,(38359/200000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 386, 8, 35, 397, 9, 340],⟨areaIndex (1,4,7),true,(190397/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 31, 2, 48, 3, 380, 341],⟨areaIndex (0,4,8),true,(123587/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 376, 391, 0, 415, 381, 372],⟨areaIndex (2,4,8),true,(13047/100000)⟩⟩, .regular ⟨.polynomial 38,[14, 33, 401, 0, 38, 382, 343],⟨areaIndex (1,4,8),true,(34361/200000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 407, 5, 387, 6, 26, 375],⟨areaIndex (5,7,9),true,(20937/200000)⟩⟩, .regular ⟨.polynomial 9,[386, 22, 14, 380, 19, 379, 38],⟨areaIndex (5,8,9),true,(184629/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[421, 6, 393],⟨areaIndex (0,2,4),true,(75559/200000)⟩⟩, .regular ⟨.polynomial 12,[13, 404, 12],⟨areaIndex (1,2,3),true,(70583/200000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 7, 395],⟨areaIndex (1,2,4),true,(390673/1000000)⟩⟩, .regular ⟨.polynomial 13,[405, 5, 388],⟨areaIndex (1,3,4),true,(71561/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(71561/200000)⟩, ⟨areaIndex (1,2,4),true,(390673/1000000)⟩, ⟨areaIndex (1,2,3),true,(70583/200000)⟩,
   ⟨areaIndex (0,2,4),true,(75559/200000)⟩, ⟨areaIndex (5,8,9),true,(184629/1000000)⟩, ⟨areaIndex (5,7,9),true,(20937/200000)⟩,
   ⟨areaIndex (1,4,8),true,(34361/200000)⟩, ⟨areaIndex (2,4,8),true,(13047/100000)⟩, ⟨areaIndex (0,4,8),true,(123587/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(190397/1000000)⟩, ⟨areaIndex (0,4,7),true,(38359/200000)⟩, ⟨areaIndex (0,3,5),true,(58377/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[13, 7, 389],⟨areaIndex (2,3,4),true,(71201/200000)⟩⟩, .regular ⟨.polynomial 17,[397, 394, 6],⟨areaIndex (2,5,9),true,(58137/200000)⟩⟩,
   .regular ⟨.polynomial 19,[389, 387, 6],⟨areaIndex (3,5,9),true,(370629/1000000)⟩⟩, .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [21, 39] ⟨areaIndex (0,3,4),true,(121251/1000000)⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(70583/200000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(128799/200000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (2,3,4),false,(122033/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[389, 410, 420, 45, 15, 13, 391],⟨areaIndex (4,7,8),true,(1333/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[389, 23, 30, 433, 426, 27, 399],⟨areaIndex (4,5,7),true,(25541/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[390, 22, 428, 40, 427, 28, 400],⟨areaIndex (4,5,8),true,(24799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[389, 25, 417, 26, 439, 22, 21],⟨areaIndex (0,5,7),true,(98607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[361, 28, 407, 26, 443, 34, 440],⟨areaIndex (0,1,7),true,(6229/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(6229/50000)⟩, ⟨areaIndex (0,5,7),true,(98607/1000000)⟩, ⟨areaIndex (4,5,8),true,(24799/200000)⟩,
   ⟨areaIndex (4,5,7),true,(25541/125000)⟩, ⟨areaIndex (4,7,8),true,(1333/12500)⟩, ⟨areaIndex (2,3,4),false,(122033/200000)⟩,
   ⟨areaIndex (2,4,5),false,(128799/200000)⟩, ⟨areaIndex (1,2,5),true,(70583/200000)⟩, ⟨areaIndex (0,3,4),true,(121251/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(370629/1000000)⟩, ⟨areaIndex (2,5,9),true,(58137/200000)⟩, ⟨areaIndex (2,3,4),true,(71201/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[362, 399, 42, 25, 444, 35, 441],⟨areaIndex (0,1,8),true,(107813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 409, 410, 394, 9, 24],⟨areaIndex (0,3,7),false,(299519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 410, 411, 15, 9],⟨areaIndex (1,2,7),true,(53691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 411, 412, 14, 39],⟨areaIndex (2,3,7),true,(152659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 412, 413, 366, 407],⟨areaIndex (3,5,7),false,(631609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 413, 414, 416, 405, 14],⟨areaIndex (3,7,9),true,(159953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[32, 402, 403, 407, 43, 21, 441],⟨areaIndex (0,2,8),true,(43919/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 403, 404, 408, 3, 416, 412],⟨areaIndex (2,7,8),true,(50643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[34, 404, 405, 409, 37, 11, 25],⟨areaIndex (5,7,8),true,(150713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 407, 408, 420, 19, 414],⟨areaIndex (2,8,9),true,(122107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[394, 26, 407, 409, 44, 11, 435],⟨areaIndex (0,7,8),true,(148333/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 409],⟨areaIndex (0,2,3),true,(43821/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(43821/62500)⟩, ⟨areaIndex (0,7,8),true,(148333/1000000)⟩, ⟨areaIndex (2,8,9),true,(122107/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(150713/1000000)⟩, ⟨areaIndex (2,7,8),true,(50643/500000)⟩, ⟨areaIndex (0,2,8),true,(43919/125000)⟩,
   ⟨areaIndex (3,7,9),true,(159953/1000000)⟩, ⟨areaIndex (3,5,7),false,(631609/1000000)⟩, ⟨areaIndex (2,3,7),true,(152659/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(53691/500000)⟩, ⟨areaIndex (0,3,7),false,(299519/500000)⟩, ⟨areaIndex (0,1,8),true,(107813/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[4, 410],⟨areaIndex (2,3,5),true,(43821/62500)⟩⟩, .regular ⟨.polynomial 25,[12, 444, 431],⟨areaIndex (0,1,3),true,(200813/500000)⟩⟩,
   .regular ⟨.polynomial 26,[445, 3, 412],⟨areaIndex (0,3,7),true,(334333/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 434, 11],⟨areaIndex (1,2,3),true,(353041/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 37, 425],⟨areaIndex (1,2,4),true,(390779/1000000)⟩⟩, .regular ⟨.polynomial 29,[426, 425, 20],⟨areaIndex (2,4,5),true,(48791/125000)⟩⟩,
   .regular ⟨.polynomial 30,[419, 416, 22],⟨areaIndex (3,4,7),true,(1829/6250)⟩⟩, .regular ⟨.polynomial 45,[418, 417, 10],⟨areaIndex (3,5,7),true,(336713/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 428, 27, 429, 26],⟨areaIndex (1,2,7),true,(107397/1000000)⟩⟩, .regular ⟨.polynomial 0,[32, 429, 8, 430, 27],⟨areaIndex (2,3,7),true,(76331/500000)⟩⟩,
   .regular ⟨.polynomial 44,[414, 27, 30, 433, 10],⟨areaIndex (3,4,9),false,(668563/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 421, 454, 1, 21],⟨areaIndex (2,3,8),true,(132551/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(132551/1000000)⟩, ⟨areaIndex (3,4,9),false,(668563/1000000)⟩, ⟨areaIndex (2,3,7),true,(76331/500000)⟩,
   ⟨areaIndex (1,2,7),true,(107397/1000000)⟩, ⟨areaIndex (3,5,7),true,(336713/1000000)⟩, ⟨areaIndex (3,4,7),true,(1829/6250)⟩,
   ⟨areaIndex (2,4,5),true,(48791/125000)⟩, ⟨areaIndex (1,2,4),true,(390779/1000000)⟩, ⟨areaIndex (1,2,3),true,(353041/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(334333/1000000)⟩, ⟨areaIndex (0,1,3),true,(200813/500000)⟩, ⟨areaIndex (2,3,5),true,(43821/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 32,[465, 11, 47, 31, 414],⟨areaIndex (0,2,5),true,(107493/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 428, 455, 12, 31],⟨areaIndex (0,3,5),true,(58387/500000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 27, 429, 463, 8, 11, 388],⟨areaIndex (0,4,7),true,(4803/25000)⟩⟩, .regular ⟨.polynomial 36,[39, 435, 8, 34, 446, 9, 389],⟨areaIndex (1,4,7),true,(190577/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 30, 2, 47, 3, 429, 390],⟨areaIndex (0,4,8),true,(123671/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 425, 440, 0, 464, 430, 421],⟨areaIndex (2,4,8),true,(130483/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 32, 450, 0, 37, 431, 392],⟨areaIndex (1,4,8),true,(171901/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 456, 5, 436, 6, 25, 424],⟨areaIndex (5,7,9),true,(104709/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[435, 22, 14, 429, 19, 428, 37],⟨areaIndex (5,8,9),true,(184969/1000000)⟩⟩, .regular ⟨.polynomial 11,[470, 6, 442],⟨areaIndex (0,2,4),true,(9453/25000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 453, 12],⟨areaIndex (1,2,3),true,(353059/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 7, 444],⟨areaIndex (1,2,4),true,(195487/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(195487/500000)⟩, ⟨areaIndex (1,2,3),true,(353059/1000000)⟩, ⟨areaIndex (0,2,4),true,(9453/25000)⟩,
   ⟨areaIndex (5,8,9),true,(184969/1000000)⟩, ⟨areaIndex (5,7,9),true,(104709/1000000)⟩, ⟨areaIndex (1,4,8),true,(171901/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(130483/1000000)⟩, ⟨areaIndex (0,4,8),true,(123671/1000000)⟩, ⟨areaIndex (1,4,7),true,(190577/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4803/25000)⟩, ⟨areaIndex (0,3,5),true,(58387/500000)⟩, ⟨areaIndex (0,2,5),true,(107493/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 13,[454, 5, 437],⟨areaIndex (1,3,4),true,(357901/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 7, 438],⟨areaIndex (2,3,4),true,(178017/500000)⟩⟩,
   .regular ⟨.polynomial 17,[446, 443, 6],⟨areaIndex (2,5,9),true,(290709/1000000)⟩⟩, .regular ⟨.polynomial 19,[438, 436, 6],⟨areaIndex (3,5,9),true,(370969/1000000)⟩⟩,
   .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [21, 38] ⟨areaIndex (0,3,4),true,(60639/500000)⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(353059/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(321983/500000)⟩⟩, .regular ⟨.polynomial 22,[25],⟨areaIndex (2,3,4),false,(76209/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[438, 459, 469, 44, 15, 13, 440],⟨areaIndex (4,7,8),true,(53331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[438, 23, 30, 482, 475, 27, 448],⟨areaIndex (4,5,7),true,(204611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[439, 22, 477, 39, 476, 28, 449],⟨areaIndex (4,5,8),true,(62023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[438, 25, 466, 26, 488, 22, 21],⟨areaIndex (0,5,7),true,(98621/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(98621/1000000)⟩, ⟨areaIndex (4,5,8),true,(62023/500000)⟩, ⟨areaIndex (4,5,7),true,(204611/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(53331/500000)⟩, ⟨areaIndex (2,3,4),false,(76209/125000)⟩, ⟨areaIndex (2,4,5),false,(321983/500000)⟩,
   ⟨areaIndex (1,2,5),true,(353059/1000000)⟩, ⟨areaIndex (0,3,4),true,(60639/500000)⟩, ⟨areaIndex (3,5,9),true,(370969/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(290709/1000000)⟩, ⟨areaIndex (2,3,4),true,(178017/500000)⟩, ⟨areaIndex (1,3,4),true,(357901/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[410, 28, 456, 26, 492, 34, 489],⟨areaIndex (0,1,7),true,(24929/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[6, 3, 457, 458, 442, 8, 23],⟨areaIndex (0,3,7),false,(299509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 4, 458, 459, 14, 8],⟨areaIndex (1,2,7),true,(107451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 5, 459, 460, 13, 38],⟨areaIndex (2,3,7),true,(152673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 6, 460, 461, 414, 455],⟨areaIndex (3,5,7),false,(157899/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 7, 461, 462, 464, 453, 13],⟨areaIndex (3,7,9),true,(32001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[31, 450, 451, 455, 2, 463, 459],⟨areaIndex (2,7,8),true,(1013/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[32, 451, 452, 456, 35, 9, 23],⟨areaIndex (5,7,8),true,(75439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 454, 455, 467, 17, 461],⟨areaIndex (2,8,9),true,(122111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[441, 24, 454, 456, 42, 9, 482],⟨areaIndex (0,7,8),true,(74251/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 456],⟨areaIndex (0,2,3),true,(14023/20000)⟩⟩, .regular ⟨.polynomial 24,[4, 457],⟨areaIndex (2,3,5),true,(14023/20000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(14023/20000)⟩, ⟨areaIndex (0,2,3),true,(14023/20000)⟩, ⟨areaIndex (0,7,8),true,(74251/500000)⟩,
   ⟨areaIndex (2,8,9),true,(122111/1000000)⟩, ⟨areaIndex (5,7,8),true,(75439/500000)⟩, ⟨areaIndex (2,7,8),true,(1013/10000)⟩,
   ⟨areaIndex (3,7,9),true,(32001/200000)⟩, ⟨areaIndex (3,5,7),false,(157899/250000)⟩, ⟨areaIndex (2,3,7),true,(152673/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(107451/1000000)⟩, ⟨areaIndex (0,3,7),false,(299509/500000)⟩, ⟨areaIndex (0,1,7),true,(24929/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[11, 485, 475],⟨areaIndex (0,1,9),true,(62129/200000)⟩⟩, .regular ⟨.polynomial 26,[492, 3, 459],⟨areaIndex (0,3,7),true,(167251/500000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 34, 471],⟨areaIndex (1,2,4),true,(97757/250000)⟩⟩, .regular ⟨.polynomial 47,[482, 478, 9],⟨areaIndex (1,3,9),true,(69201/200000)⟩⟩,
   .regular ⟨.polynomial 29,[473, 472, 18],⟨areaIndex (2,4,5),true,(390611/1000000)⟩⟩, .regular ⟨.polynomial 30,[466, 463, 20],⟨areaIndex (3,4,7),true,(146331/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 474, 24, 475, 23],⟨areaIndex (1,2,7),true,(107459/1000000)⟩⟩, .regular ⟨.polynomial 0,[29, 475, 7, 476, 24],⟨areaIndex (2,3,7),true,(6107/40000)⟩⟩,
   .regular ⟨.polynomial 44,[460, 24, 27, 479, 9],⟨areaIndex (3,4,9),false,(667993/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 467, 500, 1, 19],⟨areaIndex (2,3,8),true,(132559/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[511, 10, 44, 28, 460],⟨areaIndex (0,2,5),true,(53759/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 474, 501, 11, 28],⟨areaIndex (0,3,5),true,(23357/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(23357/200000)⟩, ⟨areaIndex (0,2,5),true,(53759/500000)⟩, ⟨areaIndex (2,3,8),true,(132559/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(667993/1000000)⟩, ⟨areaIndex (2,3,7),true,(6107/40000)⟩, ⟨areaIndex (1,2,7),true,(107459/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(146331/500000)⟩, ⟨areaIndex (2,4,5),true,(390611/1000000)⟩, ⟨areaIndex (1,3,9),true,(69201/200000)⟩,
   ⟨areaIndex (1,2,4),true,(97757/250000)⟩, ⟨areaIndex (0,3,7),true,(167251/500000)⟩, ⟨areaIndex (0,1,9),true,(62129/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 36,[35, 480, 6, 30, 491, 7, 434],⟨areaIndex (1,4,7),true,(19067/100000)⟩⟩, .regular ⟨.polynomial 37,[14, 26, 1, 43, 2, 474, 435],⟨areaIndex (0,4,8),true,(61859/500000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 470, 485, 0, 509, 475, 466],⟨areaIndex (2,4,8),true,(13049/100000)⟩⟩, .regular ⟨.polynomial 39,[15, 500, 3, 480, 4, 21, 468],⟨areaIndex (5,7,9),true,(104723/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 472, 35, 19, 42, 473, 32],⟨areaIndex (0,8,9),true,(188923/1000000)⟩⟩, .regular ⟨.polynomial 49,[508, 0, 474],⟨areaIndex (0,3,9),true,(374923/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 497, 10],⟨areaIndex (1,2,3),true,(176567/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 6, 488],⟨areaIndex (1,2,4),true,(391129/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 496, 25],⟨areaIndex (1,2,8),true,(301759/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 6, 482],⟨areaIndex (2,3,4),true,(356049/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[490, 487, 6],⟨areaIndex (2,5,9),true,(290723/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(176567/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(176567/500000)⟩, ⟨areaIndex (2,5,9),true,(290723/1000000)⟩, ⟨areaIndex (2,3,4),true,(356049/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(301759/1000000)⟩, ⟨areaIndex (1,2,4),true,(391129/1000000)⟩, ⟨areaIndex (1,2,3),true,(176567/500000)⟩,
   ⟨areaIndex (0,3,9),true,(374923/1000000)⟩, ⟨areaIndex (0,8,9),true,(188923/1000000)⟩, ⟨areaIndex (5,7,9),true,(104723/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(13049/100000)⟩, ⟨areaIndex (0,4,8),true,(61859/500000)⟩, ⟨areaIndex (1,4,7),true,(19067/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(643951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[478, 17, 23, 522, 515, 20, 488],⟨areaIndex (4,5,7),true,(102387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[1, 0, 494, 495, 6, 2],⟨areaIndex (1,2,7),true,(107487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[18, 483, 484, 488, 27, 22, 4],⟨areaIndex (2,5,8),true,(36177/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(36177/100000)⟩, ⟨areaIndex (1,2,7),true,(107487/1000000)⟩, ⟨areaIndex (4,5,7),true,(102387/500000)⟩,
   ⟨areaIndex (2,4,5),false,(643951/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(62129/200000)⟩, ⟨areaIndex (0,2,3),true,(14023/20000)⟩,
   ⟨areaIndex (0,3,7),true,(167251/500000)⟩, ⟨areaIndex (0,3,9),true,(374923/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(176567/500000)⟩, ⟨areaIndex (1,2,4),true,(391129/1000000)⟩, ⟨areaIndex (1,2,7),true,(107487/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(301759/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(69201/200000)⟩, ⟨areaIndex (2,3,4),true,(356049/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(13049/100000)⟩, ⟨areaIndex (2,5,8),true,(36177/100000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmmStage0
