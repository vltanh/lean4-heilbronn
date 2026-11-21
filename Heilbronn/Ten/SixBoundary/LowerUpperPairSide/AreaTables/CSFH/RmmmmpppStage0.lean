module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(107659/125000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(42787/50000)), ((119863/1000000),(73427/125000)), ((21133/200000),(17303/25000)), ((12157/40000),(385741/500000)), ((71/100),(1)), ((119863/1000000),(600651/1000000))]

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
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(230905851813/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(175828636357/200000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,4),false,(151046353/200000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(140197921/1250000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (230905851813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (175828636357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (151046353/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (140197921/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 8 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 0 1 2 3

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 7 0 2 3 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,1,3,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 1 3 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 0 2 3 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 8 2 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 8 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,1,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,4,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 52, 26],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 47, 26],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 53, 48],⟨areaIndex (2,3,8),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 29, 24],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 41, 54, 50, 9],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 4,[59, 25, 0, 31, 2],⟨areaIndex (0,2,7),true,(106767/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[33, 28, 32, 29, 8],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 6,[65, 31, 52, 43, 15],⟨areaIndex (1,3,9),true,(116531/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 26, 45, 33, 6],⟨areaIndex (3,8,9),true,(12507/125000)⟩⟩, .regular ⟨.polynomial 8,[2, 55, 21, 63, 29, 57, 8],⟨areaIndex (2,5,8),true,(3677/31250)⟩⟩,
   .regular ⟨.polynomial 9,[38, 48, 32, 55, 36, 52, 16],⟨areaIndex (3,4,7),true,(56081/500000)⟩⟩, .regular ⟨.polynomial 10,[65, 40, 39, 66, 60, 45, 18],⟨areaIndex (1,3,8),true,(114793/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(114793/1000000)⟩, ⟨areaIndex (3,4,7),true,(56081/500000)⟩, ⟨areaIndex (2,5,8),true,(3677/31250)⟩,
   ⟨areaIndex (3,8,9),true,(12507/125000)⟩, ⟨areaIndex (1,3,9),true,(116531/1000000)⟩, ⟨areaIndex (2,5,7),true,(104527/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106767/1000000)⟩, ⟨areaIndex (0,2,8),true,(114959/1000000)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(352323/500000)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[71, 28, 48, 55, 66, 41, 22],⟨areaIndex (2,4,8),true,(120243/1000000)⟩⟩, .regular ⟨.polynomial 12,[67, 25, 38, 54, 59, 6, 9],⟨areaIndex (0,2,8),true,(129209/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[69, 60, 2],⟨areaIndex (0,1,3),true,(300793/1000000)⟩⟩, .regular ⟨.polynomial 14,[23, 9, 41],⟨areaIndex (0,3,7),false,(690879/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 59, 3],⟨areaIndex (0,2,4),true,(85613/250000)⟩⟩, .regular ⟨.polynomial 16,[63, 54, 8],⟨areaIndex (0,3,9),true,(35757/125000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 40, 7],⟨areaIndex (2,3,4),true,(149081/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 9, 32],⟨areaIndex (2,4,5),true,(330907/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[56],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 20,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(350919/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(350919/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(330907/1000000)⟩, ⟨areaIndex (2,3,4),true,(149081/500000)⟩,
   ⟨areaIndex (0,3,9),true,(35757/125000)⟩, ⟨areaIndex (0,2,4),true,(85613/250000)⟩, ⟨areaIndex (0,3,7),false,(690879/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(300793/1000000)⟩, ⟨areaIndex (0,2,8),true,(129209/1000000)⟩, ⟨areaIndex (2,4,8),true,(120243/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(669093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[34, 54, 68, 80, 79, 61, 6],⟨areaIndex (2,3,8),true,(332463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[35, 55, 69, 81, 20, 61, 48],⟨areaIndex (2,7,8),true,(18939/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[36, 56, 70, 82, 74, 58, 16],⟨areaIndex (3,7,8),true,(118263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[37, 57, 71, 83, 10, 20, 43],⟨areaIndex (3,8,9),true,(11967/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[37, 3, 75, 15, 77, 56],⟨areaIndex (3,5,8),true,(107181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[36, 49, 68, 24, 79, 11, 45],⟨areaIndex (3,4,7),true,(6153/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 3, 70, 77, 75, 48, 45],⟨areaIndex (4,5,8),true,(118037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[37, 3, 69, 78, 38, 32],⟨areaIndex (2,8,9),false,(146143/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[37, 59, 64, 68, 62, 20, 49],⟨areaIndex (4,7,8),true,(1933/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 3, 56, 60, 93, 19, 91],⟨areaIndex (0,1,7),true,(73867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 4, 57, 61, 89, 18],⟨areaIndex (0,2,7),true,(7203/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7203/50000)⟩, ⟨areaIndex (0,1,7),true,(73867/500000)⟩, ⟨areaIndex (4,7,8),true,(1933/20000)⟩,
   ⟨areaIndex (2,8,9),false,(146143/250000)⟩, ⟨areaIndex (4,5,8),true,(118037/1000000)⟩, ⟨areaIndex (3,4,7),true,(6153/50000)⟩,
   ⟨areaIndex (3,5,8),true,(107181/1000000)⟩, ⟨areaIndex (3,8,9),true,(11967/100000)⟩, ⟨areaIndex (3,7,8),true,(118263/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(18939/200000)⟩, ⟨areaIndex (2,3,8),true,(332463/1000000)⟩, ⟨areaIndex (2,3,4),false,(669093/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[11, 5, 58, 62, 44, 85],⟨areaIndex (0,3,7),false,(156867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 6, 59, 63, 16, 69, 67],⟨areaIndex (1,5,7),true,(324459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 7, 60, 64, 65, 18],⟨areaIndex (2,5,7),true,(17807/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 8, 61, 65, 17, 56],⟨areaIndex (3,5,7),false,(641939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 9, 62, 66, 16, 17],⟨areaIndex (4,5,7),false,(137317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 52, 60, 14, 22, 57, 56],⟨areaIndex (3,4,7),true,(125639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 54, 14, 12, 96, 95, 6],⟨areaIndex (0,2,8),true,(94297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 55, 15, 13, 70, 4],⟨areaIndex (2,5,8),true,(124327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 56, 10, 12, 101, 100, 9],⟨areaIndex (0,1,8),true,(27251/200000)⟩⟩, .regular ⟨.polynomial 22,[84, 18],⟨areaIndex (0,2,3),true,(138909/200000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 58],⟨areaIndex (2,3,5),true,(138909/200000)⟩⟩, .regular ⟨.polynomial 24,[2, 90, 76],⟨areaIndex (0,1,4),true,(64451/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(64451/200000)⟩, ⟨areaIndex (2,3,5),true,(138909/200000)⟩, ⟨areaIndex (0,2,3),true,(138909/200000)⟩,
   ⟨areaIndex (0,1,8),true,(27251/200000)⟩, ⟨areaIndex (2,5,8),true,(124327/1000000)⟩, ⟨areaIndex (0,2,8),true,(94297/500000)⟩,
   ⟨areaIndex (3,4,7),true,(125639/1000000)⟩, ⟨areaIndex (4,5,7),false,(137317/250000)⟩, ⟨areaIndex (3,5,7),false,(641939/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(17807/125000)⟩, ⟨areaIndex (1,5,7),true,(324459/1000000)⟩, ⟨areaIndex (0,3,7),false,(156867/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[5, 91, 35],⟨areaIndex (0,2,4),true,(401837/1000000)⟩⟩, .regular ⟨.polynomial 26,[95, 86, 20],⟨areaIndex (0,3,9),true,(30567/100000)⟩⟩,
   .regular ⟨.polynomial 27,[76, 72, 8],⟨areaIndex (2,3,4),true,(311639/1000000)⟩⟩, .regular ⟨.polynomial 28,[38, 7, 19],⟨areaIndex (2,4,5),true,(362607/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 18, 64],⟨areaIndex (4,5,7),true,(307687/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 75, 4, 79, 28],⟨areaIndex (0,2,7),true,(15239/100000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 76, 80, 2, 29],⟨areaIndex (2,5,7),true,(146937/1000000)⟩⟩, .regular ⟨.polynomial 31,[103, 29, 101, 8, 63],⟨areaIndex (3,5,8),true,(53619/500000)⟩⟩,
   .regular ⟨.polynomial 32,[102, 80, 6, 30, 64],⟨areaIndex (3,8,9),true,(30953/250000)⟩⟩, .regular ⟨.polynomial 33,[93, 74, 89, 6, 35],⟨areaIndex (1,3,4),true,(47369/200000)⟩⟩,
   .regular ⟨.polynomial 34,[111, 75, 102, 11, 34],⟨areaIndex (0,3,5),true,(26089/250000)⟩⟩, .regular ⟨.polynomial 35,[91, 71, 21, 3, 19],⟨areaIndex (1,5,8),true,(35501/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35501/250000)⟩, ⟨areaIndex (0,3,5),true,(26089/250000)⟩, ⟨areaIndex (1,3,4),true,(47369/200000)⟩,
   ⟨areaIndex (3,8,9),true,(30953/250000)⟩, ⟨areaIndex (3,5,8),true,(53619/500000)⟩, ⟨areaIndex (2,5,7),true,(146937/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(15239/100000)⟩, ⟨areaIndex (4,5,7),true,(307687/1000000)⟩, ⟨areaIndex (2,4,5),true,(362607/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(311639/1000000)⟩, ⟨areaIndex (0,3,9),true,(30567/100000)⟩, ⟨areaIndex (0,2,4),true,(401837/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[5, 106, 72, 14, 33, 1, 23],⟨areaIndex (2,5,8),true,(140469/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 0, 77, 40, 90, 14, 37],⟨areaIndex (1,3,8),true,(88203/500000)⟩⟩,
   .regular ⟨.polynomial 37,[98, 30, 15, 91, 41, 78, 65],⟨areaIndex (2,4,8),true,(124697/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 75, 4, 36, 116, 35, 41],⟨areaIndex (0,7,8),true,(94237/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 110, 2],⟨areaIndex (0,1,3),true,(405661/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 108, 2],⟨areaIndex (0,2,4),true,(406291/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[112, 2, 38],⟨areaIndex (0,3,7),true,(611/2000)⟩⟩, .regular ⟨.polynomial 16,[113, 104, 10],⟨areaIndex (0,3,9),true,(77453/250000)⟩⟩,
   .regular ⟨.polynomial 40,[97, 8, 36],⟨areaIndex (1,4,5),true,(353041/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 8, 37],⟨areaIndex (2,4,5),true,(383203/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (2,4,5),false,(688361/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(616797/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(616797/1000000)⟩, ⟨areaIndex (2,4,5),false,(688361/1000000)⟩, ⟨areaIndex (2,4,5),true,(383203/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(353041/1000000)⟩, ⟨areaIndex (0,3,9),true,(77453/250000)⟩, ⟨areaIndex (0,3,7),true,(611/2000)⟩,
   ⟨areaIndex (0,2,4),true,(406291/1000000)⟩, ⟨areaIndex (0,1,3),true,(405661/1000000)⟩, ⟨areaIndex (0,7,8),true,(94237/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(124697/1000000)⟩, ⟨areaIndex (1,3,8),true,(88203/500000)⟩, ⟨areaIndex (2,5,8),true,(140469/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[81, 101, 115, 27, 26, 108, 21],⟨areaIndex (2,3,8),true,(336059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[82, 102, 116, 28, 19, 108, 95],⟨areaIndex (2,7,8),true,(100313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[83, 103, 117, 29, 7, 105, 32],⟨areaIndex (3,7,8),true,(1954/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[83, 2, 121, 32, 81, 75],⟨areaIndex (2,8,9),false,(35773/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[84, 3, 122, 33, 17, 29],⟨areaIndex (3,5,8),true,(111899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[85, 4, 123, 34, 9, 101],⟨areaIndex (3,8,9),true,(126609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[41, 3, 14, 124, 122, 95, 25],⟨areaIndex (4,5,8),true,(124819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[83, 105, 110, 114, 108, 16, 95],⟨areaIndex (4,7,8),true,(97247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 38, 102, 106, 139, 15, 32],⟨areaIndex (0,1,7),true,(174709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 39, 103, 107, 35, 15],⟨areaIndex (0,2,7),true,(82991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 40, 104, 108, 90, 131],⟨areaIndex (0,3,7),false,(302577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 41, 105, 109, 62, 115, 14],⟨areaIndex (1,5,7),true,(339477/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(339477/1000000)⟩, ⟨areaIndex (0,3,7),false,(302577/500000)⟩, ⟨areaIndex (0,2,7),true,(82991/500000)⟩,
   ⟨areaIndex (0,1,7),true,(174709/1000000)⟩, ⟨areaIndex (4,7,8),true,(97247/1000000)⟩, ⟨areaIndex (4,5,8),true,(124819/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(126609/1000000)⟩, ⟨areaIndex (3,5,8),true,(111899/1000000)⟩, ⟨areaIndex (2,8,9),false,(35773/62500)⟩,
   ⟨areaIndex (3,7,8),true,(1954/15625)⟩, ⟨areaIndex (2,7,8),true,(100313/1000000)⟩, ⟨areaIndex (2,3,8),true,(336059/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 42, 106, 110, 62, 101],⟨areaIndex (3,5,7),false,(123893/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 96, 104, 11, 34, 101, 100],⟨areaIndex (3,4,7),true,(5141/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 98, 11, 9, 21, 142, 5],⟨areaIndex (0,1,8),true,(154699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 99, 12, 10, 41, 140, 5],⟨areaIndex (0,2,8),true,(196493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 100, 13, 11, 124, 67, 123],⟨areaIndex (1,2,8),true,(158473/1000000)⟩⟩, .regular ⟨.polynomial 22,[25, 15],⟨areaIndex (0,2,3),true,(3507/5000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 102],⟨areaIndex (2,3,5),true,(700163/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 134, 120],⟨areaIndex (0,1,4),true,(340699/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 135, 29],⟨areaIndex (0,2,4),true,(41419/100000)⟩⟩, .regular ⟨.polynomial 26,[139, 130, 15],⟨areaIndex (0,3,9),true,(312609/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[120, 116, 8],⟨areaIndex (2,3,4),true,(12581/40000)⟩⟩, .regular ⟨.polynomial 28,[32, 34, 16],⟨areaIndex (2,4,5),true,(77997/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(77997/200000)⟩, ⟨areaIndex (2,3,4),true,(12581/40000)⟩, ⟨areaIndex (0,3,9),true,(312609/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(41419/100000)⟩, ⟨areaIndex (0,1,4),true,(340699/1000000)⟩, ⟨areaIndex (2,3,5),true,(700163/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(3507/5000)⟩, ⟨areaIndex (1,2,8),true,(158473/1000000)⟩, ⟨areaIndex (0,2,8),true,(196493/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(154699/1000000)⟩, ⟨areaIndex (3,4,7),true,(5141/40000)⟩, ⟨areaIndex (3,5,7),false,(123893/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[17, 16, 108],⟨areaIndex (4,5,7),true,(157533/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 119, 4, 123, 25],⟨areaIndex (0,2,7),true,(168207/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 120, 124, 2, 26],⟨areaIndex (2,5,7),true,(164371/1000000)⟩⟩, .regular ⟨.polynomial 31,[40, 26, 145, 8, 107],⟨areaIndex (3,5,8),true,(22497/200000)⟩⟩,
   .regular ⟨.polynomial 32,[146, 124, 6, 27, 108],⟨areaIndex (3,8,9),true,(7979/62500)⟩⟩, .regular ⟨.polynomial 41,[157, 10, 42, 80, 104],⟨areaIndex (0,2,5),true,(19033/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 119, 146, 11, 31],⟨areaIndex (0,3,5),true,(107451/1000000)⟩⟩, .regular ⟨.polynomial 35,[135, 115, 19, 3, 18],⟨areaIndex (1,5,8),true,(152631/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 150, 116, 14, 30, 1, 21],⟨areaIndex (2,5,8),true,(150863/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 1, 122, 16, 14, 134, 34],⟨areaIndex (1,3,8),true,(11609/62500)⟩⟩,
   .regular ⟨.polynomial 37,[142, 27, 15, 135, 85, 122, 109],⟨areaIndex (2,4,8),true,(3973/31250)⟩⟩, .regular ⟨.polynomial 38,[17, 119, 4, 33, 5, 32, 85],⟨areaIndex (0,7,8),true,(96923/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(96923/1000000)⟩, ⟨areaIndex (2,4,8),true,(3973/31250)⟩, ⟨areaIndex (1,3,8),true,(11609/62500)⟩,
   ⟨areaIndex (2,5,8),true,(150863/1000000)⟩, ⟨areaIndex (1,5,8),true,(152631/1000000)⟩, ⟨areaIndex (0,3,5),true,(107451/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19033/200000)⟩, ⟨areaIndex (3,8,9),true,(7979/62500)⟩, ⟨areaIndex (3,5,8),true,(22497/200000)⟩,
   ⟨areaIndex (2,5,7),true,(164371/1000000)⟩, ⟨areaIndex (0,2,7),true,(168207/1000000)⟩, ⟨areaIndex (4,5,7),true,(157533/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[21, 154, 2],⟨areaIndex (0,1,3),true,(433443/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 152, 2],⟨areaIndex (0,2,4),true,(416629/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[156, 2, 35],⟨areaIndex (0,3,7),true,(314979/1000000)⟩⟩, .regular ⟨.polynomial 16,[157, 148, 10],⟨areaIndex (0,3,9),true,(4901/15625)⟩⟩,
   .regular ⟨.polynomial 40,[141, 8, 33],⟨areaIndex (1,4,5),true,(7409/20000)⟩⟩, .regular ⟨.polynomial 18,[6, 8, 34],⟨areaIndex (2,4,5),true,(201409/500000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (2,4,5),false,(27419/40000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(298591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[125, 145, 159, 29, 26, 152, 21],⟨areaIndex (2,3,8),true,(338291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[126, 146, 160, 30, 19, 152, 139],⟨areaIndex (2,7,8),true,(102261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[127, 147, 161, 31, 7, 149, 32],⟨areaIndex (3,7,8),true,(127611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[127, 2, 165, 31, 125, 119],⟨areaIndex (2,8,9),false,(570309/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(570309/1000000)⟩, ⟨areaIndex (3,7,8),true,(127611/1000000)⟩, ⟨areaIndex (2,7,8),true,(102261/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(338291/1000000)⟩, ⟨areaIndex (2,3,4),false,(298591/500000)⟩, ⟨areaIndex (2,4,5),false,(27419/40000)⟩,
   ⟨areaIndex (2,4,5),true,(201409/500000)⟩, ⟨areaIndex (1,4,5),true,(7409/20000)⟩, ⟨areaIndex (0,3,9),true,(4901/15625)⟩,
   ⟨areaIndex (0,3,7),true,(314979/1000000)⟩, ⟨areaIndex (0,2,4),true,(416629/1000000)⟩, ⟨areaIndex (0,1,3),true,(433443/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[128, 3, 166, 32, 17, 29],⟨areaIndex (3,5,8),true,(56961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[129, 4, 167, 33, 9, 145],⟨areaIndex (3,8,9),true,(8053/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[39, 3, 14, 168, 166, 139, 25],⟨areaIndex (4,5,8),true,(127127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[127, 149, 154, 158, 152, 16, 139],⟨areaIndex (4,7,8),true,(48787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 38, 146, 150, 183, 15, 32],⟨areaIndex (0,1,7),true,(11537/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 39, 147, 151, 35, 15],⟨areaIndex (0,2,7),true,(5441/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 40, 148, 152, 134, 175],⟨areaIndex (0,3,7),false,(595777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 41, 149, 153, 106, 159, 14],⟨areaIndex (1,5,7),true,(13767/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 42, 150, 154, 106, 145],⟨areaIndex (3,5,7),false,(610021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 140, 148, 11, 34, 145, 144],⟨areaIndex (3,4,7),true,(129123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 142, 11, 9, 21, 186, 5],⟨areaIndex (0,1,8),true,(81003/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 143, 12, 10, 41, 29, 5],⟨areaIndex (0,2,8),true,(202331/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(202331/1000000)⟩, ⟨areaIndex (0,1,8),true,(81003/500000)⟩, ⟨areaIndex (3,4,7),true,(129123/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(610021/1000000)⟩, ⟨areaIndex (1,5,7),true,(13767/40000)⟩, ⟨areaIndex (0,3,7),false,(595777/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5441/31250)⟩, ⟨areaIndex (0,1,7),true,(11537/62500)⟩, ⟨areaIndex (4,7,8),true,(48787/500000)⟩,
   ⟨areaIndex (4,5,8),true,(127127/1000000)⟩, ⟨areaIndex (3,8,9),true,(8053/62500)⟩, ⟨areaIndex (3,5,8),true,(56961/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 144, 13, 11, 168, 111, 167],⟨areaIndex (1,2,8),true,(32053/200000)⟩⟩, .regular ⟨.polynomial 22,[25, 15],⟨areaIndex (0,2,3),true,(353017/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 146],⟨areaIndex (2,3,5),true,(702111/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 178, 28],⟨areaIndex (0,2,4),true,(422467/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[182, 173, 14],⟨areaIndex (0,3,9),true,(9839/31250)⟩⟩, .regular ⟨.polynomial 27,[163, 159, 7],⟨areaIndex (2,3,4),true,(315123/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[31, 33, 15],⟨areaIndex (2,4,5),true,(202563/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 15, 151],⟨areaIndex (4,5,7),true,(317701/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 162, 4, 166, 24],⟨areaIndex (0,2,7),true,(175743/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 163, 167, 2, 25],⟨areaIndex (2,5,7),true,(172431/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 25, 188, 7, 150],⟨areaIndex (3,5,8),true,(57063/500000)⟩⟩, .regular ⟨.polynomial 32,[189, 167, 6, 26, 151],⟨areaIndex (3,8,9),true,(64649/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(64649/500000)⟩, ⟨areaIndex (3,5,8),true,(57063/500000)⟩, ⟨areaIndex (2,5,7),true,(172431/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(175743/1000000)⟩, ⟨areaIndex (4,5,7),true,(317701/1000000)⟩, ⟨areaIndex (2,4,5),true,(202563/500000)⟩,
   ⟨areaIndex (2,3,4),true,(315123/1000000)⟩, ⟨areaIndex (0,3,9),true,(9839/31250)⟩, ⟨areaIndex (0,2,4),true,(422467/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702111/1000000)⟩, ⟨areaIndex (0,2,3),true,(353017/500000)⟩, ⟨areaIndex (1,2,8),true,(32053/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[200, 9, 41, 123, 147],⟨areaIndex (0,2,5),true,(4811/50000)⟩⟩, .regular ⟨.polynomial 34,[0, 162, 189, 10, 30],⟨areaIndex (0,3,5),true,(108311/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[178, 158, 18, 3, 17],⟨areaIndex (1,5,8),true,(78393/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 193, 159, 13, 29, 1, 20],⟨areaIndex (2,5,8),true,(77859/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 188, 165, 16, 9, 194, 126],⟨areaIndex (0,4,8),true,(94597/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 2, 166, 16, 14, 178, 34],⟨areaIndex (1,3,8),true,(189077/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[186, 27, 15, 179, 129, 166, 153],⟨areaIndex (2,4,8),true,(127969/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 163, 5, 33, 6, 32, 129],⟨areaIndex (0,7,8),true,(98143/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 198, 2],⟨areaIndex (0,1,3),true,(444083/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 4, 182],⟨areaIndex (0,1,4),true,(349603/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 5, 3],⟨areaIndex (0,2,4),true,(424897/1000000)⟩⟩, .regular ⟨.polynomial 39,[201, 3, 36],⟨areaIndex (0,3,7),true,(159377/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(159377/500000)⟩, ⟨areaIndex (0,2,4),true,(424897/1000000)⟩, ⟨areaIndex (0,1,4),true,(349603/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(444083/1000000)⟩, ⟨areaIndex (0,7,8),true,(98143/1000000)⟩, ⟨areaIndex (2,4,8),true,(127969/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(189077/1000000)⟩, ⟨areaIndex (0,4,8),true,(94597/1000000)⟩, ⟨areaIndex (2,5,8),true,(77859/500000)⟩,
   ⟨areaIndex (1,5,8),true,(78393/500000)⟩, ⟨areaIndex (0,3,5),true,(108311/1000000)⟩, ⟨areaIndex (0,2,5),true,(4811/50000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[202, 193, 12],⟨areaIndex (0,3,9),true,(157649/500000)⟩⟩, .regular ⟨.polynomial 40,[186, 10, 34],⟨areaIndex (1,4,5),true,(376913/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 35],⟨areaIndex (2,4,5),true,(205407/500000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(684877/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(294593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[170, 190, 12, 30, 27, 197, 23],⟨areaIndex (2,3,8),true,(169667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[171, 191, 13, 31, 21, 197, 184],⟨areaIndex (2,7,8),true,(103189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[172, 192, 14, 32, 7, 194, 33],⟨areaIndex (3,7,8),true,(32137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[172, 2, 210, 32, 170, 164],⟨areaIndex (2,8,9),false,(568787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[173, 3, 211, 33, 19, 30],⟨areaIndex (3,5,8),true,(114579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[174, 4, 212, 34, 9, 190],⟨areaIndex (3,8,9),true,(64919/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[40, 3, 15, 213, 211, 184, 27],⟨areaIndex (4,5,8),true,(5123/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5123/40000)⟩, ⟨areaIndex (3,8,9),true,(64919/500000)⟩, ⟨areaIndex (3,5,8),true,(114579/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(568787/1000000)⟩, ⟨areaIndex (3,7,8),true,(32137/250000)⟩, ⟨areaIndex (2,7,8),true,(103189/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(169667/500000)⟩, ⟨areaIndex (2,3,4),false,(294593/500000)⟩, ⟨areaIndex (2,4,5),false,(684877/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(205407/500000)⟩, ⟨areaIndex (1,4,5),true,(376913/1000000)⟩, ⟨areaIndex (0,3,9),true,(157649/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[172, 194, 199, 203, 197, 17, 184],⟨areaIndex (4,7,8),true,(48843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 39, 191, 195, 228, 16, 15],⟨areaIndex (0,1,7),true,(4723/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 40, 192, 196, 36, 15],⟨areaIndex (0,2,7),true,(178511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 41, 193, 197, 179, 220],⟨areaIndex (0,3,7),false,(23671/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 42, 194, 198, 151, 204, 14],⟨areaIndex (1,5,7),true,(346079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 43, 195, 199, 151, 190],⟨areaIndex (3,5,7),false,(60599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 185, 193, 11, 36, 190, 189],⟨areaIndex (3,4,7),true,(64659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 187, 11, 9, 22, 231, 5],⟨areaIndex (0,1,8),true,(20627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 188, 12, 10, 42, 31, 5],⟨areaIndex (0,2,8),true,(102683/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 189, 13, 11, 213, 156, 212],⟨areaIndex (1,2,8),true,(161001/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 15],⟨areaIndex (0,2,3),true,(354091/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 191],⟨areaIndex (2,3,5),true,(703039/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(703039/1000000)⟩, ⟨areaIndex (0,2,3),true,(354091/500000)⟩, ⟨areaIndex (1,2,8),true,(161001/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(102683/500000)⟩, ⟨areaIndex (0,1,8),true,(20627/125000)⟩, ⟨areaIndex (3,4,7),true,(64659/500000)⟩,
   ⟨areaIndex (3,5,7),false,(60599/100000)⟩, ⟨areaIndex (1,5,7),true,(346079/1000000)⟩, ⟨areaIndex (0,3,7),false,(23671/40000)⟩,
   ⟨areaIndex (0,2,7),true,(178511/1000000)⟩, ⟨areaIndex (0,1,7),true,(4723/25000)⟩, ⟨areaIndex (4,7,8),true,(48843/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[3, 31, 29],⟨areaIndex (0,2,4),true,(106983/250000)⟩⟩, .regular ⟨.polynomial 26,[227, 218, 14],⟨areaIndex (0,3,9),true,(157919/500000)⟩⟩,
   .regular ⟨.polynomial 27,[208, 204, 7],⟨areaIndex (2,3,4),true,(157659/500000)⟩⟩, .regular ⟨.polynomial 28,[32, 35, 15],⟨areaIndex (2,4,5),true,(205881/500000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 15, 196],⟨areaIndex (4,5,7),true,(318761/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 207, 4, 211, 24],⟨areaIndex (0,2,7),true,(179329/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 208, 212, 2, 25],⟨areaIndex (2,5,7),true,(35193/200000)⟩⟩, .regular ⟨.polynomial 31,[41, 25, 233, 7, 195],⟨areaIndex (3,5,8),true,(28669/250000)⟩⟩,
   .regular ⟨.polynomial 32,[234, 212, 6, 26, 196],⟨areaIndex (3,8,9),true,(32511/250000)⟩⟩, .regular ⟨.polynomial 41,[245, 9, 43, 168, 192],⟨areaIndex (0,2,5),true,(1931/20000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 207, 234, 10, 30],⟨areaIndex (0,3,5),true,(3393/31250)⟩⟩, .regular ⟨.polynomial 35,[223, 203, 18, 3, 17],⟨areaIndex (1,5,8),true,(79251/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(79251/500000)⟩, ⟨areaIndex (0,3,5),true,(3393/31250)⟩, ⟨areaIndex (0,2,5),true,(1931/20000)⟩,
   ⟨areaIndex (3,8,9),true,(32511/250000)⟩, ⟨areaIndex (3,5,8),true,(28669/250000)⟩, ⟨areaIndex (2,5,7),true,(35193/200000)⟩,
   ⟨areaIndex (0,2,7),true,(179329/1000000)⟩, ⟨areaIndex (4,5,7),true,(318761/1000000)⟩, ⟨areaIndex (2,4,5),true,(205881/500000)⟩,
   ⟨areaIndex (2,3,4),true,(157659/500000)⟩, ⟨areaIndex (0,3,9),true,(157919/500000)⟩, ⟨areaIndex (0,2,4),true,(106983/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[5, 238, 204, 13, 29, 1, 20],⟨areaIndex (2,5,8),true,(3947/25000)⟩⟩, .regular ⟨.polynomial 43,[10, 233, 210, 16, 9, 239, 171],⟨areaIndex (0,4,8),true,(95609/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 2, 211, 16, 14, 223, 34],⟨areaIndex (1,3,8),true,(190303/1000000)⟩⟩, .regular ⟨.polynomial 37,[231, 27, 15, 224, 174, 211, 198],⟨areaIndex (2,4,8),true,(128323/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 208, 5, 33, 6, 32, 174],⟨areaIndex (0,7,8),true,(1973/20000)⟩⟩, .regular ⟨.polynomial 13,[21, 243, 2],⟨areaIndex (0,1,3),true,(448319/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 4, 227],⟨areaIndex (0,1,4),true,(2829/8000)⟩⟩, .regular ⟨.polynomial 15,[22, 5, 3],⟨areaIndex (0,2,4),true,(214649/500000)⟩⟩,
   .regular ⟨.polynomial 39,[246, 3, 36],⟨areaIndex (0,3,7),true,(160099/500000)⟩⟩, .regular ⟨.polynomial 16,[247, 238, 12],⟨areaIndex (0,3,9),true,(79011/250000)⟩⟩,
   .regular ⟨.polynomial 40,[231, 10, 34],⟨areaIndex (1,4,5),true,(379577/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 10, 35],⟨areaIndex (2,4,5),true,(207139/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(207139/500000)⟩, ⟨areaIndex (1,4,5),true,(379577/1000000)⟩, ⟨areaIndex (0,3,9),true,(79011/250000)⟩,
   ⟨areaIndex (0,3,7),true,(160099/500000)⟩, ⟨areaIndex (0,2,4),true,(214649/500000)⟩, ⟨areaIndex (0,1,4),true,(2829/8000)⟩,
   ⟨areaIndex (0,1,3),true,(448319/1000000)⟩, ⟨areaIndex (0,7,8),true,(1973/20000)⟩, ⟨areaIndex (2,4,8),true,(128323/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(190303/1000000)⟩, ⟨areaIndex (0,4,8),true,(95609/1000000)⟩, ⟨areaIndex (2,5,8),true,(3947/25000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(342341/500000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(292861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[215, 235, 12, 30, 27, 242, 23],⟨areaIndex (2,3,8),true,(67957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[216, 236, 13, 31, 21, 242, 229],⟨areaIndex (2,7,8),true,(10363/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[217, 237, 14, 32, 7, 239, 33],⟨areaIndex (3,7,8),true,(8057/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[217, 2, 255, 32, 215, 209],⟨areaIndex (2,8,9),false,(141999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[218, 3, 256, 33, 19, 30],⟨areaIndex (3,5,8),true,(7177/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[219, 4, 257, 34, 9, 235],⟨areaIndex (3,8,9),true,(130283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[40, 3, 15, 258, 256, 229, 27],⟨areaIndex (4,5,8),true,(128479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[217, 239, 244, 248, 242, 17, 229],⟨areaIndex (4,7,8),true,(97733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 39, 236, 240, 273, 16, 15],⟨areaIndex (0,1,7),true,(95399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 40, 237, 241, 36, 15],⟨areaIndex (0,2,7),true,(180607/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(180607/1000000)⟩, ⟨areaIndex (0,1,7),true,(95399/500000)⟩, ⟨areaIndex (4,7,8),true,(97733/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(128479/1000000)⟩, ⟨areaIndex (3,8,9),true,(130283/1000000)⟩, ⟨areaIndex (3,5,8),true,(7177/62500)⟩,
   ⟨areaIndex (2,8,9),false,(141999/250000)⟩, ⟨areaIndex (3,7,8),true,(8057/62500)⟩, ⟨areaIndex (2,7,8),true,(10363/100000)⟩,
   ⟨areaIndex (2,3,8),true,(67957/200000)⟩, ⟨areaIndex (2,3,4),false,(292861/500000)⟩, ⟨areaIndex (2,4,5),false,(342341/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 41, 238, 242, 224, 265],⟨areaIndex (0,3,7),false,(590007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 42, 239, 243, 196, 249, 14],⟨areaIndex (1,5,7),true,(346899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 43, 240, 244, 196, 235],⟨areaIndex (3,5,7),false,(60421/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 230, 238, 11, 36, 235, 234],⟨areaIndex (3,4,7),true,(647/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 232, 11, 9, 22, 276, 5],⟨areaIndex (0,1,8),true,(166277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 233, 12, 10, 42, 31, 5],⟨areaIndex (0,2,8),true,(206667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 234, 13, 11, 258, 201, 257],⟨areaIndex (1,2,8),true,(161313/1000000)⟩⟩, .regular ⟨.polynomial 22,[26, 15],⟨areaIndex (0,2,3),true,(70913/100000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 236],⟨areaIndex (2,3,5),true,(17587/25000)⟩⟩, .regular ⟨.polynomial 25,[3, 31, 29],⟨areaIndex (0,2,4),true,(430599/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[272, 263, 14],⟨areaIndex (0,3,9),true,(316283/1000000)⟩⟩, .regular ⟨.polynomial 27,[253, 249, 7],⟨areaIndex (2,3,4),true,(1577/5000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1577/5000)⟩, ⟨areaIndex (0,3,9),true,(316283/1000000)⟩, ⟨areaIndex (0,2,4),true,(430599/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(17587/25000)⟩, ⟨areaIndex (0,2,3),true,(70913/100000)⟩, ⟨areaIndex (1,2,8),true,(161313/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(206667/1000000)⟩, ⟨areaIndex (0,1,8),true,(166277/1000000)⟩, ⟨areaIndex (3,4,7),true,(647/5000)⟩,
   ⟨areaIndex (3,5,7),false,(60421/100000)⟩, ⟨areaIndex (1,5,7),true,(346899/1000000)⟩, ⟨areaIndex (0,3,7),false,(590007/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[32, 35, 15],⟨areaIndex (2,4,5),true,(207341/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 15, 241],⟨areaIndex (4,5,7),true,(79803/250000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 252, 4, 256, 24],⟨areaIndex (0,2,7),true,(45241/250000)⟩⟩, .regular ⟨.polynomial 5,[6, 253, 257, 2, 25],⟨areaIndex (2,5,7),true,(177539/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[41, 25, 278, 7, 240],⟨areaIndex (3,5,8),true,(57439/500000)⟩⟩, .regular ⟨.polynomial 32,[279, 257, 6, 26, 241],⟨areaIndex (3,8,9),true,(65187/500000)⟩⟩,
   .regular ⟨.polynomial 41,[290, 9, 43, 213, 237],⟨areaIndex (0,2,5),true,(48333/500000)⟩⟩, .regular ⟨.polynomial 34,[0, 252, 279, 10, 30],⟨areaIndex (0,3,5),true,(108683/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[268, 248, 18, 3, 17],⟨areaIndex (1,5,8),true,(3981/25000)⟩⟩, .regular ⟨.polynomial 8,[5, 283, 249, 13, 29, 1, 20],⟨areaIndex (2,5,8),true,(3177/20000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 278, 255, 16, 9, 284, 216],⟨areaIndex (0,4,8),true,(1921/20000)⟩⟩, .regular ⟨.polynomial 42,[11, 2, 256, 16, 14, 268, 34],⟨areaIndex (1,3,8),true,(95409/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(95409/500000)⟩, ⟨areaIndex (0,4,8),true,(1921/20000)⟩, ⟨areaIndex (2,5,8),true,(3177/20000)⟩,
   ⟨areaIndex (1,5,8),true,(3981/25000)⟩, ⟨areaIndex (0,3,5),true,(108683/1000000)⟩, ⟨areaIndex (0,2,5),true,(48333/500000)⟩,
   ⟨areaIndex (3,8,9),true,(65187/500000)⟩, ⟨areaIndex (3,5,8),true,(57439/500000)⟩, ⟨areaIndex (2,5,7),true,(177539/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(45241/250000)⟩, ⟨areaIndex (4,5,7),true,(79803/250000)⟩, ⟨areaIndex (2,4,5),true,(207341/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[276, 27, 15, 269, 219, 256, 243],⟨areaIndex (2,4,8),true,(128479/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 253, 5, 33, 6, 32, 219],⟨areaIndex (0,7,8),true,(24717/250000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 288, 2],⟨areaIndex (0,1,3),true,(90019/200000)⟩⟩, .regular ⟨.polynomial 44,[22, 4, 272],⟨areaIndex (0,1,4),true,(355327/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 5, 3],⟨areaIndex (0,2,4),true,(107799/250000)⟩⟩, .regular ⟨.polynomial 39,[291, 3, 36],⟨areaIndex (0,3,7),true,(16039/50000)⟩⟩,
   .regular ⟨.polynomial 16,[292, 283, 12],⟨areaIndex (0,3,9),true,(158187/500000)⟩⟩, .regular ⟨.polynomial 40,[276, 10, 34],⟨areaIndex (1,4,5),true,(380719/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 35],⟨areaIndex (2,4,5),true,(6497/15625)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(3423/5000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(9128/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[260, 280, 12, 30, 27, 287, 23],⟨areaIndex (2,3,8),true,(16999/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(16999/50000)⟩, ⟨areaIndex (2,3,4),false,(9128/15625)⟩, ⟨areaIndex (2,4,5),false,(3423/5000)⟩,
   ⟨areaIndex (2,4,5),true,(6497/15625)⟩, ⟨areaIndex (1,4,5),true,(380719/1000000)⟩, ⟨areaIndex (0,3,9),true,(158187/500000)⟩,
   ⟨areaIndex (0,3,7),true,(16039/50000)⟩, ⟨areaIndex (0,2,4),true,(107799/250000)⟩, ⟨areaIndex (0,1,4),true,(355327/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(90019/200000)⟩, ⟨areaIndex (0,7,8),true,(24717/250000)⟩, ⟨areaIndex (2,4,8),true,(128479/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[261, 281, 13, 31, 21, 287, 274],⟨areaIndex (2,7,8),true,(103831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[262, 282, 14, 32, 7, 284, 33],⟨areaIndex (3,7,8),true,(129063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[262, 2, 300, 32, 260, 254],⟨areaIndex (2,8,9),false,(567657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[263, 3, 301, 33, 19, 30],⟨areaIndex (3,5,8),true,(114943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[264, 4, 302, 34, 9, 280],⟨areaIndex (3,8,9),true,(65239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[40, 3, 15, 303, 301, 274, 27],⟨areaIndex (4,5,8),true,(8041/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[262, 284, 289, 293, 287, 17, 274],⟨areaIndex (4,7,8),true,(48877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 39, 281, 285, 318, 16, 15],⟨areaIndex (0,1,7),true,(23951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 40, 282, 286, 36, 15],⟨areaIndex (0,2,7),true,(181533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 41, 283, 287, 269, 310],⟨areaIndex (0,3,7),false,(29461/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 42, 284, 288, 241, 294, 14],⟨areaIndex (1,5,7),true,(347259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 43, 285, 289, 241, 280],⟨areaIndex (3,5,7),false,(603417/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(603417/1000000)⟩, ⟨areaIndex (1,5,7),true,(347259/1000000)⟩, ⟨areaIndex (0,3,7),false,(29461/50000)⟩,
   ⟨areaIndex (0,2,7),true,(181533/1000000)⟩, ⟨areaIndex (0,1,7),true,(23951/125000)⟩, ⟨areaIndex (4,7,8),true,(48877/500000)⟩,
   ⟨areaIndex (4,5,8),true,(8041/62500)⟩, ⟨areaIndex (3,8,9),true,(65239/500000)⟩, ⟨areaIndex (3,5,8),true,(114943/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(567657/1000000)⟩, ⟨areaIndex (3,7,8),true,(129063/1000000)⟩, ⟨areaIndex (2,7,8),true,(103831/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 275, 283, 11, 36, 280, 279],⟨areaIndex (3,4,7),true,(32359/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 277, 11, 9, 22, 321, 5],⟨areaIndex (0,1,8),true,(166819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 278, 12, 10, 42, 31, 5],⟨areaIndex (0,2,8),true,(103613/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 279, 13, 11, 303, 246, 302],⟨areaIndex (1,2,8),true,(161449/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 15],⟨areaIndex (0,2,3),true,(709549/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 281],⟨areaIndex (2,3,5),true,(703681/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 31, 29],⟨areaIndex (0,2,4),true,(86351/200000)⟩⟩, .regular ⟨.polynomial 26,[317, 308, 14],⟨areaIndex (0,3,9),true,(158239/500000)⟩⟩,
   .regular ⟨.polynomial 27,[298, 294, 7],⟨areaIndex (2,3,4),true,(78859/250000)⟩⟩, .regular ⟨.polynomial 28,[32, 35, 15],⟨areaIndex (2,4,5),true,(83197/200000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 15, 286],⟨areaIndex (4,5,7),true,(31941/100000)⟩⟩, .regular ⟨.polynomial 30,[6, 297, 4, 301, 24],⟨areaIndex (0,2,7),true,(181689/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(181689/1000000)⟩, ⟨areaIndex (4,5,7),true,(31941/100000)⟩, ⟨areaIndex (2,4,5),true,(83197/200000)⟩,
   ⟨areaIndex (2,3,4),true,(78859/250000)⟩, ⟨areaIndex (0,3,9),true,(158239/500000)⟩, ⟨areaIndex (0,2,4),true,(86351/200000)⟩,
   ⟨areaIndex (2,3,5),true,(703681/1000000)⟩, ⟨areaIndex (0,2,3),true,(709549/1000000)⟩, ⟨areaIndex (1,2,8),true,(161449/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(103613/500000)⟩, ⟨areaIndex (0,1,8),true,(166819/1000000)⟩, ⟨areaIndex (3,4,7),true,(32359/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 5,[6, 298, 302, 2, 25],⟨areaIndex (2,5,7),true,(44561/250000)⟩⟩, .regular ⟨.polynomial 31,[41, 25, 323, 7, 285],⟨areaIndex (3,5,8),true,(28741/250000)⟩⟩,
   .regular ⟨.polynomial 32,[324, 302, 6, 26, 286],⟨areaIndex (3,8,9),true,(130517/1000000)⟩⟩, .regular ⟨.polynomial 41,[335, 9, 43, 258, 282],⟨areaIndex (0,2,5),true,(19343/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 297, 324, 10, 30],⟨areaIndex (0,3,5),true,(10873/100000)⟩⟩, .regular ⟨.polynomial 35,[313, 293, 18, 3, 17],⟨areaIndex (1,5,8),true,(159567/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 328, 294, 13, 29, 1, 20],⟨areaIndex (2,5,8),true,(31857/200000)⟩⟩, .regular ⟨.polynomial 43,[10, 323, 300, 16, 9, 329, 261],⟨areaIndex (0,4,8),true,(24061/250000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 2, 301, 16, 14, 313, 34],⟨areaIndex (1,3,8),true,(95523/500000)⟩⟩, .regular ⟨.polynomial 37,[321, 27, 15, 314, 264, 301, 288],⟨areaIndex (2,4,8),true,(128547/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 298, 5, 33, 6, 32, 264],⟨areaIndex (0,7,8),true,(98963/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 333, 2],⟨areaIndex (0,1,3),true,(90173/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(90173/200000)⟩, ⟨areaIndex (0,7,8),true,(98963/1000000)⟩, ⟨areaIndex (2,4,8),true,(128547/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(95523/500000)⟩, ⟨areaIndex (0,4,8),true,(24061/250000)⟩, ⟨areaIndex (2,5,8),true,(31857/200000)⟩,
   ⟨areaIndex (1,5,8),true,(159567/1000000)⟩, ⟨areaIndex (0,3,5),true,(10873/100000)⟩, ⟨areaIndex (0,2,5),true,(19343/200000)⟩,
   ⟨areaIndex (3,8,9),true,(130517/1000000)⟩, ⟨areaIndex (3,5,8),true,(28741/250000)⟩, ⟨areaIndex (2,5,7),true,(44561/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[22, 4, 317],⟨areaIndex (0,1,4),true,(356063/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 5, 3],⟨areaIndex (0,2,4),true,(432017/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[336, 3, 36],⟨areaIndex (0,3,7),true,(160513/500000)⟩⟩, .regular ⟨.polynomial 16,[337, 328, 12],⟨areaIndex (0,3,9),true,(316517/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[321, 10, 34],⟨areaIndex (1,4,5),true,(381223/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 10, 35],⟨areaIndex (2,4,5),true,(52061/125000)⟩⟩,
   .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(171141/250000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(72939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[305, 325, 12, 30, 27, 332, 23],⟨areaIndex (2,3,8),true,(170033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[306, 326, 13, 31, 21, 332, 319],⟨areaIndex (2,7,8),true,(103921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[307, 327, 14, 32, 7, 329, 33],⟨areaIndex (3,7,8),true,(129127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[307, 2, 345, 32, 305, 299],⟨areaIndex (2,8,9),false,(567511/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(567511/1000000)⟩, ⟨areaIndex (3,7,8),true,(129127/1000000)⟩, ⟨areaIndex (2,7,8),true,(103921/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(170033/500000)⟩, ⟨areaIndex (2,3,4),false,(72939/125000)⟩, ⟨areaIndex (2,4,5),false,(171141/250000)⟩,
   ⟨areaIndex (2,4,5),true,(52061/125000)⟩, ⟨areaIndex (1,4,5),true,(381223/1000000)⟩, ⟨areaIndex (0,3,9),true,(316517/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(160513/500000)⟩, ⟨areaIndex (0,2,4),true,(432017/1000000)⟩, ⟨areaIndex (0,1,4),true,(356063/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[308, 3, 346, 33, 19, 30],⟨areaIndex (3,5,8),true,(7187/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[309, 4, 347, 34, 9, 325],⟨areaIndex (3,8,9),true,(130563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[40, 3, 15, 348, 346, 319, 27],⟨areaIndex (4,5,8),true,(25747/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[307, 329, 334, 338, 332, 17, 319],⟨areaIndex (4,7,8),true,(97763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 39, 326, 330, 363, 16, 15],⟨areaIndex (0,1,7),true,(191963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 40, 327, 331, 36, 15],⟨areaIndex (0,2,7),true,(90971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 41, 328, 332, 314, 355],⟨areaIndex (0,3,7),false,(588869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 42, 329, 333, 286, 339, 14],⟨areaIndex (1,5,7),true,(347419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 43, 330, 334, 286, 325],⟨areaIndex (3,5,7),false,(603063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 320, 328, 11, 36, 325, 324],⟨areaIndex (3,4,7),true,(129451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 322, 11, 9, 22, 366, 5],⟨areaIndex (0,1,8),true,(167057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 323, 12, 10, 42, 31, 5],⟨areaIndex (0,2,8),true,(12967/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(12967/62500)⟩, ⟨areaIndex (0,1,8),true,(167057/1000000)⟩, ⟨areaIndex (3,4,7),true,(129451/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(603063/1000000)⟩, ⟨areaIndex (1,5,7),true,(347419/1000000)⟩, ⟨areaIndex (0,3,7),false,(588869/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(90971/500000)⟩, ⟨areaIndex (0,1,7),true,(191963/1000000)⟩, ⟨areaIndex (4,7,8),true,(97763/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25747/200000)⟩, ⟨areaIndex (3,8,9),true,(130563/1000000)⟩, ⟨areaIndex (3,5,8),true,(7187/62500)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 324, 13, 11, 348, 291, 347],⟨areaIndex (1,2,8),true,(161509/1000000)⟩⟩, .regular ⟨.polynomial 22,[26, 15],⟨areaIndex (0,2,3),true,(354867/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 326],⟨areaIndex (2,3,5),true,(703771/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 31, 29],⟨areaIndex (0,2,4),true,(432263/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[362, 353, 14],⟨areaIndex (0,3,9),true,(316563/1000000)⟩⟩, .regular ⟨.polynomial 27,[343, 339, 7],⟨areaIndex (2,3,4),true,(315451/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 35, 15],⟨areaIndex (2,4,5),true,(416567/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 15, 331],⟨areaIndex (4,5,7),true,(159749/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 342, 4, 346, 24],⟨areaIndex (0,2,7),true,(182011/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 343, 347, 2, 25],⟨areaIndex (2,5,7),true,(178559/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[41, 25, 368, 7, 330],⟨areaIndex (3,5,8),true,(57501/500000)⟩⟩, .regular ⟨.polynomial 32,[369, 347, 6, 26, 331],⟨areaIndex (3,8,9),true,(6529/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6529/50000)⟩, ⟨areaIndex (3,5,8),true,(57501/500000)⟩, ⟨areaIndex (2,5,7),true,(178559/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(182011/1000000)⟩, ⟨areaIndex (4,5,7),true,(159749/500000)⟩, ⟨areaIndex (2,4,5),true,(416567/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(315451/1000000)⟩, ⟨areaIndex (0,3,9),true,(316563/1000000)⟩, ⟨areaIndex (0,2,4),true,(432263/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703771/1000000)⟩, ⟨areaIndex (0,2,3),true,(354867/500000)⟩, ⟨areaIndex (1,2,8),true,(161509/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[380, 9, 43, 303, 327],⟨areaIndex (0,2,5),true,(96737/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 342, 369, 10, 30],⟨areaIndex (0,3,5),true,(108751/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[358, 338, 18, 3, 17],⟨areaIndex (1,5,8),true,(159713/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 373, 339, 13, 29, 1, 20],⟨areaIndex (2,5,8),true,(159479/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 368, 345, 16, 9, 374, 306],⟨areaIndex (0,4,8),true,(96331/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 2, 346, 16, 14, 358, 34],⟨areaIndex (1,3,8),true,(191147/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[366, 27, 15, 359, 309, 346, 333],⟨areaIndex (2,4,8),true,(64289/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 343, 5, 33, 6, 32, 309],⟨areaIndex (0,7,8),true,(19801/200000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 378, 2],⟨areaIndex (0,1,3),true,(112801/250000)⟩⟩, .regular ⟨.polynomial 44,[22, 4, 362],⟨areaIndex (0,1,4),true,(89097/250000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 5, 3],⟨areaIndex (0,2,4),true,(432381/1000000)⟩⟩, .regular ⟨.polynomial 39,[381, 3, 36],⟨areaIndex (0,3,7),true,(80283/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(80283/250000)⟩, ⟨areaIndex (0,2,4),true,(432381/1000000)⟩, ⟨areaIndex (0,1,4),true,(89097/250000)⟩,
   ⟨areaIndex (0,1,3),true,(112801/250000)⟩, ⟨areaIndex (0,7,8),true,(19801/200000)⟩, ⟨areaIndex (2,4,8),true,(64289/500000)⟩,
   ⟨areaIndex (1,3,8),true,(191147/1000000)⟩, ⟨areaIndex (0,4,8),true,(96331/1000000)⟩, ⟨areaIndex (2,5,8),true,(159479/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(159713/1000000)⟩, ⟨areaIndex (0,3,5),true,(108751/1000000)⟩, ⟨areaIndex (0,2,5),true,(96737/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[382, 373, 12],⟨areaIndex (0,3,9),true,(15829/50000)⟩⟩, .regular ⟨.polynomial 40,[366, 10, 34],⟨areaIndex (1,4,5),true,(47681/125000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 35],⟨areaIndex (2,4,5),true,(52099/125000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(684549/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(72901/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[350, 370, 12, 30, 27, 377, 23],⟨areaIndex (2,3,8),true,(340103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[351, 371, 13, 31, 21, 377, 364],⟨areaIndex (2,7,8),true,(2599/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[352, 372, 14, 32, 7, 374, 33],⟨areaIndex (3,7,8),true,(25831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[352, 2, 390, 32, 350, 344],⟨areaIndex (2,8,9),false,(567447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[353, 3, 391, 33, 19, 30],⟨areaIndex (3,5,8),true,(57507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[354, 4, 392, 34, 9, 370],⟨areaIndex (3,8,9),true,(653/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[40, 3, 15, 393, 391, 364, 27],⟨areaIndex (4,5,8),true,(12877/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12877/100000)⟩, ⟨areaIndex (3,8,9),true,(653/5000)⟩, ⟨areaIndex (3,5,8),true,(57507/500000)⟩,
   ⟨areaIndex (2,8,9),false,(567447/1000000)⟩, ⟨areaIndex (3,7,8),true,(25831/200000)⟩, ⟨areaIndex (2,7,8),true,(2599/25000)⟩,
   ⟨areaIndex (2,3,8),true,(340103/1000000)⟩, ⟨areaIndex (2,3,4),false,(72901/125000)⟩, ⟨areaIndex (2,4,5),false,(684549/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(52099/125000)⟩, ⟨areaIndex (1,4,5),true,(47681/125000)⟩, ⟨areaIndex (0,3,9),true,(15829/50000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[352, 374, 379, 383, 377, 17, 364],⟨areaIndex (4,7,8),true,(97767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 39, 371, 375, 408, 16, 15],⟨areaIndex (0,1,7),true,(4803/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 40, 372, 376, 36, 15],⟨areaIndex (0,2,7),true,(45531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 41, 373, 377, 359, 400],⟨areaIndex (0,3,7),false,(588711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 42, 374, 378, 331, 384, 14],⟨areaIndex (1,5,7),true,(34749/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 43, 375, 379, 331, 370],⟨areaIndex (3,5,7),false,(120581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 365, 373, 11, 36, 370, 369],⟨areaIndex (3,4,7),true,(129457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 367, 11, 9, 22, 411, 5],⟨areaIndex (0,1,8),true,(83581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 368, 12, 10, 42, 31, 5],⟨areaIndex (0,2,8),true,(103791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 369, 13, 11, 393, 336, 392],⟨areaIndex (1,2,8),true,(2524/15625)⟩⟩,
   .regular ⟨.polynomial 22,[26, 15],⟨areaIndex (0,2,3),true,(141963/200000)⟩⟩, .regular ⟨.polynomial 23,[16, 371],⟨areaIndex (2,3,5),true,(70381/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(70381/100000)⟩, ⟨areaIndex (0,2,3),true,(141963/200000)⟩, ⟨areaIndex (1,2,8),true,(2524/15625)⟩,
   ⟨areaIndex (0,2,8),true,(103791/500000)⟩, ⟨areaIndex (0,1,8),true,(83581/500000)⟩, ⟨areaIndex (3,4,7),true,(129457/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(120581/200000)⟩, ⟨areaIndex (1,5,7),true,(34749/100000)⟩, ⟨areaIndex (0,3,7),false,(588711/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(45531/250000)⟩, ⟨areaIndex (0,1,7),true,(4803/25000)⟩, ⟨areaIndex (4,7,8),true,(97767/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[3, 31, 29],⟨areaIndex (0,2,4),true,(432491/1000000)⟩⟩, .regular ⟨.polynomial 26,[407, 398, 14],⟨areaIndex (0,3,9),true,(1583/5000)⟩⟩,
   .regular ⟨.polynomial 27,[388, 384, 7],⟨areaIndex (2,3,4),true,(315457/1000000)⟩⟩, .regular ⟨.polynomial 28,[32, 35, 15],⟨areaIndex (2,4,5),true,(416827/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 15, 376],⟨areaIndex (4,5,7),true,(319537/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 387, 4, 391, 24],⟨areaIndex (0,2,7),true,(36431/200000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 388, 392, 2, 25],⟨areaIndex (2,5,7),true,(178699/1000000)⟩⟩, .regular ⟨.polynomial 31,[41, 25, 413, 7, 375],⟨areaIndex (3,5,8),true,(57509/500000)⟩⟩,
   .regular ⟨.polynomial 32,[414, 392, 6, 26, 376],⟨areaIndex (3,8,9),true,(8163/62500)⟩⟩, .regular ⟨.polynomial 41,[425, 9, 43, 348, 372],⟨areaIndex (0,2,5),true,(48373/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 387, 414, 10, 30],⟨areaIndex (0,3,5),true,(2719/25000)⟩⟩, .regular ⟨.polynomial 35,[403, 383, 18, 3, 17],⟨areaIndex (1,5,8),true,(79889/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(79889/500000)⟩, ⟨areaIndex (0,3,5),true,(2719/25000)⟩, ⟨areaIndex (0,2,5),true,(48373/500000)⟩,
   ⟨areaIndex (3,8,9),true,(8163/62500)⟩, ⟨areaIndex (3,5,8),true,(57509/500000)⟩, ⟨areaIndex (2,5,7),true,(178699/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(36431/200000)⟩, ⟨areaIndex (4,5,7),true,(319537/1000000)⟩, ⟨areaIndex (2,4,5),true,(416827/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(315457/1000000)⟩, ⟨areaIndex (0,3,9),true,(1583/5000)⟩, ⟨areaIndex (0,2,4),true,(432491/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 8,[5, 418, 384, 13, 29, 1, 20],⟨areaIndex (2,5,8),true,(79783/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 413, 390, 16, 9, 419, 351],⟨areaIndex (0,4,8),true,(96369/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 2, 391, 16, 14, 403, 34],⟨areaIndex (1,3,8),true,(191191/1000000)⟩⟩, .regular ⟨.polynomial 37,[411, 27, 15, 404, 354, 391, 378],⟨areaIndex (2,4,8),true,(8037/62500)⟩⟩,
   .regular ⟨.polynomial 38,[17, 388, 5, 33, 6, 32, 354],⟨areaIndex (0,7,8),true,(99023/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 423, 2],⟨areaIndex (0,1,3),true,(451353/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 4, 407],⟨areaIndex (0,1,4),true,(356531/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 5, 3],⟨areaIndex (0,2,4),true,(432543/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[426, 3, 36],⟨areaIndex (0,3,7),true,(160589/500000)⟩⟩, .regular ⟨.polynomial 16,[427, 418, 12],⟨areaIndex (0,3,9),true,(4947/15625)⟩⟩,
   .regular ⟨.polynomial 40,[411, 10, 34],⟨areaIndex (1,4,5),true,(95387/250000)⟩⟩, .regular ⟨.polynomial 18,[7, 10, 35],⟨areaIndex (2,4,5),true,(13029/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(13029/31250)⟩, ⟨areaIndex (1,4,5),true,(95387/250000)⟩, ⟨areaIndex (0,3,9),true,(4947/15625)⟩,
   ⟨areaIndex (0,3,7),true,(160589/500000)⟩, ⟨areaIndex (0,2,4),true,(432543/1000000)⟩, ⟨areaIndex (0,1,4),true,(356531/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(451353/1000000)⟩, ⟨areaIndex (0,7,8),true,(99023/1000000)⟩, ⟨areaIndex (2,4,8),true,(8037/62500)⟩,
   ⟨areaIndex (1,3,8),true,(191191/1000000)⟩, ⟨areaIndex (0,4,8),true,(96369/1000000)⟩, ⟨areaIndex (2,5,8),true,(79783/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[24],⟨areaIndex (3,4,5),false,(29619/100000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,5),false,(684543/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(18221/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[396, 416, 13, 31, 28, 423, 24],⟨areaIndex (2,3,8),true,(8503/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[397, 417, 14, 32, 22, 423, 410],⟨areaIndex (2,7,8),true,(51989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[398, 418, 15, 33, 8, 420, 34],⟨areaIndex (3,7,8),true,(129167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[398, 2, 436, 33, 400, 426],⟨areaIndex (1,3,8),false,(129273/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[399, 3, 437, 34, 397, 391],⟨areaIndex (2,8,9),false,(283709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[400, 4, 438, 35, 21, 32],⟨areaIndex (3,5,8),true,(7189/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[401, 5, 439, 36, 11, 417],⟨areaIndex (3,8,9),true,(130617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[42, 4, 17, 440, 438, 411, 29],⟨areaIndex (4,5,8),true,(64393/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[399, 421, 426, 430, 424, 19, 411],⟨areaIndex (4,7,8),true,(97769/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97769/1000000)⟩, ⟨areaIndex (4,5,8),true,(64393/500000)⟩, ⟨areaIndex (3,8,9),true,(130617/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(7189/62500)⟩, ⟨areaIndex (2,8,9),false,(283709/500000)⟩, ⟨areaIndex (1,3,8),false,(129273/250000)⟩,
   ⟨areaIndex (3,7,8),true,(129167/1000000)⟩, ⟨areaIndex (2,7,8),true,(51989/500000)⟩, ⟨areaIndex (2,3,8),true,(8503/25000)⟩,
   ⟨areaIndex (2,3,4),false,(18221/31250)⟩, ⟨areaIndex (2,4,5),false,(684543/1000000)⟩, ⟨areaIndex (3,4,5),false,(29619/100000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 41, 418, 422, 455, 18, 17],⟨areaIndex (0,1,7),true,(19219/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 42, 419, 423, 38, 17],⟨areaIndex (0,2,7),true,(91103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[11, 43, 420, 424, 406, 447],⟨areaIndex (0,3,7),false,(588641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 44, 421, 425, 378, 431, 16],⟨areaIndex (1,5,7),true,(173761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[13, 45, 422, 426, 13],⟨areaIndex (3,4,7),false,(24817/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 46, 423, 427, 379, 418],⟨areaIndex (3,5,7),false,(301417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 47, 424, 428, 16, 17],⟨areaIndex (4,5,7),false,(513417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 414, 422, 14, 40, 419, 418],⟨areaIndex (3,4,7),true,(6473/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 416, 14, 11, 26, 460, 7],⟨areaIndex (0,1,8),true,(167209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 417, 15, 12, 46, 35, 7],⟨areaIndex (0,2,8),true,(207631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 418, 16, 13, 442, 385, 441],⟨areaIndex (1,2,8),true,(161547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 419, 11, 12, 22, 6],⟨areaIndex (3,4,8),false,(19121/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(19121/62500)⟩, ⟨areaIndex (1,2,8),true,(161547/1000000)⟩, ⟨areaIndex (0,2,8),true,(207631/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(167209/1000000)⟩, ⟨areaIndex (3,4,7),true,(6473/50000)⟩, ⟨areaIndex (4,5,7),false,(513417/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(301417/500000)⟩, ⟨areaIndex (3,4,7),false,(24817/62500)⟩, ⟨areaIndex (1,5,7),true,(173761/500000)⟩,
   ⟨areaIndex (0,3,7),false,(588641/1000000)⟩, ⟨areaIndex (0,2,7),true,(91103/500000)⟩, ⟨areaIndex (0,1,7),true,(19219/100000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[31, 19],⟨areaIndex (0,2,3),true,(709851/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 421],⟨areaIndex (2,3,5),true,(175957/250000)⟩⟩,
   .regular ⟨.polynomial 26,[456, 447, 16],⟨areaIndex (0,3,9),true,(316617/1000000)⟩⟩, .regular ⟨.polynomial 27,[437, 433, 7],⟨areaIndex (2,3,4),true,(15773/50000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 39, 17],⟨areaIndex (2,4,5),true,(26059/62500)⟩⟩, .regular ⟨.polynomial 5,[3, 435, 439, 0, 26],⟨areaIndex (2,5,7),true,(178763/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[43, 26, 460, 4, 422],⟨areaIndex (3,5,8),true,(57513/500000)⟩⟩, .regular ⟨.polynomial 32,[461, 439, 4, 27, 423],⟨areaIndex (3,8,9),true,(6531/50000)⟩⟩,
   .regular ⟨.polynomial 41,[472, 6, 45, 395, 419],⟨areaIndex (0,2,5),true,(96751/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 434, 461, 7, 31],⟨areaIndex (0,3,5),true,(27191/250000)⟩⟩,
   .regular ⟨.polynomial 35,[450, 430, 18, 3, 16],⟨areaIndex (1,5,8),true,(2497/15625)⟩⟩, .regular ⟨.polynomial 8,[5, 465, 431, 10, 30, 1, 20],⟨areaIndex (2,5,8),true,(31921/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(31921/200000)⟩, ⟨areaIndex (1,5,8),true,(2497/15625)⟩, ⟨areaIndex (0,3,5),true,(27191/250000)⟩,
   ⟨areaIndex (0,2,5),true,(96751/1000000)⟩, ⟨areaIndex (3,8,9),true,(6531/50000)⟩, ⟨areaIndex (3,5,8),true,(57513/500000)⟩,
   ⟨areaIndex (2,5,7),true,(178763/1000000)⟩, ⟨areaIndex (2,4,5),true,(26059/62500)⟩, ⟨areaIndex (2,3,4),true,(15773/50000)⟩,
   ⟨areaIndex (0,3,9),true,(316617/1000000)⟩, ⟨areaIndex (2,3,5),true,(175957/250000)⟩, ⟨areaIndex (0,2,3),true,(709851/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 43,[8, 460, 437, 14, 7, 466, 398],⟨areaIndex (0,4,8),true,(96387/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 2, 438, 14, 11, 450, 35],⟨areaIndex (1,3,8),true,(47803/250000)⟩⟩,
   .regular ⟨.polynomial 37,[458, 27, 12, 451, 401, 438, 425],⟨areaIndex (2,4,8),true,(64299/500000)⟩⟩, .regular ⟨.polynomial 38,[14, 435, 5, 34, 6, 33, 401],⟨areaIndex (0,7,8),true,(12379/125000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 470, 2],⟨areaIndex (0,1,3),true,(451421/1000000)⟩⟩, .regular ⟨.polynomial 39,[471, 1, 35],⟨areaIndex (0,3,7),true,(321199/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[472, 463, 10],⟨areaIndex (0,3,9),true,(15831/50000)⟩⟩, .regular ⟨.polynomial 45,[36, 456, 19],⟨areaIndex (1,3,4),false,(182507/250000)⟩⟩,
   .regular ⟨.polynomial 40,[457, 9, 33],⟨areaIndex (1,4,5),true,(190797/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 9, 34],⟨areaIndex (2,4,5),true,(416989/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,3,4),false,(583011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[440, 460, 10, 26, 22, 467, 19],⟨areaIndex (2,3,8),true,(340127/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(340127/1000000)⟩, ⟨areaIndex (2,3,4),false,(583011/1000000)⟩, ⟨areaIndex (2,4,5),true,(416989/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(190797/500000)⟩, ⟨areaIndex (1,3,4),false,(182507/250000)⟩, ⟨areaIndex (0,3,9),true,(15831/50000)⟩,
   ⟨areaIndex (0,3,7),true,(321199/1000000)⟩, ⟨areaIndex (0,1,3),true,(451421/1000000)⟩, ⟨areaIndex (0,7,8),true,(12379/125000)⟩,
   ⟨areaIndex (2,4,8),true,(64299/500000)⟩, ⟨areaIndex (1,3,8),true,(47803/250000)⟩, ⟨areaIndex (0,4,8),true,(96387/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[441, 461, 11, 27, 6, 463, 28],⟨areaIndex (3,7,8),true,(32293/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[441, 1, 479, 27, 15, 23],⟨areaIndex (3,5,8),true,(28757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 30, 456, 460, 413, 466, 5],⟨areaIndex (1,5,7),true,(347537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 31, 457, 461, 413, 452],⟨areaIndex (3,5,7),false,(301401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[0, 448, 3, 2, 468, 1],⟨areaIndex (1,5,8),true,(7991/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(7991/50000)⟩, ⟨areaIndex (3,5,7),false,(301401/500000)⟩, ⟨areaIndex (1,5,7),true,(347537/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(28757/250000)⟩, ⟨areaIndex (3,7,8),true,(32293/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(451421/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(709851/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(321199/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(15831/50000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(182507/250000)⟩,
   ⟨areaIndex (1,4,5),true,(190797/500000)⟩, ⟨areaIndex (1,5,7),true,(347537/1000000)⟩, ⟨areaIndex (1,5,8),true,(7991/50000)⟩,
   ⟨areaIndex (2,3,4),true,(15773/50000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(340127/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppStage0
